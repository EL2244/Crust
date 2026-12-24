# Deal and leave: several servers prove a batch from shared witnesses

A wallet can save itself the work of a proof by [hiring a prover](../../goals.md#r4), but the prover then sees the witness. If it makes its own hash-based proof instead, a server that aggregates such proofs by recursion has to prove a run of the verifier for every wallet. Could a few servers take over both jobs, and prove many wallets' statements at once without seeing their witnesses?

Here is one way. The wallet fetches a signed session key from each of $k$ servers, shares its witness among them in a single message, which we call a *deal*, and leaves. The deal takes one *slot* in a batch. The servers then make one hash-based proof, which anyone can verify, for the valid statements of the batch. The proof is sound even if every server cheats. The witnesses stay private if one server is honest and is never cloned or rolled back. The wallet computes much less than it would for a proof of its own, and uploads much more.

The servers gain only on small statements. By our estimates, two of them, on full batches of hundreds of slots, work about 30% less than an aggregator of separate proofs at 64 hash calls, 20% less at 128, about as much at 256, and more beyond that. A deal rounds the number of calls up to a power of two, so these are the best cases: the servers work about 10% less at 75 calls, and about 10% more at 135. A payment in our fuller hash-based ledgers takes over 500 calls.

## The idea

Servers that hold additive shares of a secret can compute any linear function of it, each on its own share. Multiplying two shared values takes a protocol among them, so we arrange that no such product is ever needed. The wallet multiplies its secrets before it leaves, and the products are checked on values that no longer need hiding.

Take a circuit that is a single AND gate, repeated $m$ times. We call each copy a *lane*. Choose a set $I$ of $m$ points in a large field of characteristic 2, one for each lane, and let $\mathsf{Z}$ be the polynomial that vanishes on them. Interpolate polynomials $a$ and $b$ through the lanes' input bits, and $c$ through their output bits. All $m$ gates hold exactly when there is a quotient polynomial $\mathsf{Q}$ with

```math
a\,b+c=\mathsf{Z}\,\mathsf{Q}.
```

The wallet first masks each of $a$, $b$ and $c$ by adding a random multiple of $\mathsf{Z}$, which changes nothing on $I$. It computes $\mathsf{Q}$, and deals shares of all four polynomials. Once the shares are fixed, a random point $r$ outside $I$ is drawn. Evaluation is linear, so each server evaluates its own shares, and the answers add up to $a(r)$, $b(r)$, $c(r)$ and $\mathsf{Q}(r)$. Thanks to the masks, the first three are uniformly random, and they determine the fourth. One server, the *lead*, can therefore be shown all four and check the equation in the clear.

So far this is the proof on shared data of [Prio](https://arxiv.org/abs/1703.06255) and of [Boneh et al.](https://eprint.iacr.org/2019/188), and it convinces only the servers. To convince everyone, each server lays out its shares of the whole batch's wires as a matrix, with different lanes in different rows. It encodes the rows with a linear code and commits to the columns in a Merkle tree. A verifier can open the same column in all $k$ trees and add, as [Ozdemir and Boneh](https://eprint.iacr.org/2021/1530) describe.

Now two things coincide. A hash-based proof tests such a matrix by taking random combinations of its rows, and evaluating every wire at $r$ takes just such combinations. So the masked values that the lead has been shown are the very data on which the rest of the proof runs. The lead finishes alone, with one sumcheck over the whole batch, and goes back to the other servers only to have some columns opened.

The servers need not even commit to the quotients, of which a real circuit has hundreds. After the wires are committed, a challenge compresses each wallet's quotients into one masked polynomial, and the lead commits to that. With one such polynomial for each slot, the lead can test every slot at $r$, name those that pass, and prove only those. A bad deal is dropped without restarting the batch.

## What we prove

**Soundness needs no honest party** (Theorems 1 and 2). Even if all wallets and servers collude, a witness can be extracted for every accepted statement. Each round has error at most $2^{-128}$ at the parameters of Section H, which allow up to 1,024 slots, each with up to 1,024 lanes and $2^{20}$ linear constraints that wire them together. In the rounds that open the trees, 12 to 18 of those bits come from a proof of work. In the random-oracle model, the resulting bound reaches 1 at $2^{127.5}$ classical queries or $2^{62.3}$ quantum queries.

**Privacy needs one honest server** among those that a deal names (Theorem 3 and the remark after it). Everything that the others see, aborts included, can be simulated from the statements, and from knowing which deals repeat an earlier one. This also assumes a signature scheme, a pseudorandom function and a KEM secure against chosen ciphertexts. The honest server must answer each step once and erase its secrets. The attacker is classical, and chooses whom to corrupt in advance.

**A bad wallet cannot spoil the batch** (Theorem 4). If all servers are honest, and their links are authentic and reliable, every honest deal that arrives unchanged in a slot is accepted. Against a classical attacker this fails with probability at most $2^{-95.9}$ in each session, plus terms for oracle queries, the pseudorandom function and decapsulation failures.

## What it costs

In [our prototype](../../code/short-proofs/deal-leave-batching/), a lane holds one hash call, a BLAKE3 compression. The table compares two servers with *separate proofs*, in which each wallet proves for itself and one server aggregates by recursion. Costs are per statement, in full batches, on one core, and [one script](../../code/short-proofs/deal-leave-batching/costs.py) collects them for both (Section I).

| | Hash calls | Wallet | Upload | Servers, with recursion (estimated) |
| --- | --- | --- | --- | --- |
| Separate proofs | 135 | 22–65 ms | 55–64 kB | 5.6–6.5 ms |
| Deals, 512 slots | 128 | 2.1 ms | 457 kB | 4.3–5.3 ms |
| Separate proofs | 515 | 43–114 ms | 67–84 kB | 7.1–8.8 ms |
| Deals, 256 slots | 512 | 8.2 ms | 1,670 kB | 10.1–12.4 ms |

The wallet trades computation for bandwidth. The time that it saves covers the longer upload only on an uplink faster than 51 to 158 Mbit/s at 128 calls, and 121 to 365 Mbit/s at 512. A wallet that stays to answer one question can halve the upload, to 211 or 834 kB (Section B.6).

The batch proof is long. It takes 10 kB per statement at 128 hash calls and 22 kB at 512, against about 1.1 kB for separate proofs once 512 of them are aggregated (Section I.3), and it grows linearly with the number of servers. So the last column adds to the servers' measured time an estimate for a *wrap*, a further proof of the verifier's run, priced by its hash calls. Each other server also sends the lead about a third of a megabyte per statement, over five exchanges.

## Where it stops

The masks cover one point $r$. An answer at a second point reveals linear equations in the witness bits, which is why the honest server must never be cloned or rolled back. Our session keys do not expire, so the other servers, given one snapshot of a fresh session, can open every deal ever made to its key. Section F gives this attack on our protocol, which leaves soundness intact. It also shows that statements are malleable: a corrupt lead can alter some parts of a statement and still obtain a proof.

The wallet may have to come back. A deal serves one batch of one circuit, and any server can stop a batch without being blamed. So can an outsider, unless the links to the lead are authenticated, which the protocol itself does not do (Section G). A deal cannot be checked in a mempool, so junk takes up a slot. And until it is wrapped, a proof shows that this protocol was used, for which circuit, and which statements were dropped.

Finally, our circuit is a demonstration, and does not state a payment. A payment in [the registry design](../systems/registry-specification.md), one of our hash-based ledgers, takes over 500 hash calls even without its signature checks, too many for the servers to gain (Section I.4).

## A. Definitions

### A.1 Fields, points and codes

**Two fields.** Wires are interpolated over the small field $K=\mathrm{GF}(2^{16})$. It has an $`\mathbb{F}_2`$-basis $`\beta_0,\ldots,\beta_{15}`$, and $`[c]_u`$ is coordinate $u$ of $c\in K$. Challenges come from its extension $F=\mathrm{GF}(2^{192})$, which has $q=2^{192}$ elements and an $`\mathbb{F}_2`$-basis $`e_0,\ldots,e_{191}`$. We write $F^{\circ}$ for the elements of degree 12 over $K$, that is, $F$ without its subfields of $2^{96}$ and $2^{64}$ elements. The characteristic is 2, so all signs are plus signs. $`F[Y]_{<d}`$ is the space of polynomials of degree below $d$.

**Multilinear extensions.** Put $\mathrm{eq}(\xi,z)=\prod_i(1+\xi_i+z_i)$, where an integer argument stands for its binary digits, lowest first. As polynomials in $\xi\in F^d$, the $\mathrm{eq}(\xi,z)$ with $`z<2^d`$ are linearly independent, have degree $d$ and sum to 1. A tilde marks the multilinear extension of a vector, $\tilde{f}(\xi)=\sum_z\mathrm{eq}(\xi,z)f[z]$. To *fold* a vector at $\rho$ in one variable is to replace its halves $f',f''$ by $(1+\rho)f'+\rho f''$. We often use the Schwartz–Zippel lemma: a nonzero polynomial of total degree $d$ vanishes at a uniform point of $F^j$ with probability at most $d/q$.

**Points and polynomials.** We use the points and the polynomial basis of the additive FFT. Let $s_0(Y)=Y$ and $`s_{i+1}=s_i^2+s_i`$. Each $s_i$ is additive, with degree $2^i$ and derivative 1. Also $`s_{16}=Y^{2^{16}}+Y`$, because $\binom{16}{i}$ is even for $`0<i<16`$. So $s_1$ is nilpotent on $K$ with kernel $`\mathbb{F}_2`$, and $K$ has a basis $\omega_1=1,\omega_2,\omega_4,\ldots$ with $`s_1(\omega_{2^i})=\omega_{2^{i-1}}`$. Number the points of $K$ by $`\omega_x=\sum_ix_i\omega_{2^i}`$, over the binary digits of $`x<2^{16}`$. The roots of $s_i$ are then the first $2^i$ points.

The product $\chi_p=\prod_is_i^{p_i}$, over the binary digits of $p$, is monic of degree $p$ with coefficients in $`\mathbb{F}_2`$. It takes the place of the monomial $Y^p$. Thus $T[p]$ is the coefficient of a polynomial $T$ at $\chi_p$, and a vector $f$ gives the polynomial $\hat{f}=\sum_pf[p]\chi_p$. Evaluation is an inner product, $\hat{f}(Y)=\langle f,\mathrm{ten}(Y)\rangle$ with $\mathrm{ten}(Y)[p]=\chi_p(Y)$. The Reed–Solomon encoding of $f$ is $`\mathrm{Enc}_n(f)=(\hat{f}(\omega_x))_{x<n}`$.

**Levels.** The proof commits to messages at four levels $j=0,\ldots,3$, each 16 times shorter than the last. Put $N_j=108\cdot 2^{12-4j}$. A *level-$`j`$ message* is a vector in $F^{2^{19-4j}}$ that vanishes at indices $N_j$ and above. Its encoding has $`n_j=t_j2^{\mathsf{d}_j}\le 2^{16}`$ positions, split into $t_j$ *strata* of $`2^{\mathsf{d}_j}`$ consecutive positions. The verifier opens one position in each stratum, after $`\mathsf{g}_j`$ bits of proof of work, or *grinding*. The degree bounds are $D_0=N_0/16-1=27{,}647$ and $D_j=N_j-1$ for $j\ge 1$. We require $`D_j<n_j`$ and $t_0\le 256\le n_0$.

**The level-0 code.** Levels 1 to 3 use $`\mathrm{Enc}_{n_j}`$. At level 0 the committed messages are bits. We pack them into symbols $`\sum_{u'<16}\beta_{u'}f[u'+16p]`$ for $p\le D_0$, take the Reed–Solomon encoding over $K$, and write the result in bits again. This map is a matrix of bits, so it extends to an $F$-linear code $\mathrm{C}$ on all level-0 messages. For $`x<n_0`$,

```math
\mathrm{C}(f)[x]=(\langle f,\mathrm{wt}_{x,u}\rangle)_{u<16}\in F^{16},\qquad\text{where}\quad\mathrm{wt}_{x,u}[u'+16p]=[\beta_{u'}\chi_p(\omega_x)]_u\in\mathbb{F}_2.
```

### A.2 Classes and the relation

A circuit consists of $m$ copies of one *lane circuit*, tied to each other and to the statement by linear constraints. Every slot of a batch uses the same circuit, and no constraint joins two slots.

A lane has 13,312 *wires* $v$. Those below 12,800 are *real* and carry the computation. The others are *free* and carry randomness. Two groups of 192 free wires are packed into the *pads*

```math
P(z)=\sum_{a<192}e_az[12800+a],\qquad P'(z)=\sum_{a<192}e_az[12992+a],
```

where $z$ is any vector indexed by wires, with entries in $F$ or $F[Y]$.

A *class* is a circuit together with the protocol's parameters. The parameters are the number of lanes $m$, a power of two with $32\le m\le 1024$; the batch size $B=2^b=32\cdot 2^{\kappa}\le 1024$; the number $k$ of servers; the levels; and a mode. The protocol with a single message is *zero-trip* mode, since no question goes back to the wallet, and the variant of Section B.6 is *one-trip* mode. The circuit has three parts.

- *Gates* $g=(p,u)$, for $`p<768`$ and $`u<16`$, each have three $`\mathbb{F}_2`$-affine forms $a_g,b_g,c_g$ in the real wires. Unused gates have zero forms. We pack the gates sixteen at a time, as $`\Phi_p(z)=\sum_u\beta_u(a_{p,u}b_{p,u}+c_{p,u})(z)`$. On bits, $\Phi_p$ vanishes exactly when all sixteen hold.
- *Ports* are the values that a lane shows to the rest of the circuit. They are linear forms $`U_{\iota}(z)=\sum_v\mathsf{u}_{\iota,v}z[v]`$, whose coefficients $`\mathsf{u}_{\iota,v}\in F`$ are zero on free wires.
- *Glue constraints* $`\varrho=1,\ldots,N_{\mathrm{gl}}`$, with $`N_{\mathrm{gl}}\ge 10`$, are linear equations in the ports of all lanes. They have coefficients $`G_{\varrho,l,\iota}\in F`$, and their right sides $`\mathsf{y}_{\varrho}(\mathsf{x})\in F`$ are public functions of the statement $\mathsf{x}$. A statement's length is a fixed multiple of 32 bytes.

A witness has a bit $w[l,v]$ for each lane $`l<m`$ and real wire $v$. It is *valid* for $\mathsf{x}$ if $a_gb_g=c_g$ on $w[l,\cdot]$ for all $l$ and $g$, and if for all $\varrho$

```math
\sum_{l,\iota}G_{\varrho,l,\iota}U_{\iota}(w[l,\cdot])=\mathsf{y}_{\varrho}(\mathsf{x})\quad\text{in }F.
```

**The demonstration circuit.** In [the circuit of our prototype](../../code/short-proofs/deal-leave-batching/src/class.rs), a lane has 400 words of real wires and 367 words of gates, at 32 bits to a word, or 11,744 gates in all. The input of a BLAKE3 compression is a 32-byte key and a 64-byte message, and we call its three 32-byte thirds *cells*.

- Two selector bits place a 256-bit value among three cells, by two conditional swaps (16 words of gates).
- One compression reads the cells and a port that holds its 64-bit counter (336 carry words and 8 output words). Its block length and flags are constants, the same as in Section B.5's hash.
- A 64-bit addition and a 64-bit AND share their inputs, and the overflow bit is copied to a port (7 words).

To add words $x$ and $x'$, the witness supplies the word $o$ of carries out. With $o^{\uparrow}$ for $o$ shifted up by one bit, the gates are $(x+o^{\uparrow})(x'+o^{\uparrow})=o+o^{\uparrow}$, bit by bit, and the result is $x+x'+o^{\uparrow}$. The 23 ports are 64-bit words, read as elements of the subfield $\mathrm{GF}(2^{64})$.

### A.3 Primitives

The trees and the transcript use a random oracle $\mathcal{G}$, whose calls are separated by a set $\mathcal{T}$ of tweaks (Section B.5). Dealing needs three more primitives, none of which calls $\mathcal{G}$.

- A pseudorandom function $\mathsf{X}(\mathrm{key};\mathrm{label})$ has 256-bit keys, labels of any length, and outputs as long as the label prescribes. Tuples are encoded into labels injectively. The advantage in telling $\mathsf{X}$ under many independent uniform keys from independent random functions is $`\varepsilon_{\mathrm{prf}}`$.
- A KEM has 256-bit shared keys. In its chosen-ciphertext game the attacker may ask for new public keys, and for challenges $(\mathrm{ct},\mathrm{ss})$ under any of them, with the shared keys $\mathrm{ss}$ all real or all uniform. It may have anything decapsulated that is not yet a challenge of that key. Its advantage is $`\varepsilon_{\mathrm{kem}}`$, and $`\delta_{\mathrm{kem}}`$ bounds the probability that some challenge ciphertext does not decapsulate to its real key.
- A signature scheme has forgery probability $`\varepsilon_{\mathrm{sig}}`$ under chosen messages.

These advantages are for attackers that take about as long as the whole game and simulate $\mathcal{G}$ themselves. The theorems take wallets' keys to be independent and uniform. Deriving them from a seed adds the advantage against that derivation, with the seed's other uses in view.

The terms for $\mathsf{X}$ and the KEM grow with the number of keys and challenges. By hybrids, $`\varepsilon_{\mathrm{prf}}`$ for $N$ keys is at most $N$ times the advantage for one key. Likewise $`\varepsilon_{\mathrm{kem}}`$ for $N$ keys and $N'$ challenges is at most $NN'$ times the advantage for one of each, since the reduction changes one challenge at a time and guesses its key. And $`\delta_{\mathrm{kem}}`$ is at most $NN'$ times the average failure rate of one ciphertext, since the attacker sees the keys before it chooses among them. Key search alone makes $`\varepsilon_{\mathrm{prf}}`$ about $TN/2^{256}$ after $T$ trials, which is $2^{-98}$ for $T=2^{128}$ and $N=2^{30}$.

### A.4 Syntax and games

A wallet makes a deal from its secret key, a class, $k$ signed session keys and a pair $(\mathsf{x},w)$. The servers, which hold the shares, are $`\mathsf{H}_1,\ldots,\mathsf{H}_k`$, and $`\mathsf{H}_1`$ also acts as the lead. Slot 0 is kept for masking. So the lead outputs statements $`\mathsf{x}_1,\ldots,\mathsf{x}_{B-1}`$, and a proof that names the set $`S\subseteq\{1,\ldots,B-1\}`$ of accepted slots. The verifier $\mathsf{V}^{\mathcal{G}}$ reads no key.

**Round-by-round knowledge soundness.** We first analyze an interactive *oracle proof*, in which the verifier sends public random challenges and reads a few symbols of the prover's long messages, the oracles. Fiat–Shamir lets a cheater retry any one challenge, so we bound the luck that each challenge can bring, in the manner of [Canetti et al.](https://eprint.iacr.org/2018/1004)

The proof has errors $(\varepsilon_i)$ if there are sets $`\mathrm{Bad}_i(\mathrm{tr})`$ and a deterministic extractor $\mathcal{E}$ with two properties. First, $`\mathrm{Bad}_i(\mathrm{tr})`$ has density at most $\varepsilon_i$ in the $i$-th challenge space, for each prefix $\mathrm{tr}$ that ends with the $i$-th prover message. (A prefix includes the statements and the full oracles.) Second, given any accepted transcript in which no challenge lies in its set, $\mathcal{E}$ returns a valid witness for $`\mathsf{x}_c`$ for every $c\in S$.

**Knowledge soundness.** The attacker plays all wallets and all servers, makes $q_A$ queries to $\mathcal{G}$, and outputs triples of a class number, statements and a proof. It wins if $\mathsf{V}$ accepts a triple and the extractor misses a valid witness for some $c\in S$. The class numbers refer to a finite list, which is fixed before any oracle is drawn.

Extraction is *straight-line*, without rewinding. Classically, the extractor reads the log of the attacker's and $\mathsf{V}$'s queries. In the quantum game it simulates $\mathcal{G}$ by the compressed oracle of [Zhandry](https://eprint.iacr.org/2018/276), which keeps a database of queries in superposition. After $\mathsf{V}$ has run, it makes $\mathsf{V}$'s calls a second time and measures the database once. Without quantum RAM, the simulation takes time quadratic in the number of queries, as in Theorem 4.2 of [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270). A reduction that uses the witnesses pays that time, on the order of $2^{120}$ for $2^{60}$ queries.

**Zero knowledge.** One server $\mathsf{H}$ is honest. A classical attacker $\mathcal{A}^{\mathcal{G}}$ plays the other servers, the lead's role, any wallets of its own and the network. It gets the verification key of $\mathsf{H}$, and may use these oracles in any order.

- *Open* (class, index $i$) starts a session of $\mathsf{H}$ and returns its signed key. It is used at most $N_s$ times.
- *Deal* (wallet, class, signed keys, $\mathsf{x}$, $w$) returns an honest wallet's whole message. The witness must be valid for $\mathsf{x}$, and $\mathsf{H}$ must be among the servers named. It is used at most $N_d$ times.
- *Send* (session, message) returns the session's answer.
- *Expose*, once every session has closed, returns the whole state of $\mathsf{H}$, which by then is its signing key. It disables *Deal*.

Dealing is deterministic, so a repeated request returns the same bytes and shows that $w$ is unchanged. We count this as leakage. No two *Deal* requests may agree in wallet, class, key list, $\mathsf{x}$ and $w$, whatever their signatures, and a repeat is asked for by naming the earlier deal, whose bytes both worlds return again. Repeats do not count toward $N_d$, and may follow *Expose*. So the simulator learns the statements and the *pattern of repeats*, that is, which requests are equal. Deals that do not name $\mathsf{H}$ may be added under the same rule, with their $w$ handed to the simulator. Honest wallets' keys are never exposed.

In the ideal world a simulator answers all oracles, and may program $\mathcal{G}$, without seeing the $w$ of any deal that names $\mathsf{H}$. The advantage is the difference between the probabilities that $\mathcal{A}$ outputs 1 in the two worlds. The lead's role has no secret input, so an honest lead and further honest servers are special cases of the attacker.

**Robustness.** All servers are honest, and their links to the lead are authentic and reliable. The attacker plays wallets alongside the honest ones. It wins if $\mathsf{V}$ rejects, or if an honest deal that was delivered unchanged into a slot of its session is not in $S$.

## B. The construction

### B.1 Polynomials of a table

**Tables.** The lanes sit at the points $`I=\{\omega_l:l<m\}`$, which have the vanishing polynomial $\mathsf{Z}=\chi_m$ and the Lagrange basis $\lambda_l$. A wire's polynomial is masked by $\mathsf{Z}$ times a polynomial with 12 random coefficients in $K$. These 192 bits are exactly enough to hide its value at one point of $F^{\circ}$.

We treat lane bits and mask bits alike. A *plane* $\pi$ is either a lane $`l<m`$ or a *mask* $(i,u)$, with $`i<12`$ and $`u<16`$, and for a mask we put $`\lambda_{(i,u)}=\mathsf{Z}\chi_i\beta_u`$. A *table* has a bit $w[\pi,v]$ for every plane and wire. Its *core* is the part on lanes and real wires, where the witness goes, and the rest is its *free part*. The polynomial of wire $v$ is

```math
W_v=\sum_{\pi}w[\pi,v]\lambda_{\pi}\in K[Y]_{<m+12},\qquad\text{so that}\quad W_v(\omega_l)=w[l,v].
```

**Helpers.** If the core satisfies the gates, $\mathsf{Z}$ divides each of the 768 polynomials $\Phi_p(W)$, with a quotient of degree at most $m+22$. The wallet supplies the quotients by their values on the next $m+32$ points, $`I'=\{\omega_x:m\le x<2m+32\}`$, whose Lagrange basis is $`\lambda'_d`$ for $d\in I'$. The lead will see a combination of the quotients in full, so the wallet adds one more polynomial, made from the pads, to mask it.

A *helper* is any element $\mathsf{Q}$ of $(K^{768}\times F)^{I'}$, with entries $`\mathsf{Q}[d]_p`$ and $`\mathsf{Q}[d]_{*}`$. The *true helper* of a table whose core satisfies the gates is

```math
\mathsf{Q}[d]_p=(\Phi_p(W)/\mathsf{Z})(d),\qquad\mathsf{Q}[d]_{*}=(P(W)+\chi_{16}P'(W))(d).
```

A *share* is a pair $\mathsf{s}=(w,\mathsf{Q})$ of any table and any helper. Shares add bit by bit.

**Linear queries.** A challenge $\tau\in F^{10}$ compresses the gates into one, and a challenge $\theta\in F$ does the same for the glue constraints:

```math
\Phi_{\tau}=\sum_{p<768}\mathrm{eq}(\tau,p)\Phi_p,\qquad\Theta_{\iota}=\sum_l\lambda_l\sum_{\varrho}\theta^{\varrho}G_{\varrho,l,\iota},\qquad\mathsf{y}(\mathsf{x})=\sum_{\varrho}\theta^{\varrho}\mathsf{y}_{\varrho}(\mathsf{x}).
```

With a point $r\in F$, these give three additive maps on shares:

```math
E(\mathsf{s})=\sum_{d\in I'}\lambda'_d\Big(\sum_p\mathrm{eq}(\tau,p)\mathsf{Q}[d]_p+\mathsf{Q}[d]_{*}\Big),\qquad y(w)=\sum_{\omega\in I}\sum_{\iota}(\Theta_{\iota}U_{\iota}(W))(\omega),\qquad\hat{w}[v]=W_v(r).
```

The polynomial $E(\mathsf{s})$ is the compressed quotient with its mask. The value $y(w)$ is the left side of the compressed glue constraint, and should equal $\mathsf{y}(\mathsf{x})$. The vector $\hat{w}$ of all wires at $r$ is the *fold* of the table.

The verifier must also be convinced of the values $y(w)$, which are sums over $I$. The sum of a polynomial over $I$ is one of its coefficients (Lemma 2). So the lead will send a single polynomial $T$ that combines the summands of all slots, and the verifier will fix that coefficient and test $T$ at $r$. The pads of a random table in slot 0 mask $T$, and their contribution $\sigma$ to the sum is announced in advance. For tables $`w_0,\ldots,w_{B-1}`$ and weights $\gamma'\in F^B$, put

```math
\sigma(w_0)=\sum_{\omega\in I}P(W_0)(\omega),\qquad T(w)=\sum_{\iota}\Theta_{\iota}\sum_{c\ge 1}\gamma'_cU_{\iota}(W_c)+P(W_0)+\mathsf{Z}P'(W_0)\in F[Y]_{<2m+12}.
```

**Rows.** A row of the committed matrix holds one plane of 32 slots. Write a slot's number as $c=\mathrm{lo}+2^{\kappa}\mathrm{hi}$ with $`\mathrm{lo}<2^{\kappa}`$ and $`\mathrm{hi}<32`$, and fix an injective map $\mathrm{pos}(\mathrm{hi},v)$ into $[4096,N_0)$. Then $\mathrm{row}(\mathrm{lo},\pi)$ is the level-0 message with the bit $w_c[\pi,v]$ at $\mathrm{pos}(\mathrm{hi},v)$, a *tail* of 4,096 bits at the indices below 4,096, and zeros elsewhere. The tail makes up 256 symbols, the coefficients of $`\chi_0,\ldots,\chi_{255}`$, so a random tail hides any 256 positions of the row's encoding.

The *row fold* $`f_{\mathrm{lo}}=\sum_{\pi}\lambda_{\pi}(r)\,\mathrm{row}(\mathrm{lo},\pi)`$ is where combining rows and evaluating wires coincide. It consists of the folds $`\hat{w}_c`$ of its 32 slots, and a *tail fold* in $F^{4096}$.

### B.2 Dealing

Every server expands its share from a short key, and the wallet sends one correction that makes the shares add up. A further server therefore adds only a ciphertext to the deal.

The wallet has a secret key $\mathrm{dk}$, which can be derived from its seed. It fetches $`(\mathrm{pk}_i,\mathrm{sig}_i)`$ from $k$ servers with distinct verification keys, and checks that $`\mathrm{sig}_i`$ signs ($`\mathrm{pk}_i`$, class, $i$). It also checks that $w$ is valid. With $\mathrm{sid}$ for the string (class, $`\mathrm{pk}_1,\ldots,\mathrm{pk}_k`$), it deals as follows.

1. Encapsulate $`(\mathrm{ct}_i,\mathrm{ss}_i)`$ to $`\mathrm{pk}_i`$, with the randomness $\mathsf{X}(\mathrm{dk};\mathrm{sid},\mathsf{x},w,i)$. Expand the share $`R_i=\mathsf{X}(\mathrm{ss}_i;\mathrm{sid},\mathsf{x},i)`$.
2. Extend $w$ to a table whose free part is that of $\sum_iR_i$. Compute its true helper $\mathsf{Q}$, and put $\mathsf{s}=(w,\mathsf{Q})$.
3. Send $\mathsf{x}$, the ciphertexts $`\mathrm{ct}_1,\ldots,\mathrm{ct}_k`$, and the correction $\Delta=\mathsf{s}+\sum_iR_i$.

The correction is zero on the free part, so it takes $1600m+1560(m+32)$ bytes. The first term is the core and the second is the helper.

Wherever a class is signed, hashed or used in a label, it stands for its full description. That includes the field bases, all layouts, the convention for writing the helper (Section F), a protocol identifier and the names of the primitives.

### B.3 A server's session

To open a session, $`\mathsf{H}_i`$ draws a KEM key pair and a key $\mathrm{hk}$ from true randomness, and signs ($\mathrm{pk}$, class, $i$). It then answers five messages.

- **H1, commit.** The input is a key list with $\mathrm{pk}$ in position $i$, and $`(\mathsf{x}_c,\mathrm{ct}_c)`$ for each slot $`1\le c<B`$, with $\Delta_c$ if $i=1$. The share $`\mathsf{s}_{i,c}`$ is $`\mathsf{X}(\mathrm{ss};\mathrm{sid},\mathsf{x}_c,i)`$ for the decapsulated key $\mathrm{ss}$, or zero if there is none. In either case $`\mathsf{H}_1`$ adds $\Delta_c$ to it. Expand from $\mathsf{X}(\mathrm{hk};\cdot)$ the whole table $`w_{i,0}`$, all tails, and one 256-bit salt per position. Encode all rows by $\mathrm{C}$, and build the salted tree of columns. Erase the secret KEM key. Output the root and $`\sigma_i=\sigma(w_{i,0})`$.
- **H2, compress.** The input is $(\tau,\theta)$. For every $c\ge 1$, output $`E_{i,c}=E(\mathsf{s}_{i,c})`$, as values on $I'$, and $`y_{i,c}=y(w_{i,c})`$. The $`\Theta_{\iota}`$ come from the session's own class.
- **H3, combine the glue.** The input is any $\gamma'\in F^B$. Output $`T_i=T(w_{i,\cdot})`$.
- **H4, fold.** The input is $r$. Refuse unless $r\in F^{\circ}$. Output all row folds $`f_{i,\mathrm{lo}}`$.
- **H5, open.** The input is at most 256 positions. Output their columns, salts and paths, and the roots of all strata. Erase everything and close.

**The one-answer rule.** Each message is answered once, and in this order. A refused or malformed message changes nothing. A timeout erases and closes the session. The session lives in memory that is never copied or rolled back.

A server checks no Fiat–Shamir value, no other server's root and no set of slots. Privacy does not need such checks, since Theorem 3 holds however the challenges are chosen, but without them statements are malleable (Section F).

### B.4 The oracle proof

The lead is the prover. It fills a slot whose deal is missing or has the wrong length with zeros. It forwards challenges to the servers and adds their answers, so $\sigma,E_c,y_c,T$ and $`f_{\mathrm{lo}}`$ are the sums over $i$, and $E_0=0$. The steps give the honest value of each message. Challenges are uniform, and lie in $F$ unless we say otherwise.

Several steps run a sumcheck, which reduces a claimed sum $\Gamma$ over a Boolean cube to a claim about one point. In each *round* the prover describes the polynomial $`\mathsf{p}=\sum_i\mathsf{p}_iY^i`$ that leaves one variable free and sums over the remaining ones. A *cubic* round sends $`(\mathsf{p}_0,\mathsf{p}_2,\mathsf{p}_3)`$, and a *plain* round has $`\mathsf{p}_3=0`$ and sends $`(\mathsf{p}_0,\mathsf{p}_2)`$. The verifier sets $`\mathsf{p}_1=\Gamma+\mathsf{p}_2+\mathsf{p}_3`$, so that $\mathsf{p}(0)+\mathsf{p}(1)=\Gamma$. It then draws $\rho$ and puts $\Gamma:=\mathsf{p}(\rho)$.

Steps 1 to 4 use the answers to H1 to H4, and turn the batch into equations at the point $r$.

**Step 1: commit to the wires.** Send $`\mathsf{x}_1,\ldots,\mathsf{x}_{B-1}`$, the servers' oracles $u^{(1)},\ldots,u^{(k)}$, and $\sigma$. An oracle's symbol at $`x<n_0`$ is a column, which lists 16 bits for every row. Put $u=\sum_iu^{(i)}$. The verifier draws $(\tau,\theta)\in F^{11}$.

**Step 2: commit to the quotients.** For $d\in I'$, let $\mathrm{row}'(d)$ be the bit message with coordinate $a$ of $E_c(d)$ at index $256c+a$, and zeros elsewhere. Send the oracle $u'$ of their encodings. Also send the slots that pass the glue test, $`S_1=\{c\ge 1:y_c=\mathsf{y}(\mathsf{x}_c)\}`$. The verifier checks that $0\notin S_1$ and draws $\xi'\in F^b$. Put $`\gamma'_c=\mathrm{eq}(\xi',c)`$ on $S_1$ and 0 elsewhere.

**Step 3: the glue.** Send $T[p]$ for all $`p<2m+12`$ except $p=m-1$. The verifier fills in the coefficient that the statements demand, $`T[m-1]=\sigma+\sum_c\gamma'_c\mathsf{y}(\mathsf{x}_c)`$. It draws $r$, and rejects unless $r\in F^{\circ}$.

The equations at $r$ use four functions of a fold $z\in F^{13312}$. The first two serve the gates and the last two serve the glue. With $`\psi_{(p,u)}=\mathrm{eq}(\tau,p)\beta_u`$, they are

```math
\ell_0(z)=\sum_g\psi_ga_g(z)b_g(z),\qquad\ell_1(z)=\sum_g\psi_gc_g(z)+\mathsf{Z}(r)(P(z)+\chi_{16}(r)P'(z)),
```

```math
\ell_2(z)=\sum_{\iota}\Theta_{\iota}(r)U_{\iota}(z),\qquad\ell_3(z)=P(z)+\mathsf{Z}(r)P'(z).
```

Let $`f'=\sum_d\lambda'_d(r)\,\mathrm{row}'(d)`$. From $`(f_{\mathrm{lo}})`$ and $f'$, or from any messages in their place, we read the wires of slot $c$ as $`z_c[v]=f_{\mathrm{lo}}[\mathrm{pos}(\mathrm{hi},v)]`$ and its quotient as $\epsilon_c=\sum_ae_af'[256c+a]$. The slot's *defect* is

```math
\mathrm{df}_c=(\ell_0+\ell_1)(z_c)+\mathsf{Z}(r)\epsilon_c.
```

This is the $ab+c+\mathsf{Z}\mathsf{Q}$ of our first example, taken at $r$. The pads in $\ell_1$ cancel the mask on the quotient.

**Step 4: drop the bad deals.** Send $`S=\{c\in S_1:\mathrm{df}_c=0\}`$. The verifier checks that $S\subseteq S_1$ and draws $(\xi,\nu)\in F^{b+1}$. Put $\gamma_c=\mathrm{eq}(\xi,c)$ on $S$ and 0 elsewhere. Let $\Omega'$ be the vector with $\Omega'[256c+a]=\gamma_c\mathsf{Z}(r)e_a$ for $`a<192`$, and zeros elsewhere.

It remains to show that the defects vanish on $S$ and that $`T(r)=\sum_c\gamma'_c\ell_2(z_c)+\ell_3(z_0)`$. Steps 5 to 7 add these equations with the weights $\gamma_c$ and $\nu$, and reduce the sum to one inner product.

**Step 5: sum over the slots.** Send the quotients' part of the sum, $`\epsilon^{*}=\langle\Omega',f'\rangle=\sum_c\gamma_c\mathsf{Z}(r)\epsilon_c`$. Starting from $`\Gamma=\epsilon^{*}+\nu T(r)`$, run $b$ cubic rounds, the variables of $\mathrm{lo}$ first, on this function of $\rho\in F^b$:

```math
\tilde{\gamma}(\rho)\,(\ell_0+\ell_1)(\tilde{z}(\rho))+\nu\tilde{\gamma}'(\rho)\,\ell_2(\tilde{z}(\rho))+\nu\,\mathrm{eq}(\rho,0)\,\ell_3(\tilde{z}(\rho)).
```

Let $`\rho=(\rho_{\mathrm{lo}},\rho_{\mathrm{hi}})`$ be the challenges. The slots have now merged into one vector of wires, $`z^{*}=\tilde{z}(\rho)`$, and the row folds into one message, $`f=\sum_{\mathrm{lo}}\mathrm{eq}(\rho_{\mathrm{lo}},\mathrm{lo})f_{\mathrm{lo}}`$.

**Step 6: sum over the gates.** Send $`\ell_i^{*}=\ell_i(z^{*})`$ for $`i<4`$. The verifier checks that $\Gamma$ equals the function above with these values. Only $\ell_0$ is quadratic, and it gets a sumcheck of its own. Number the gates below $2^{14}$, with zero weight and zero forms at unused numbers, and put $`a[g]=a_g(z^{*})`$ and $`b[g]=b_g(z^{*})`$. Starting from $`\Gamma=\ell_0^{*}`$, run 14 cubic rounds on $\tilde{\psi}\tilde{a}\tilde{b}$, with challenges $\varsigma$. Send $`a^{*}=\tilde{a}(\varsigma)`$ and $`b^{*}=\tilde{b}(\varsigma)`$. The verifier checks that $`\Gamma=\tilde{\psi}(\varsigma)a^{*}b^{*}`$.

Five affine claims about $`z^{*}`$ are left, and the verifier draws $\alpha$ to combine them. Write the affine function $\sum_g\mathrm{eq}(\varsigma,g)(\alpha a_g+\alpha^2b_g)+\alpha^3\ell_1+\alpha^4\ell_2+\alpha^5\ell_3$ as $M_0+\langle M,z\rangle$, and put

```math
\Gamma=M_0+\alpha a^{*}+\alpha^2b^{*}+\alpha^3\ell_1^{*}+\alpha^4\ell_2^{*}+\alpha^5\ell_3^{*}.
```

Let $`\Omega[\mathrm{pos}(\mathrm{hi},v)]=\mathrm{eq}(\rho_{\mathrm{hi}},\mathrm{hi})M[v]`$, with zeros elsewhere. Then $`\langle\Omega,f\rangle=\langle M,z^{*}\rangle`$, and the claim is that this equals $\Gamma$.

**Step 7: merge the two inner products.** There is one claim about $\langle\Omega,f\rangle$ and one about $\langle\Omega',f'\rangle$. Send the cross terms $\mathsf{c}=\langle\Omega,f'\rangle$ and $\mathsf{c}'=\langle\Omega',f\rangle$. The verifier draws $(\eta,\vartheta)$. The new claim is $\langle f_1,\Omega_1\rangle=\Gamma$, where

```math
f_1=f+\eta f',\qquad\Omega_1=\Omega+\vartheta\Omega',\qquad\Gamma:=\Gamma+\eta\mathsf{c}+\vartheta\mathsf{c}'+\eta\vartheta\epsilon^{*}.
```

The message $f_1$ is a combination of committed rows. So from the columns at a position $x$, the verifier can compute what its encoding should be there:

```math
\bar{u}_0[x]=\sum_{\mathrm{lo},\pi}\mathrm{eq}(\rho_{\mathrm{lo}},\mathrm{lo})\lambda_{\pi}(r)\,u[x](\mathrm{lo},\pi)+\eta\sum_d\lambda'_d(r)\,u'[x](d)\in F^{16}.
```

Steps 8 and 9 prove the inner product by shrinking the message until it can be sent, as in the Ligerito scheme of [Novakovic and Angeris](https://eprint.iacr.org/2025/1187). An opened position of the old encoding is one more linear equation in the message, so it simply joins the claim.

**Step 8: shrink the message.** For $j=1,2,3$, do the following.

1. Split $f_j$ into 16 rows, where row $i$ is $p\mapsto f_j[16p+i]$. Send the oracle $u_j$, whose symbol at $x$ lists $`\mathrm{Enc}_{n_j}(\text{row }i)[x]`$ for $`i<16`$. The verifier draws $\zeta$. Send $`\mathsf{o}=\hat{f}_j(\zeta)`$ and a nonce.
2. In the *query round on level $j-1$*, the verifier independently draws $`\mathsf{g}_{j-1}`$ check bits, one position $x_o$ in each stratum $o$, and $\delta\in F$. It rejects unless the check bits are zero. It multiplies each equation in the table below by its coefficient, and adds the weight vector to $\Omega_j$ and the value to $\Gamma$.
3. Run four plain rounds on $`\tilde{f}_j\tilde{\Omega}_j`$ over the low variables. Folding $f_j$, $\Omega_j$ and the 16 rows of $u_j$ at their challenges gives $`f_{j+1}`$, $`\Omega_{j+1}`$ and $`\bar{u}_j`$.

| Equation | For | Coefficient |
| --- | --- | --- |
| $\langle f_j,\mathrm{ten}(\zeta)\rangle=\mathsf{o}$ | each $j$ | $\delta$ |
| $`\langle f_1,\mathrm{wt}_{x_o,u}\rangle=\bar{u}_0[x_o]_u`$ | $j=1$, each stratum $o$ and $`u<16`$ | $\delta^{2+16o+u}$ |
| $`\langle f_j,\mathrm{ten}(\omega_{x_o})\rangle=\bar{u}_{j-1}[x_o]`$ | $j>1$, each stratum $o$ | $\delta^{2+o}$ |

**Step 9: finish.** Send the 108 entries of $f_4$ and a nonce. Run the query round on level 3, without the $\zeta$ equation, and then seven plain rounds with challenges $\rho'$, on $f_4$ extended by zeros to 128 entries. The verifier accepts if and only if $`\tilde{f}_4(\rho')\tilde{\Omega}_4(\rho')=\Gamma`$ and none of the 19 plain challenges is zero.

The check bits are the grinding. Once challenges come from a hash, the honest lead sends the least nonce below $`2^{\mathsf{g}_j+8}`$ that makes the $`\mathsf{g}_j`$ bits zero. The helper itself is never committed or opened, and enters the proof only through $E_c$.

### B.5 Hash, trees and transcript

Merkle trees and Fiat–Shamir turn the oracle proof into a public one. All hashing uses $`h_{\mathsf{t}}(\mathrm{key},\mathrm{msg})`$, the first 32 bytes of one keyed BLAKE3 compression, whose 64-bit counter holds the tweak $\mathsf{t}\in\mathcal{T}$. The block length is 64, and the flags are those of a keyed hash of one block (chunk start, chunk end, root and keyed hash). A tweak injectively encodes the kind of call, the class number, the tree (one of $k+4$), a step or height, and an index or squeeze counter. So its 64 bits limit the number of classes and of servers. [The prototype](../../code/short-proofs/deal-leave-batching/src/hash.rs) gives these fields 4, 8, 4, 16 and 32 bits and keeps eight tree numbers for servers, which allows 256 classes and 8 servers.

We model these calls as the random oracle $\mathcal{G}$. The attacker is free to choose the key, which is the chaining value, so this is an assumption about the compression function and not only about the hash (see [the page on hash modes](../systems/hash-modes.md)). The circuit computes the same function, and we keep the two uses apart. A class is *admissible* if, in every valid witness, each lane's counter lies outside $\mathcal{T}$.

- *Leaf.* The symbol at $x$ is hashed by a chain that takes 64 bytes per call and passes the digest on as the next key. In the trees of $u^{(1)},\ldots,u^{(k)}$ the first key is the salt, and a leaf takes $`L_{\mathrm{lf}}=2^{\kappa}(m+192)/32`$ calls. In the other trees the first key is zero.
- *Stratum tree.* Each stratum has a ternary tree, whose calls hold three digests in their three cells. Cells without a child are free proof data.
- *Root.* The stratum roots are chained from the zero key, two per call.
- *Transcript.* The state starts at zero and absorbs 64 bytes per call, with each message padded by zeros. Every root fills one cell, and $\sigma$ lies in one cell. The first cell is a digest of the class description and the key list, which our proofs treat as free data.
- *Challenge.* The input of a round's last call is hashed under successive squeeze counters, giving blocks $`h_{\mathsf{t},0},h_{\mathsf{t},1},\ldots`$, and the challenge is cut from disjoint bits of them. Block 0 is also the next state.

$\mathsf{V}$ checks that the proof has the length that the class fixes, replays the transcript, opens one leaf per stratum in each tree, and adds the $k$ opened columns.

### B.6 One-trip mode

The helper is at least half of the correction $\Delta$, and the proof uses only one combination of it. A wallet that waits for $\tau$ can send just that combination.

In this mode shares have no helper, so $\Delta$ takes $1600m$ bytes. Let $`\mathsf{r}_i(\tau)=\mathsf{X}(\mathrm{ss}_i;\mathrm{sid},\mathsf{x},i,\tau)\in F^{I'}`$. Asked about any $\tau$, the wallet recomputes its deal, with the true helper in $\mathsf{s}$, and sends $`\mathsf{m}(\tau)=E(\mathsf{s})+\sum_i\mathsf{r}_i(\tau)`$, which takes $24(m+32)$ bytes. In H2 each server outputs $`\mathsf{r}_i(\tau)`$ as $`E_{i,c}`$, and the lead adds $\mathsf{m}(\tau)$. The verifier is unchanged.

The zero-knowledge game gains an oracle *Answer* (deal, $\tau$), with no limit on its use. A wallet that does not remember the deal must treat the question as a new request, and repeat the checks of Section B.2 and its choice of servers. If the request repeats an earlier one, the game counts it as *Answer* on that deal. Otherwise it counts as *Deal* followed by *Answer*, and like any *Deal* it must have a valid witness and come before *Expose*. Which case holds is part of the pattern of repeats.

## C. Algebraic and coding lemmas

Lemmas 1 and 3 to 8, and Section E, follow [the batch prover for verifier traces](../recursion/verifier-trace-batch-prover.md), except that Lemma 6 lets each row have its own basis. We begin by checking that the circuit and the polynomials say what we intend.

**Lemma 1 (the demonstration circuit).** The gates of the demonstration circuit hold in a lane if and only if the swap products, carries, outputs, sum, AND and overflow bit have their true values. So in a valid witness of an admissible class on this lane circuit, every output is the value of the concrete compression function at a counter outside $\mathcal{T}$. The relation and the oracle use disjoint parts of one function.

*Proof.* For bits, $(x+c)(x'+c)+c=xx'+xc+x'c$ is the majority. So gate $i$ of an addition says that $o_i$ is the majority of $`x_i,x'_i,o_{i-1}`$. By induction on $i$, $o$ is the carry word and $x+x'+o^{\uparrow}$ is the sum. Now induct along the additions, since exclusive-or, rotation and the message permutation are linear. The other gates state a product or an equality directly. $\square$

**Lemma 2 (identities).**

- (a) For every polynomial $T$, $`\sum_{\omega\in I}T(\omega)=T[m-1]`$.
- (b) For all tables, $`T(w)[m-1]=\sigma(w_0)+\sum_{c\ge 1}\gamma'_cy(w_c)`$.
- (c) If $`\mathrm{err}_{\varrho}`$ is the error of glue constraint $\varrho$ on $w$, then $`y(w)+\mathsf{y}(\mathsf{x})=\sum_{\varrho}\theta^{\varrho}\mathrm{err}_{\varrho}`$.
- (d) If the core of $w$ satisfies the gates and $\mathsf{Q}$ is the true helper, then $`E(\mathsf{s})=\Phi_{\tau}(W)/\mathsf{Z}+P(W)+\chi_{16}P'(W)`$, of degree below $m+28$.
- (e) Let $`f_{\mathrm{lo}}`$ and $f'$ be the folds of any bit messages $\mathrm{row}(\mathrm{lo},\pi)$ and $\mathrm{row}'(d)$. Read tables $w_c$ from the first, and polynomials $`E_c=\sum_d\lambda'_d\sum_ae_a\mathrm{row}'(d)[256c+a]`$ from the second. Put $`\Xi_c=\Phi_{\tau}(W_c)+\mathsf{Z}\cdot(P(W_c)+\chi_{16}P'(W_c)+E_c)`$. Then $\deg\Xi_c\le 2m+31$ and $`\mathrm{df}_c=\Xi_c(r)`$. If $`\gamma'_0=0`$, then also $`T(w)(r)=\sum_c\gamma'_c\ell_2(z_c)+\ell_3(z_0)`$.

*Proof.* (a) For $p\ge m$, $\chi_p$ has a factor $s_i$ with $2^i\ge m$, which vanishes on $I$. For degree below $m$, Lagrange's formula with $\mathsf{Z}'=1$ shows that the sum is the coefficient of $Y^{m-1}$. This is $T[m-1]$, as $\chi_p$ is monic of degree $p$. (b) Apply (a), and recall that $\mathsf{Z}$ vanishes on $I$. (c) Insert the values $`\Theta_{\iota}(\omega_l)`$ and $W_v(\omega_l)$. (d) The summands have degrees at most $m+22$, $m+11$ and $m+27$. So both sides have degree below $m+32$, and they agree on $I'$. (e) We have $`z_c[v]=W_{c,v}(r)`$ and $\epsilon_c=E_c(r)$, and evaluation at $r$ is a ring map. $\square$

At level 0 the prover commits to bits, but the verifier combines rows with coefficients in $F$. The next lemma says that over $F$ the code is 16 Reed–Solomon codes side by side, and that we can get back from there to bits.

**Lemma 3 (level-0 code).**

- (a) For $`t<16`$, a symbol $c\in F^{16}$ and a message $f$, put $c^{(t)}=\sum_u\beta_u^{2^t}c_u$ and $f^{(t)}[p]=\sum_u\beta_u^{2^t}f[u+16p]$. Both $`c\mapsto(c^{(t)})_t`$ and $`f\mapsto(f^{(t)})_t`$ are $F$-linear bijections, and $\mathrm{C}(f)[x]^{(t)}=\widehat{f^{(t)}}(\omega_x^{2^t})$. So a word agrees with a codeword on a set $\mathcal{S}$ if and only if each of its 16 components agrees on $\mathcal{S}$ with a polynomial of degree at most $D_0$, taken at the distinct points $\omega_x^{2^t}$.
- (b) Distinct codewords agree on at most $D_0$ symbols.
- (c) Let $v_i\in F$ be independent over $`\mathbb{F}_2`$, and let $u^i$ be words with symbols in $`\mathbb{F}_2^{16}`$. Suppose that $\sum_iv_iu^i=\mathrm{C}(f)$ on a set $\mathcal{S}$ with $|\mathcal{S}|>D_0$. Then $f=\sum_iv_if^i$ for bit messages $f^i$ with $u^i=\mathrm{C}(f^i)$ on $\mathcal{S}$.

*Proof.* (a) The matrix $`(\beta_u^{2^t})_{t,u}`$ is invertible, since a nonzero vector in its left kernel would give a nonzero additive polynomial of degree at most $2^{15}$ that vanishes on all of $K$. Both sides of the formula are $F$-linear in $f$, so take the unit vector at $u'+16p$. The left side is $`\sum_u\beta_u^{2^t}[\beta_{u'}\chi_p(\omega_x)]_u=(\beta_{u'}\chi_p(\omega_x))^{2^t}=\beta_{u'}^{2^t}\chi_p(\omega_x^{2^t})`$, because squaring fixes bits and the coefficients of $\chi_p$.

(b) Distinct messages differ in some $f^{(t)}$.

(c) Interpolation over $K$ on $D_0+1$ points of $\mathcal{S}$ gives bit messages $f^i$ with $\mathrm{C}(f^i)=u^i$ there. By (b), $f=\sum v_if^i$. So $\sum_iv_i(u^i+\mathrm{C}(f^i))=0$ on all of $\mathcal{S}$. Each word $u^i+\mathrm{C}(f^i)$ consists of bits, so each term vanishes. $\square$

A cheating prover may commit to words that are not codewords. We then follow every codeword that agrees with the word in enough positions. Fix a level, drop its index, and choose an integer *threshold* $A\le n$ with $A^2>nD$, so that $A>D$. An *interleaved word* $u$ has several rows, each a word for the level's code. Its *list* $\Lambda(u)$ is the set of tuples of messages whose encodings all agree with the rows of $u$ on a common set of at least $A$ positions. Dropping rows maps lists into lists. The Johnson bound keeps every list short.

**Lemma 4 (list size).** $|\Lambda(u)|\le L:=\lfloor n(A-D)/(A^2-nD)\rfloor$.

*Proof.* Two distinct tuples differ in some row, so their agreement sets share at most $D$ points (by Lemma 3b at level 0). Shrink each of $N$ such sets to size $A$, and let $c_x$ count the sets that contain $x$. Then $(NA)^2/n\le\sum c_x^2\le NA+N(N-1)D$. $\square$

The verifier tests only a random combination of the rows. We need to know that where the combination agrees with a codeword, so does every row, unless the challenge is one of a few. This property is called *mutual correlated agreement*. The letters of the next lemma are local to it.

**Lemma 5 (correlated agreement).** Let $\mathbb{L}$ be a field of characteristic 2, let $\alpha_1,\ldots,\alpha_n\in\mathbb{L}$ be distinct, and let $`1\le D<A\le n`$ and $\ell\ge 1$. Given $f^0,\ldots,f^{\ell}\in\mathbb{L}^n$, put $f_i(Z)=\sum_kf_i^kZ^k$. Call $z\in\mathbb{L}$ *bad* if some $P_z$ of degree at most $D$ has an agreement set $`\mathcal{S}_z=\{i:P_z(\alpha_i)=f_i(z)\}`$ of size at least $A$, while some $f^k$ agrees on $`\mathcal{S}_z`$ with no polynomial of degree at most $D$. A *certificate* is a triple of positive integers $(\mathsf{m},\mathsf{b},\mathsf{h})$ with $D\mathsf{b}\le\mathsf{m}A$, $\mathsf{h}\ge\ell\max(\mathsf{b},\mathsf{m})$ and

```math
\sum_{j=0}^{\mathsf{b}}(\mathsf{m}A-Dj)(\mathsf{h}+1-\ell j)>n\sum_{k=0}^{\mathsf{m}-1}(\mathsf{m}-k)(\mathsf{h}+1-\ell k).
```

Given a certificate, and with $\vartheta=(n-D)/(A-D)$, the number of bad $z$ is at most

```math
\mathcal{N}^{(\ell)}=\lfloor(2\mathsf{b}-1)\mathsf{h}+\vartheta(\ell\mathsf{b}+\mathsf{h}(1+4D\mathsf{b}))+\ell(n-D-1)\mathsf{b}\rfloor.
```

*Proof.* This is part 1 of the theorem of [the page on correlated agreement](johnson-correlated-agreement.md), read through Lemma 1(a) there. Under the two side conditions no factor in the sums is negative, so the triple is a certificate in the sense of that page, with the same bound. $\square$

The bound comes from Lemma 5.3 of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056). We use it in the following form, which traces each member of a combined word's list back to the rows that were combined.

**Lemma 6 (parents).** For each of finitely many rows $\mathsf{r}$, let $u^{0,\mathsf{r}},\ldots,u^{\ell,\mathsf{r}}$ be words over $F$, and let $`\Psi_{0,\mathsf{r}},\ldots,\Psi_{\ell,\mathsf{r}}`$ be a basis of $`F[Y]_{<\ell+1}`$. Let $u(z)$ have the rows $`\sum_i\Psi_{i,\mathsf{r}}(z)u^{i,\mathsf{r}}`$. Call $z\in F$ *exceptional* if, on some set $\mathcal{S}$ of size at least $A$, all rows of $u(z)$ are codewords and some $u^{i,\mathsf{r}}$ is not.

At most $\mathcal{N}^{(\ell)}$ values are exceptional at levels $j\ge 1$, and at most $16\mathcal{N}^{(\ell)}$ at level 0. For any other $z$, each $f\in\Lambda(u(z))$ has the rows $`\sum_i\Psi_{i,\mathsf{r}}(z)f^{i,\mathsf{r}}`$ for a tuple $(f^{i,\mathsf{r}})$ in the list of all the $u^{i,\mathsf{r}}$. This tuple, the *parent* of $f$, has exactly the same agreement set as $f$.

*Proof.* An invertible change of the words of each row makes $`\Psi_{i,\mathsf{r}}=Y^i`$, and does not affect whether all of them are codewords on $\mathcal{S}$. At level 0, Lemma 3a shows that an exceptional $z$ is exceptional for one of 16 families of Reed–Solomon words with the same $n,D,A$. So take Reed–Solomon words, with rows numbered from 0.

We pack all the rows into one word over the rational function field $\mathbb{L}=F(\mathsf{z})$, putting $`\phi^i=\sum_{\mathsf{r}}\mathsf{z}^{\mathsf{r}}u^{i,\mathsf{r}}`$. If $z$ is exceptional through $\mathcal{S}$, then $\sum z^i\phi^i$ agrees on $\mathcal{S}$ with a polynomial over $\mathbb{L}$ of degree at most $D$. Suppose that every $\phi^i$ did so too. Extend the powers of $\mathsf{z}$ to an $F$-basis of $\mathbb{L}$, and take the coordinate at $\mathsf{z}^{\mathsf{r}}$ of each coefficient. As the points lie in $F$, this would make every $u^{i,\mathsf{r}}$ a codeword on $\mathcal{S}$. So $z$ is bad in the sense of Lemma 5.

For any other $z$, let $\mathcal{S}$ be the full agreement set of $f$. All $u^{i,\mathsf{r}}$ are codewords on $\mathcal{S}$, and since $|\mathcal{S}|>D$, the combination of their messages is $f$. Wherever all $f^{i,\mathsf{r}}$ agree, $f$ agrees, so the two sets are equal. $\square$

Last, opening one position in each stratum catches a false message at least as well as opening independent uniform positions.

**Lemma 7 (stratified queries).** If $|\mathcal{S}|\le A-1$ and each $x_o$ is uniform in stratum $o$, independently, then all $x_o$ lie in $\mathcal{S}$ with probability at most $((A-1)/n)^t$.

*Proof.* The probability is the product of the $t$ densities of $\mathcal{S}$ in the strata, whose mean is $|\mathcal{S}|/n$. Apply the inequality of arithmetic and geometric means. $\square$

**Lemma 8 (rounds).** If $\Gamma$ differs from the true sum, the new claim is true for at most 2 challenges in a plain round, and at most 3 in a cubic round. If $\Gamma$ and the message are true, the new claim is true.

*Proof.* The verifier's polynomial has $\mathsf{p}(0)+\mathsf{p}(1)=\Gamma$. So it differs from the true polynomial in the first case, and equals it in the second. $\square$

## D. Round-by-round knowledge soundness

For soundness it does not matter that there are several servers, since the verifier uses only the sum $u$ of their oracles. What needs care is that the prover chooses the accepted slots late, after seeing $r$.

**Theorem 1 (round-by-round knowledge soundness).** Choose thresholds $A_0,\ldots,A_3$ as in Section C, with certificates for $\ell=1$ at all levels and for $\ell=m+31$ at level 0. Let $L_j$, $`\mathcal{N}_j^{(1)}`$ and $`\mathcal{N}_0^{(m+31)}`$ be the resulting bounds of Lemmas 4 and 5. Put $L_4=1$, $`t'_0=16t_0`$, and $`t'_j=t_j`$ for $j\ge 1$. Then the oracle proof of Section B.4 has the errors below, and $\mathcal{E}$ runs in time quasi-linear in the total length of the oracles.

| Step | Challenge | Error |
| --- | --- | --- |
| 1 | $(\tau,\theta)$ | $`BN_{\mathrm{gl}}L_0/q`$ |
| 2, 4 | $\xi'$, and $(\xi,\nu)$ | $bL_0/q$ |
| 3 | $r$ | $`(16\mathcal{N}_0^{(m+31)}+B(2m+31)L_0)/q`$ |
| 5, 7 | each coordinate of $`\rho_{\mathrm{lo}}`$, and $(\eta,\vartheta)$ | $`(16\mathcal{N}_0^{(1)}+3L_0)/q`$ |
| 5, 6 | each coordinate of $`\rho_{\mathrm{hi}}`$ and of $\varsigma$ | $3L_0/q$ |
| 6 | $\alpha$ | $5L_0/q$ |
| 8 | $\zeta$ after $u_j$ | $`\binom{L_j}{2}(N_{j-1}-1)/q`$ |
| 8, 9 | the query round on level $j$ | $`2^{-\mathsf{g}_j}\big[((A_j-1)/n_j)^{t_j}+(t'_j+1)L_{j+1}/q\big]`$ |
| 8 | each round that folds $u_j$ | $`(\mathcal{N}_j^{(1)}+2L_j)/q`$ |
| 9 | each of the last seven rounds | $2/q$ |

*Proof.* At each stage, the committed words have a short list of messages that they might stand for, the *candidates*. A candidate is *live* if the verifier's current claims are true of it. We show that without a bad challenge every live candidate has a live parent, and that a live candidate after step 4 yields valid witnesses. An accepted proof ends with a live candidate, so the extractor can walk back from there.

Whatever is committed, the symbols of $u$ and $u'$ are bits. By Lemma 3c with one word, the members of $\Lambda(u)$ and $\Lambda(u,u')$ are therefore tuples of bit messages. We read them as tables $w_c$ and polynomials $E_c,\Xi_c$, as in Lemma 2e. Each list has at most $L_0$ members. Once a check has failed, $\mathrm{Bad}$ is empty.

*The first three challenges.* Their bad sets do not mention $S$, which is why $S$ may be chosen later.

- The challenge $(\tau,\theta)$ is bad if an invalid core survives compression. That is, for some $w\in\Lambda(u)$ and $c\ge 1$ the core of $w_c$ is not valid for $`\mathsf{x}_c`$, yet $`\Phi_{\tau}(W_c)`$ vanishes on $I$ and $`y(w_c)=\mathsf{y}(\mathsf{x}_c)`$. If gate $(p,u)$ fails in lane $l$, then $\Phi_p(W_c)(\omega_l)\ne 0$, since the gates' errors are bits. So $`\Phi_{\tau}(W_c)(\omega_l)`$ is a nonzero polynomial of degree at most 10 in $\tau$. Otherwise a glue constraint fails, and Lemma 2c gives a nonzero polynomial of degree at most $`N_{\mathrm{gl}}`$ in $\theta$.
- The challenge $\xi'$ is bad if errors in the glue cancel. For $w\in\Lambda(u)$, put $`\mathrm{er}_c=y(w_c)+\mathsf{y}(\mathsf{x}_c)`$ on $S_1$ and zero elsewhere, and let $\sigma'=\sigma+\sigma(w_0)$ be the error in $\sigma$. The total error is $`J(\xi')=\sigma'+\sum_c\gamma'_c\mathrm{er}_c=\sum_{c<B}\mathrm{eq}(\xi',c)(\mathrm{er}_c+\sigma')`$. We call $\xi'$ bad if, for some $w$, some $`\mathrm{er}_c\ne 0`$ and yet $J(\xi')=0$. Since $0\notin S_1$, the coefficients at 0 and at that $c$ are $\sigma'$ and $`\mathrm{er}_c+\sigma'`$. They differ, so $J$ is a nonzero polynomial, of degree at most $b$.
- The challenge $r$ both combines rows and tests identities. Let $u(r)$ have the rows $`\sum_{\pi}\lambda_{\pi}(r)u(\mathrm{lo},\pi)`$ and $`\sum_d\lambda'_d(r)u'(d)`$. This has the form of Lemma 6 with $\ell=m+31$. The last row uses the basis $`\lambda'_d`$. Row $\mathrm{lo}$ uses $\lambda_l$ for $`l<m`$, with the words $u(\mathrm{lo},l)$, and $\mathsf{Z}\chi_i$ for $`i<32`$, with the words $\sum_u\beta_uu(\mathrm{lo},(i,u))$ for $`i<12`$ and zero for the rest. We call $r$ bad if it is exceptional, or if for some member of $\Lambda(u,u')$ one of the $B$ polynomials $`T+T(w),\Xi_1,\ldots,\Xi_{B-1}`$ is nonzero and vanishes at $r$. Their degrees are at most $2m+31$.

*Claim.* Suppose that these three challenges are not bad, and that $S\subseteq S_1$. Let $`((f_{\mathrm{lo}}),f')\in\Lambda(u(r))`$ have agreement set $\mathcal{S}$, and satisfy $`\mathrm{df}_c=0`$ for all $c\in S$ and

```math
\mathrm{dT}:=T(r)+\sum_c\gamma'_c\ell_2(z_c)+\ell_3(z_0)=0.
```

Then some $w\in\Lambda(u)$ agrees with $u$ on $\mathcal{S}$ and is valid in every slot of $S$.

To see this, take the tuple's parent on $\mathcal{S}$ from Lemma 6. Lemma 3c, with $`v=(\beta_u)_u`$ for the masks and with one word otherwise, splits the parent into bit messages that agree with all rows of $u$ and $u'$ on $\mathcal{S}$. They form a member of $\Lambda(u,u')$ whose folds are $`f_{\mathrm{lo}}`$ and $f'$, and whose first part $w$ lies in $\Lambda(u)$. By Lemma 2e, $\Xi_c(r)=0$ on $S$ and $T(r)=T(w)(r)$. As $r$ is not bad, $\Xi_c=0$ on $S$ and $T=T(w)$. The first identity makes $`\Phi_{\tau}(W_c)`$ vanish on $I$. In the second, comparing coefficients at $`\chi_{m-1}`$ by Lemma 2b gives $J(\xi')=0$, so all $`\mathrm{er}_c`$ vanish on $S_1\supseteq S$. As $(\tau,\theta)$ is not bad, $w_c$ is valid for each $c\in S$.

*Steps 4 to 7.* Once $S$ is sent, the candidates are $\Lambda(u(r))$, and a candidate is live if it meets the hypothesis of the claim. After each later challenge we say what the candidates are and what live means. A value is *true* if it equals the one computed from the candidate. $\mathrm{Bad}$ consists of the challenges that turn a non-live candidate into a live one, and of the exceptional ones where rows are combined.

- After $(\xi,\nu)$, live means that $`\sum_c\gamma_c\mathrm{df}_c+\nu\,\mathrm{dT}=0`$. For a non-live candidate the left side is a nonzero polynomial of degree at most $b$.
- After each round of step 5, live means that $`\epsilon^{*}`$ is true and $\Gamma$ is the remaining sum. If both hold at the start, adding them gives $`\sum_c\gamma_c\mathrm{df}_c+\nu\,\mathrm{dT}=0`$. The summand has degree at most 3 in each variable. So a false $\Gamma$ turns true for at most 3 challenges (Lemma 8), and a false $`\epsilon^{*}`$ stays false. In the first $\kappa$ rounds, the rows $\mathrm{lo}$ of the word are folded in pairs (basis $1+Y,Y$) and its last row is kept (basis $1,Y$, with second word zero). The new candidates are the list of the folded word. By Lemma 6 each is the fold of its parent, with the same $f'$, and its remaining sum is the value of the parent's round polynomial. Afterward the candidates are pairs $(f,f')$, each its own parent.
- After each round of step 6, live means that $`\epsilon^{*},\ell_1^{*},\ell_2^{*},\ell_3^{*}`$ are true and $\Gamma$ is the remaining sum. If all four $`\ell_i^{*}`$ are true, the verifier's check makes the old $\Gamma$ true. So a non-live candidate starts with a false claim, and Lemma 8 applies.
- After $\alpha$, live means that $`\epsilon^{*}`$ is true and $\langle\Omega,f\rangle=\Gamma$. The error in this equation is a polynomial in $\alpha$ of degree at most 5, whose coefficients are the errors in $`a^{*},b^{*},\ell_1^{*},\ell_2^{*},\ell_3^{*}`$. If the first two vanish, the check makes the old $\Gamma$ true. So for a non-live candidate with true $`\epsilon^{*}`$, some coefficient is nonzero.
- After $(\eta,\vartheta)$, the candidates are $`\Lambda(\bar{u}_0)`$, and live means that $\langle f_1,\Omega_1\rangle=\Gamma$. If $\eta$ is not exceptional (basis $1,Y$), then $f_1=f+\eta f'$ for a parent $(f,f')$. The error in the claim combines the errors in the old $\Gamma$, $\mathsf{c}$, $\mathsf{c}'$ and $`\epsilon^{*}`$ with the coefficients $1,\eta,\vartheta,\eta\vartheta$. For a non-live parent it is a nonzero polynomial of degree at most 2.

*Steps 8 and 9.* Before $u_j$ is sent, the candidates are $`\Lambda(\bar{u}_{j-1})`$. The new oracle could encode something else altogether, and the query round is there to catch that. A tuple in $\Lambda(u_j)$, read by interleaving, is a level-$`(j-1)`$ message $\phi$, because $`N_{j-1}=16N_j`$. After $\zeta$ these are the candidates. Such a $\phi$ is live if $`\phi\in\Lambda(\bar{u}_{j-1})`$ and $\langle\phi,\Omega_j\rangle=\Gamma$, and it is then its own parent.

The answer at $\zeta$ singles out one candidate. We call $\zeta$ bad if two candidates have equal $\hat{\phi}(\zeta)$, which happens at no more than $`N_{j-1}-1`$ points per pair. Otherwise at most one candidate $`\phi^{*}`$ has $`\hat{\phi}^{*}(\zeta)=\mathsf{o}`$.

After the query round, live means that the updated claim holds. If $`\phi^{*}`$ exists and is outside $`\Lambda(\bar{u}_{j-1})`$, its encoding agrees with $`\bar{u}_{j-1}`$ on at most $`A_{j-1}-1`$ symbols. Call a vector of positions *blind* if it lies inside that set, an event whose probability Lemma 7 bounds. If the vector is not blind, a non-live $\phi$ violates the old claim, or the $\zeta$ equation, or, being $`\phi^{*}`$, the equation of an opened position. (At level 0, a symbol differs exactly when one of its 16 equations fails.) The coefficients are distinct powers of $\delta$, so the error is a nonzero polynomial in $\delta$ of degree at most $`t'_{j-1}+1`$. $\mathrm{Bad}$ is the set of challenges that have zero check bits and either a blind vector or a root of such a polynomial.

The rounds that fold $u_j$ go as in step 5, where live now means that the inner product with the folded weight vector equals $\Gamma$. In step 9 the single candidate is $`\phi^{*}=f_4`$. The same argument applies to its query round, and Lemma 8 covers the last rounds.

*Extraction.* Acceptance says that $f_4$ is live at the end, so the chain of parents reaches the hypothesis of the claim. $\mathcal{E}$ follows this chain, and needs no list decoder to do so. For $j=3,\ldots,0$ it encodes $`f_{j+1}\in\Lambda(\bar{u}_j)`$ and finds its agreement set $\mathcal{S}$ with $`\bar{u}_j`$. On $D_j+1$ points of $\mathcal{S}$, it interpolates every row of $u_j$, or at level 0 every row of $u$ over $K$. By Lemma 6 all parents on one level have the same set $\mathcal{S}$, so this yields $f_j$, and finally the $w$ of the claim. Fast evaluation, interpolation and the change to the basis $\chi_p$ take quasi-linear time per row. $\square$

The set $S$ may come late, but it must come before the weights $\gamma$. The field has dimension 192 over $`\mathbb{F}_2`$, so among more than 192 false slots some nonempty subset of the weighted errors adds up to zero. A prover who knew the weights could name that subset. And since $S$ is a message, the lead may prove any subset of the good slots, so whoever relies on a proof must read $S$ from it.

## E. Knowledge soundness with a random oracle

Theorem 1 concerns a prover that sends whole oracles and waits for each challenge. The real prover sends only roots, and computes the challenges itself. But to compute a challenge it must query $\mathcal{G}$, and by following digests back through its earlier queries we can recover the oracles behind the roots. So each query is one try at a bad challenge. The only other way in which it can help the prover is by hitting a digest that is already in use.

**Databases.** We bundle a fixed number of squeeze blocks into one output, so that $`\mathcal{G}(\mathsf{I})=(h_{\mathsf{t},0},h_{\mathsf{t},1},\ldots)`$ on the input $\mathsf{I}=(\mathsf{t},\mathrm{key},\mathrm{msg})$. Calls outside the transcript use only block 0, the *digest*. A query to one block costs one query to $\mathcal{G}$. (For a quantum query, put the other output registers in uniform superposition.) A *database* $\mathsf{D}$ is a finite partial function from inputs to outputs. Let $\mathrm{Col}$ be the set of databases that have two entries with equal tweak and equal digest.

**Pointers.** In Section B.5, a cell that holds a digest takes it from a call with one particular tweak. This is the cell's *child tweak*, and the tweak of the cell's own call determines it. Salts and data have none. Different cells of a call have different child tweaks. The child relation has no cycles, so it orders the tweaks, with children below their parents.

For $\mathsf{D}\notin\mathrm{Col}$, a cell with content $c$ and child tweak $\mathsf{t}'$ is a *pointer* to the entry with tweak $\mathsf{t}'$ and digest $c$, if there is one. The *reading* $`\mathrm{read}_{\mathsf{D}}(\mathsf{I})`$ is $\mathsf{I}$ together with all the entries that its pointers reach, recursively.

Assign to each reading any set $\mathrm{Bad}(\mathrm{read})$ of outputs, of density at most $\varepsilon$. An entry is *bad* if $`\mathsf{D}(\mathsf{I})\in\mathrm{Bad}(\mathrm{read}_{\mathsf{D}}(\mathsf{I}))`$. Let $\mathsf{P}$ be the set of databases that are in $\mathrm{Col}$ or have a bad entry. A new entry rarely moves a database into $\mathsf{P}$. For quantum queries we also need that it rarely moves one out.

**Lemma 9 (instability).** Let $`\mathsf{I}\notin\mathrm{dom}\,\mathsf{D}`$, let $O$ be a uniform output, and put $\mathsf{D}'=\mathsf{D}[\mathsf{I}\mapsto O]$. If $\mathsf{D}\notin\mathsf{P}$, then $\Pr[\mathsf{D}'\in\mathsf{P}]\le\varepsilon+|\mathsf{D}|/2^{256}$. If $\mathsf{D}\in\mathsf{P}$, then $\Pr[\mathsf{D}'\notin\mathsf{P}]\le|\mathsf{D}|/2^{256}$.

*Proof.* A collision never goes away, so let $\mathsf{D}\notin\mathrm{Col}$. Let $\mathsf{t}$ be the tweak of $\mathsf{I}$. Collect in $\mathcal{Z}$ the digests of the entries with tweak $\mathsf{t}$, and the contents of the cells in $\mathsf{D}$ with child tweak $\mathsf{t}$. An entry has at most one such cell, and if it has one, its own tweak lies above $\mathsf{t}$. So each entry contributes at most one element, and $|\mathcal{Z}|\le|\mathsf{D}|$.

If the digest of $O$ is outside $\mathcal{Z}$, then $\mathsf{D}'\notin\mathrm{Col}$ and no old reading changes. An old entry is then bad in $\mathsf{D}'$ exactly when it was bad in $\mathsf{D}$. The reading of $\mathsf{I}$ reaches only lower tweaks, so it does not depend on $O$, and the new entry is bad with probability at most $\varepsilon$. $\square$

**Lemma 10 (database bound).** After $Q$ classical queries, $\Pr[\mathsf{D}\in\mathsf{P}]\le Q\varepsilon+Q^2/2^{257}$. After $Q$ quantum queries to the compressed oracle, the measured database is in $\mathsf{P}$ with probability at most $10Q^2(\varepsilon+Q/2^{256})$.

*Proof.* For classical queries, sample the oracle lazily and sum Lemma 9 over $|\mathsf{D}|=0,\ldots,Q-1$.

For quantum queries we use results of [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270). Their equations (3) and (4) bound the square root of the probability by a sum of $Q$ *transition capacities*. The $i$-th measures how much amplitude one query can carry into $\mathsf{P}$ from databases outside it of size below $i$. Their Theorem 2.4 bounds each capacity by the maximum of $\sqrt{10\Pr[O\in\mathcal{O}]}$ over $\mathsf{D}$ and $\mathsf{I}$. Here every value in $\mathcal{O}$ moves $\mathsf{D}$ out of $\mathsf{P}$ if $\mathsf{D}\in\mathsf{P}$, and into $\mathsf{P}$ otherwise. Lemma 9 covers both cases. $\square$

**Theorem 2 (knowledge soundness).** Let $\varepsilon$ be the largest round error of Theorem 1 over the listed classes. Let the attacker make $q_A$ queries, and let $\mathsf{V}$ make $k_V$ queries on all the triples that the attacker outputs. A classical attacker wins the knowledge-soundness game of Section A.4 with probability at most

```math
Q\varepsilon+Q^2/2^{257},\qquad\text{where }Q=q_A+k_V,
```

and a quantum attacker with probability at most

```math
10Q^2(\varepsilon+Q/2^{256})+2k_V/2^{256},\qquad\text{where }Q=q_A+2k_V.
```

*Proof.* If $\mathsf{I}$ is the last call of round $i$, parse $`\mathrm{read}_{\mathsf{D}}(\mathsf{I})`$ as a prefix of the oracle proof. The tweak gives the class, the transcript chain gives the statements, messages and earlier challenges, and the trees give the oracles. A leaf whose path or chain is incomplete counts as the zero symbol. The first keys of leaves, padding and cells without a child are ignored. Let $\mathrm{Bad}$ be the outputs whose challenge lies in the set $`\mathrm{Bad}_i`$ of that prefix. It is empty if the transcript chain is incomplete, or if $\mathsf{I}$ is any other call. A uniform output gives a uniform challenge, so the density is at most $\varepsilon$, which already accounts for grinding.

Run the attacker and then $\mathsf{V}$. Suppose that the final database is outside $\mathsf{P}$ and contains all of $\mathsf{V}$'s calls with their answers, and take an accepted proof. As there is no collision, each pointer along $\mathsf{V}$'s chains and paths leads to $\mathsf{V}$'s own call. So the prefixes extend one another to a single transcript with $\mathsf{V}$'s messages and challenges, and each opened symbol is the one that was read at its position. The verifier of the oracle proof accepts this transcript, no challenge is bad, and $\mathcal{E}$ returns the witnesses.

Lemma 10 bounds the probability of $\mathsf{P}$. Classically the database is the log of queries, so it contains $\mathsf{V}$'s calls. In the quantum case, repeat those calls once. By Lemma 2.6 of the same paper, the measured database then contains them except with probability $2k_V/2^{256}$. $\square$

With $\varepsilon=2^{-128}$, the classical bound reaches 1 at $Q=2^{127.5}$ and the quantum bound at $Q=2^{62.3}$.

The extractor reads the queries of every server, so the theorem does not give extraction while an honest server is being simulated. Section F.5 shows why that matters. Nor does it cover a verifier that runs inside a circuit, as it would in a wrap.

## F. Zero knowledge

The honest server's answers are linear in its share, and the attacker may know all the other shares. So we may as well suppose that the attacker sees the answers for whole tables: the compressed quotients, the glue polynomial, the folds and some columns. We show that these are uniformly random, apart from a few equations that hold for every valid witness. For our single AND gate, the equation was $a(r)b(r)+c(r)=\mathsf{Z}(r)\mathsf{Q}(r)$. The simulator samples a random solution of such equations, and needs no witness to do so.

### F.1 What masks, pads and tails hide

Fix $r\in F^{\circ}$. A wire's polynomial has coefficients in $K$, so its value at $r$ gives away its values at all 12 conjugates of $r$, and the simulator must be consistent with every one. For $`t<12`$, write $z^{[t]}=z^{2^{16t}}$, entry by entry on vectors, and put $r_t=r^{[t]}$. Then $W(r_t)=W(r)^{[t]}$ for $W\in K[Y]$. The $r_t$ are the 12 distinct roots of the minimal polynomial $\mu\in K[Y]$ of $r$. None of them lies in $K$, so $\mathsf{Z}(r_t)\ne 0$.

The masks make the fold uniform. The pads then hide all of $E$ and $T$ except their values at these 12 points, that is, their remainders modulo $\mu$.

**Lemma 11 (masks and pads).** Let a table have any fixed core and a uniform free part.

- (a) The fold $\hat{w}$ is uniform in $F^{13312}$ and independent of all lane bits.
- (b) Given $\hat{w}$, each $W_v$ with $v$ real is fixed, and $`P(W)+\chi_{16}P'(W)`$ is uniform on a coset of $`\mu F[Y]_{<m+16}`$. Likewise $P(W)+\mathsf{Z}P'(W)$ is uniform on a coset of $`\mu F[Y]_{<2m}`$.
- (c) The additive map $`z\mapsto(P(z^{[t]}))_{t<12}`$, from the 192 entries that $P$ reads, is onto $F^{12}$.

*Proof.* (a) The $\chi_i(r)$ with $`i<12`$ are a $K$-basis of $F=K(r)$. So the 192 values $\mathsf{Z}(r)\chi_i(r)\beta_u$ are an $`\mathbb{F}_2`$-basis of $F$. For fixed lane bits of wire $v$, its mask bits therefore correspond bijectively to $\hat{w}[v]$.

(b) By this bijection, the lane bits and $\hat{w}[v]$ fix $W_v$. Let $W_v^0$ be the polynomial with zero lane bits and fold $\hat{w}[v]$. Let $\varkappa_l$ be the one whose only nonzero lane bit is at $l$ and whose fold is zero. Then

```math
W_v=W_v^0+\sum_lw[l,v]\varkappa_l.
```

Each $`\varkappa_l\in K[Y]_{<m+12}`$ vanishes at $r$, so it lies in $`\mu F[Y]_{<m}`$. Their values on $I$ are the unit vectors, so these $m$ polynomials are a basis of that space. Now $P(W)=P(W^0)+\sum_lP(w[l,\cdot])\varkappa_l$, and likewise for $P'$. The $2m$ coefficients are independent and uniform in $F$, and by (a) they remain so given $\hat{w}$. By division with remainder, and since $m\ge 16$, the maps $`(\phi,\phi')\mapsto\phi+\chi_{16}\phi'`$ and $(\phi,\phi')\mapsto\phi+\mathsf{Z}\phi'$ take pairs from $`F[Y]_{<m}`$ onto $`F[Y]_{<m+16}`$ and $`F[Y]_{<2m}`$. A linear map sends a uniform input to a uniform point of its image.

(c) Take zero lane bits and use only the masks $(i,0)$. Then $P(W)$ ranges over $`\mathsf{Z}F[Y]_{<12}`$, so its values $P(W)(r_t)=P(\hat{w}^{[t]})$ range over $F^{12}$. $\square$

The tails do the same for the opened columns, which show only that they combine to the encodings of the row folds. Write $`\mathrm{col}[x](\mathrm{lo},\pi)_u`$ for bit $u$ of row $(\mathrm{lo},\pi)$ in the column at position $x$.

**Lemma 12 (tails).** Fix all tables of a session and a set $X$ of 256 positions, and let the tails be uniform. Then the tail folds are uniform. Given them, the columns at $x\in X$ are uniform subject to

```math
\sum_{\pi}\lambda_{\pi}(r)\,\mathrm{col}[x](\mathrm{lo},\pi)_u=\mathrm{C}(f_{\mathrm{lo}})[x]_u\quad\text{for all }x,\mathrm{lo},u.\qquad(\mathrm{R}3)
```

*Proof.* A polynomial over $K$ of degree below 256 can take any values on $X$, and is determined by them. So the map $\mathrm{Ev}$ from a tail to its encoding on $X$ is an invertible matrix over $`\mathbb{F}_2`$, hence over $F$, and the columns on $X$ are uniform. Equation (R3) holds by linearity. Its right side is $\mathrm{Ev}$ of the tail fold plus a function of the folds $`\hat{w}_c`$, so the tail folds correspond bijectively to the left sides. Each left side is an additive map of its own bits onto $F$, as in Lemma 11a. So the left sides are uniform, and given them the bits are uniform among the solutions. $\square$

### F.2 Simulating one session

The attacker chooses each challenge after seeing the earlier answers. When a simulation is exact, this freedom gains it nothing, and we may fix the challenges in advance.

**Lemma 13 (adaptivity).** Let two responders each compute message $i$ from their randomness and challenges $1,\ldots,i$. Suppose that their messages have the same distribution for every fixed sequence of challenges. Then their transcripts have the same distribution against every adaptive challenger whose randomness is independent of theirs.

*Proof.* Fix the challenger's randomness and the number of moves. For a vector $\mathbf{m}$ of messages, let $\mathbf{c}(\mathbf{m})$ be the challenges that it makes on the prefixes of $\mathbf{m}$. By induction on $i$, the run yields $\mathbf{m}$ exactly when the responder's answers to the fixed sequence $\mathbf{c}(\mathbf{m})$ are $\mathbf{m}$. That probability is the same for both responders. $\square$

**The ideal session** is our first responder. It is the honest server together with the wallets that deal to it, with true randomness in place of $\mathsf{X}$, and without ciphertexts or trees. It has a class, a uniform table $w_0$ and uniform tails, and it answers two kinds of challenge.

- A *deal* $j$ gives a valid pair $`(\mathsf{x}_j,w_j)`$ and a share $O_j$, which stands for the sum of the other servers' expanded shares. The session draws its own uniform share $R_j$. It completes $w_j$ to $`\mathsf{s}_j`$ with the free part of $R_j+O_j$ and the true helper, and answers $`\Delta_j=\mathsf{s}_j+R_j+O_j`$.
- The messages H1 to H5 are those of Section B.3, except in how H1 describes a slot $c$. Either it gives a share $`O'_c`$, which is then the slot's share, or it gives $`O'_c`$ and *names* an earlier deal $j(c)$. The slot's share is then $`R_{j(c)}+O'_c`$. Several slots may name one deal.

When a slot names a deal, its share equals $`\mathsf{s}_{j(c)}+O''_c`$ with $`O''_c=\Delta_{j(c)}+O_{j(c)}+O'_c`$. So it is the secret plus an offset that a simulator knows.

**The message simulator** is our second responder, and reads no witness. It refuses the same messages as the session, since those tests are public. It computes directly the answers for slots that name no deal, and draws the rest as follows.

- For a deal, it draws $\Delta_j$ uniformly on the core and the helper.
- At H1, it draws $\sigma$ uniformly.
- At H2, it draws $E_j$ uniformly in $`F[Y]_{<m+28}`$ for each named deal. For slot $c$ it answers $`E_{j(c)}+E(O''_c)`$ and $`y_c=\mathsf{y}(\mathsf{x}_{j(c)})+y(O''_c)`$.
- At H3, it draws $`T\in F[Y]_{<2m+12}`$ uniformly subject to $`T[m-1]=\sigma+\sum_{c\ge 1}\gamma'_cy_c`$.
- At H4, it draws a fold $z_j$ for each named deal, uniformly subject to (R1), and lets $`\hat{w}_c`$ be $`z_{j(c)}`$ plus the fold of $`O''_c`$. It draws $`\hat{w}_0`$ uniformly subject to (R2), and the tail folds uniformly.
- At H5, it draws the columns uniformly subject to (R3).

Equations (R1) and (R2) say that the folds agree with the polynomials already sent. For all $`t<12`$,

```math
E_j(r_t)=\Phi_{\tau}(z_j^{[t]})/\mathsf{Z}(r_t)+P(z_j^{[t]})+\chi_{16}(r_t)P'(z_j^{[t]}),\qquad(\mathrm{R}1)
```

```math
T(r_t)=\sum_{\iota}\Theta_{\iota}(r_t)\sum_{c\ge 1}\gamma'_cU_{\iota}(\hat{w}_c^{[t]})+P(\hat{w}_0^{[t]})+\mathsf{Z}(r_t)P'(\hat{w}_0^{[t]}).\qquad(\mathrm{R}2)
```

These are easy to solve, because gates and ports read no pad wire. The simulator draws freely all the entries that $P$ does not read, and solves for the rest. By Lemma 11c, this is a linear system over $`\mathbb{F}_2`$ with the same number of solutions for every right side.

**Lemma 14 (exact simulation).** For every fixed sequence of challenges, the messages of the ideal session and of the message simulator have the same distribution.

*Proof.* Drop the refused messages. Both responders answer from the challenges so far, so we may extend the sequence through H5. We may also enlarge the set of positions to 256, since the simulator's columns are independent given the folds.

*Corrections.* The map from $R_j$ to the pair (free part of $`\mathsf{s}_j`$, $\Delta_j$) is a bijection. So the $\Delta_j$ and the free parts are uniform and independent. Condition on all $\Delta_j$, which makes the $`O''_c`$ constants. By additivity, the answers for slot $c$ are those of $`\mathsf{s}_{j(c)}`$ plus those of $`O''_c`$. The witness is valid, so $`y(w_j)=\mathsf{y}(\mathsf{x}_j)`$ by Lemma 2c, and all $y_c$ are constants too.

*Quotients and folds.* Let $`E_j=E(\mathsf{s}_j)`$ and $`z_j=\hat{w}_j`$. By Lemma 2d they satisfy (R1). By Lemma 11, $z_j$ is uniform, and given $z_j$ the polynomial $E_j$ is uniform on a coset of $`\mu F[Y]_{<m+16}`$ in $`F[Y]_{<m+28}`$. That coset is the solution set of (R1), so the pair $(E_j,z_j)$ is uniform among the solutions. Every $E_j$ has equally many $z_j$, so this is the simulator's distribution. Different deals are independent.

*Glue.* Condition on all $R_j$ and on the core of $w_0$. In the same way, $`(T,\hat{w}_0)`$ is uniform among the solutions of (R2), which depend on the other slots only through their folds. Also $`\sigma=T[m-1]+\sum_c\gamma'_cy_c`$ by Lemma 2b. So $T$ is uniform and independent of all $(E_j,z_j)$, and $\sigma$ is uniform. The simulator draws the same triple in another order.

*Columns.* Finally, condition on all tables. By Lemma 12, the distribution of the tail folds and columns depends only on the folds. $\square$

### F.3 The whole protocol

It remains to turn the real sessions into ideal ones, by removing the signatures, the ciphertexts and the trees one at a time.

**Theorem 3 (zero knowledge).** Let the classical attacker $\mathcal{A}$ of Section A.4 make $q_A$ queries to $\mathcal{G}$, open at most $N_s$ sessions and request at most $N_d$ deals. Take the largest value of $`n_0L_{\mathrm{lf}}`$ over the classes. If the honest server $\mathsf{H}$ follows the one-answer rule, then in either mode the advantage of $\mathcal{A}$ in the zero-knowledge game is at most

```math
\varepsilon_{\mathrm{sig}}+2\varepsilon_{\mathrm{prf}}+2\varepsilon_{\mathrm{kem}}+2\delta_{\mathrm{kem}}+(N_d^2+q_AN_s+n_0L_{\mathrm{lf}}N_s^2)/2^{256}.
```

*Proof.* We take zero-trip mode first. Game 0 is the real world.

*Game 1* stops if an honest wallet accepts a signature of $\mathsf{H}$ on a triple (key, class, index) that no session signed. Deals precede *Expose*, so this is a forgery, and the step costs $`\varepsilon_{\mathrm{sig}}`$. Now each deal that names $\mathsf{H}$ has exactly one entry of its key list signed by $\mathsf{H}$, and that entry belongs to a session of the same class and index. If another server signed a copy of the key at another index, the copy counts as that server's entry.

*Game 2* replaces $\mathsf{X}$ under the wallets' keys and the sessions' keys $\mathrm{hk}$ by random functions, at a cost of $`\varepsilon_{\mathrm{prf}}`$. The requests of one wallet differ in $(\mathrm{sid},\mathsf{x},w)$. So the randomness of all encapsulations, the tables $w_0$, the tails and the salts are independent and uniform. From now on the challenger computes the deals that do not name $\mathsf{H}$.

*Game 3* assigns each deal to the first session that signed its triple. That session looks up the shared key of an honest ciphertext in a list, taking the earliest match, and decapsulates the rest. This costs $`\delta_{\mathrm{kem}}`$. Other sessions decapsulate that ciphertext like any string, which the KEM's game allows.

*Game 4* stops if two honest deals to one session have the same ciphertext. Their real shared keys are then equal, unless a decapsulation fails. Testing for equal keys is an attack on the KEM, and uniform keys collide with probability below $N_d^2/2^{256}$. So the step costs $`\varepsilon_{\mathrm{kem}}+\delta_{\mathrm{kem}}+N_d^2/2^{256}`$.

*Game 5* makes these shared keys uniform. Secret KEM keys are erased before *Expose*, so this costs $`\varepsilon_{\mathrm{kem}}`$. *Game 6* replaces $\mathsf{X}$ under the shared keys by random functions, which costs $`\varepsilon_{\mathrm{prf}}`$.

*Game 7* builds the trees without knowing the columns. For every session and position, it draws the salt and all $`L_{\mathrm{lf}}`$ digests of the leaf's chain in advance, and builds the tree from the last digest. It writes the chain's entries into $\mathcal{G}$ only when the leaf is opened.

Games 6 and 7 agree unless one of two things happens. Either $\mathcal{A}$ queries a leaf's tweak with the key that some session, started or not, holds for that tweak in a leaf not yet opened, or two sessions hold the same key for one tweak. Otherwise every input of a chain is new when Game 6 evaluates it, so its digest is uniform, and nobody reads it before the opening. In Game 7 the keys of an unopened leaf are independent of the attacker's view, and a query has one tweak and so at most $N_s$ targets. The step therefore costs $`(q_AN_s+n_0L_{\mathrm{lf}}N_s^2)/2^{256}`$.

In Game 7, each session with its deals is an ideal session. For deal $j$, the share $R_j$ is the random function at the wallet's label, and $O_j$ is the sum of the shares expanded for the other indices. A slot that has the ciphertext of deal $j$ and the same label names $j$, and its $`O'_c`$ is the received $\Delta_c$ or zero. Any other slot has a share that is computed from a decapsulated key, or from a random function at another label. Everything outside the ideal session, including $\mathcal{A}$, $\mathcal{G}$, the keys, the chains' digests and the other sessions, is a challenger with independent randomness. So Lemmas 13 and 14 replace the sessions by message simulators, one at a time. The last game reads no witness of a deal that names $\mathsf{H}$, and is the ideal world.

*One-trip mode.* The ideal session now also holds independent uniform values $`\mathsf{r}_j(\tau')`$ for all $\tau'$. The challenge *Answer* gives $\tau'$ and the sum $`\mathsf{o}_j(\tau')`$ of the other servers' terms, and H2 at $\tau$ gives $`\mathsf{o}_j(\tau)`$ as well. Only sequences with one value $`\mathsf{o}_j(\tau')`$ for each $\tau'$ occur, and Lemma 13 needs no others. Change variables from $`\mathsf{r}_j(\tau')`$ to the wallet's answer $`\mathsf{m}_j(\tau')=E(\mathsf{s}_j)+\mathsf{r}_j(\tau')+\mathsf{o}_j(\tau')`$, with $E$ taken at $\tau'$. These answers are uniform and independent of everything else. The only other use of $`\mathsf{r}_j`$ is at H2, where the server sends $`\mathsf{r}_j(\tau)=E_j+\mathsf{m}_j(\tau)+\mathsf{o}_j(\tau)`$. The simulator draws $`\mathsf{m}_j`$ lazily and sends this sum, and the proof of Lemma 14 is otherwise unchanged. $\square$

**Several honest servers.** The game protects only the deals that name its one honest server. The proof extends to $h$ honest servers that follow the rule, and to all deals that name at least one of them. *Expose* then waits for all their sessions to close. Assign each deal to the first honest server in its key list. Its ciphertexts to other honest servers are not challenges: their sessions treat them like any string, and the shares expanded from them count in $O_j$. Game 1 guesses the server whose signature is forged, and the other games run over all sessions at once. So $`\varepsilon_{\mathrm{sig}}`$ becomes $`h\,\varepsilon_{\mathrm{sig}}`$, and $N_s$ counts the sessions of all $h$.

A familiar attack on shared computation injects an error that is fatal for some secrets and harmless for others, and watches whether the run fails. The theorem rules out such *selective failure*.

**Corollary 1 (no selective failure, stateless wallet).** In the setting of Theorem 3, the sets $S_1$ and $S$, all aborts of the servers and the lead, and the proof are functions of $\mathcal{A}$'s view. So they are simulated from the statements and the pattern of repeats, whatever offsets, replays or false answers $\mathcal{A}$ injects. The wallet need keep no state. Fault-free copies of it give equal bytes for a request that repeats a deal in the sense of Section A.4, and in one-trip mode such a request is an *Answer* on that deal. Any other request made before *Expose* is a new *Deal* query.

### F.4 What the hypotheses exclude

The attacks below show what can go wrong outside the hypotheses of Theorem 3. [The prototype's tests](../../code/short-proofs/deal-leave-batching/tests/misuse.rs) run the first three attacks below, the leak of all shared keys and that of an invalid witness.

**A second answer.** A snapshot, a replica or a repeated key generation can make the honest server answer a step twice, and the other servers can then attack our protocol by linear algebra. Suppose that they obtain a deal's folds at two points $r$ and $r'$. In the notation of the proof of Lemma 11, the first fold fixes $W_v^0$, so the second reveals $\sum_lw[l,v]\varkappa_l(r')$. This element of $F$ amounts to 192 linear equations in the $m$ lane bits of wire $v$.

For $m\le 128$ and a random $r'$, the equations determine the bits except with probability below $2^{-56}$, because each of the $2^m-1$ nonempty sums of the $\varkappa_l$ has at most $m+11$ roots. More lanes take a few more points. In the test, two folds recover every witness bit of a batch with 32 slots and 128 lanes.

Two answers to H2 leak as well. Let $\tau$ be the binary digits of a number $p$. If $p\ge 768$, then $E$ consists of the pads alone. Subtracting this from the answer for some $`p<768`$ leaves the quotient $\Phi_p(W)/\mathsf{Z}$.

**Replayed session keys.** The signature on a session key carries no expiry, and the wallet keeps no state. So the lead, or the network, can hand one signed key of $\mathsf{H}$ to every wallet forever. A snapshot taken before H1 then opens every deal ever made to that key, later ones included. The other servers need not even read the snapshot, if they can have it restored again and again. A copy of that one secret key does the same. The one-answer rule excludes both.

We could sign a recent block hash with the key, put it in $\mathrm{sid}$, and let wallets and servers drop keys older than a fixed window. That should limit the loss to the deals of one window, though Theorem 3 does not cover this variant.

**A repeated deal with a different helper.** If a wallet deals the same $(\mathrm{sid},\mathsf{x},w)$ twice, the expanded shares cancel in the sum of the two corrections. So the helper must come out the same both times. Suppose that two implementations share a wallet key, and that one writes $\mathsf{Q}[d]$ where the other writes $\mathsf{Z}(d)\mathsf{Q}[d]$. Their corrections together show the quotients, without pads, wherever $\mathsf{Z}(d)\ne 1$. This is why the description of a class names the convention.

A fault while our wallet recomputes a helper likewise shows the difference between the true and the faulty one. [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355) use such faults against deterministic lattice signatures. In zero-trip mode, we expect that a fresh nonce in the label for the encapsulation's randomness would stop this leak.

**No honest server.** Together the servers read every witness, as a single hired prover does, so signing secrets must never be dealt. In [the registry design](../systems/registry-specification.md) they would read the nullifier key and, like any prover, could raise the fee to its signed cap (Section 9 there). The verifier cannot tell whether $k$ distinct servers took part, so privacy rests on the wallet's choice alone.

Choosing again can make matters worse, because corrupt servers can stop the batches that they cannot read. Let each server be corrupt independently with probability $f$, and let the wallet draw new servers after every stop. If every mixed set stops its batch, the wallet ends with servers that are all honest or all corrupt. So it is exposed with probability $f^k/(f^k+(1-f)^k)$. For $k=2$ and $f=1/3$ that is 20%, against 11% for a single draw.

**Leaked keys.** Suppose that all $k$ shared keys $`\mathrm{ss}_i`$ of a deal are disclosed. Then even someone who never saw $\Delta$ knows the masks and pads, and logged folds give them 192 equations per wire. The rows of $u'$ have no tails, so an unwrapped proof may itself reveal the quotients when few slots are unknown. If instead the wallet's key leaks, every shared key becomes a known function of $w$, and guesses at the witness can be tested.

**An invalid witness** reveals its error in the glue constraints through $y$.

Zero knowledge against quantum queries is open, as is corruption of a server during a session. Our game does not model timing leaks.

### F.5 Statements are malleable

A lone prover can bind a message to its proof just by hashing it into the transcript. In our protocol this fails, because the honest server never checks the transcript. The lead can show the servers the statement $\mathsf{x}$ and hash a different one, $\mathsf{x}'$. If the two differ only in a part that no glue constraint reads, the same shares prove $\mathsf{x}'$. By adding an offset to $\Delta$, the lead can also change parts that the circuit reaches only through exclusive-or.

A corrupt lead thus obtains an accepted proof for $\mathsf{x}'$, although nobody in its coalition knows a witness. [The same tests](../../code/short-proofs/deal-leave-batching/tests/misuse.rs) make both changes. This does not contradict Theorem 2, whose extractor reads the honest server's queries too.

Two repairs suggest themselves. The statement could be one digest, which the relation computes over everything that is to be bound. Or each server could check, at H2 to H4, that the challenges are the transcript's values for its own key list, statements and root. We leave open whether either gives *simulation-extractability*, that is, extraction from the attacker while the honest server is simulated.

## G. Robustness

Whatever a wallet sends, its shares add up to some table and some helper, and the lead proves only the equations that it has seen them satisfy. So among honest servers a bad deal can get itself dropped, but it cannot make the lead's equations false.

**Theorem 4 (robustness).** Let all servers be honest, with authentic and reliable links to the lead.

- (a) For any deals and any challenges, $\mathsf{V}$ accepts unless $r\notin F^{\circ}$, a plain challenge is zero, or grinding finds no nonce. A slot whose shares add up to a valid table with its true helper is in $S$.
- (b) Take zero-trip mode and the levels of Section H, and let $q_G$ count the queries to $\mathcal{G}$ that anyone makes before H1. A classical attacker wins the robustness game in one session with probability at most $`2^{-95.9}+q_G2^{-191}+\varepsilon_{\mathrm{prf}}+\delta_{\mathrm{kem}}`$.

*Proof.* (a) Let $`\mathsf{s}_c=\sum_i\mathsf{s}_{i,c}`$, which may be any share. All answers are additive. So $u$ encodes the rows of the summed tables and tails, and $\sigma,E_c,y_c,T$ and $`f_{\mathrm{lo}}`$ are the true values for these sums. On $S_1$ we have $`y_c=\mathsf{y}(\mathsf{x}_c)`$, so the verifier fills in the true $T[m-1]$ (Lemma 2b), and the equation for $T(r)$ holds (Lemma 2e). On $S$ the defects vanish by definition. So the claim of step 5 is true, and all later claims and checks hold by Lemma 8 and linearity. For a valid table with its true helper, Lemma 2c to 2e give $c\in S_1$ and $\Xi_c=0$.

(b) Replace $\mathsf{X}$ under the wallets' keys and $\mathrm{hk}$ by random functions. If decapsulation is correct, the shares of an honest deal add up to its $\mathsf{s}$. It remains to show that the attacker cannot steer the challenges into one of the three failures of (a).

After the input of H1, the run depends only on the servers' randomness and $\mathcal{G}$. Condition on the earlier queries. The value $\sigma$ is uniform, so the call that absorbs it is among them with probability at most $q_G2^{-192}$. Each later call of the transcript has its own tweak or nonce, and a key with at least 238 uniform bits, since grinding fixes at most 18. So one of these is among the earlier queries with probability at most $q_G2^{-238}$. Otherwise the challenges are uniform, and the three failures together have probability at most $(2^{96}+2^{64}+19)/q+4e^{-256}$. $\square$

Part (a) also holds in one-trip mode, for a wallet that answers its question.

The first term of (b) adds up over sessions, to at most [$2^{-65.9}$](../../code/short-proofs/deal-leave-batching/params.out) for $2^{30}$ of them. Nearly all of it is the chance that $r\notin F^{\circ}$, which a small change would remove. Cut two candidates from the challenge, and let $r$ be the first if it lies in $F^{\circ}$ and the second otherwise. Both miss $F^{\circ}$ with probability below $2^{-191.9}$, so the term falls below $2^{-187.6}$. The new $r$ lies in a given set with probability at most $1+2^{-95.9}$ times its density, so that round's error in Theorem 1 grows by only this factor.

A dishonest server can do what a wallet cannot. It can drop one slot by sending a false $E$ or $y$, or stop the batch by a false fold or by silence. The protocol has no way to assign blame in public, and with two servers, opening one's share to the other would reveal the witness. Section B.3 does not authenticate the lead either, so without authentic links anyone can use up a session.

Recovery falls to the wallet. The secret KEM keys are gone after H1. A session opens at most 256 positions and a proof uses 218, so it yields one proof, for one set $S$. A deal that was dropped, late or stopped must therefore be dealt again, with its statement already shown. The verifier reads all $B-1$ statements, so an unwrapped proof even publishes the dropped ones.

Two tasks are left to the surrounding system. A junk deal takes a slot at full cost to the servers, so they need some control over admission. And a deal that is copied into a second slot is accepted twice, so the ledger must remove duplicates.

## H. Parameters

Every class uses the same four levels. Each threshold $A$ is the largest that keeps the error of its query round at most $2^{-128}$. [A script](../../code/short-proofs/deal-leave-batching/params.py) finds the thresholds, checks the certificates of Lemma 5 in exact integers, and evaluates Theorems 1, 2 and 4.

| Level | Strata $t$ | $\mathsf{d}$ | Grinding $\mathsf{g}$ | Length $n$ | Degree $D$ | Threshold $A$ | List size $L$ | Certificate $(\mathsf{m},\mathsf{b},\mathsf{h})$ for $\ell=1$ |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 0 | 218 | 8 | 18 | 55,808 | 27,647 | 39,337 | 145 | (153, 217, 22303) |
| 1 | 222 | 8 | 13 | 56,832 | 27,647 | 39,688 | 175 | (183, 262, 31938) |
| 2 | 87 | 7 | 12 | 11,136 | 1,727 | 4,420 | 98 | (57, 145, 5780) |
| 3 | 48 | 6 | 12 | 3,072 | 107 | 576 | 469 | (130, 699, 62052) |

For $\ell=m+31$ at level 0, the certificates are $(153,217,\mathsf{h})$, where $\mathsf{h}$ is 1405144, 2118869, 3546317, 6401215, 12111009 and 23530599 for $m=32,64,\ldots,1024$. The rounds then have these errors.

| Round | $-\log_2$ of the error bound |
| --- | --- |
| Query rounds on levels 0 to 3 | 128.007, 128.004, 128.009, 128.042 |
| $r$ | from 141.7 at $m=32$ down to 137.7 at $m=1024$ |
| Rounds that fold the oracles of levels 0 to 3 | 147.7, 150.9, 157.7, 155.2 |
| $(\tau,\theta)$, for $`BN_{\mathrm{gl}}\le 2^{30}`$ | 154.8 |
| $\zeta$ on levels 1 to 3 | 159.3, 165.0, 164.5 |
| All others | at least 181 |

So $\varepsilon\le 2^{-128}$ in Theorem 2, for $B\le 1024$, $m\le 1024$ and $`N_{\mathrm{gl}}\le 2^{20}`$. The query rounds are the weakest, and grinding supplies 12 to 18 of their bits. In Theorem 3, $`n_0L_{\mathrm{lf}}`$ is below $2^{27}$ for all classes.

For $\mathsf{X}$ the prototype takes keyed BLAKE3 with extendable output. Its counters stay below $2^{60}$ and every tweak lies above, so $\mathsf{X}$ makes no call to $\mathcal{G}$. The KEM is ML-KEM-768 and the signature scheme is ML-DSA-65.

[The stronger profile P2](../../conventions.md#security-bounds), with round errors of $2^{-256}$, would need a larger field, more masks, twice as many opened positions and a wider hash. We leave its parameters open.

## I. Costs

Our servers' work grows with the circuit. A server that aggregates separate proofs has only their verifiers to prove, and these grow slowly. So deals can save the servers work only for small circuits, and this section finds how small.

The demonstration relation uses the circuit of Section A.2. It consists of chains of 32 hash calls, with copies, constants and a public digest for each chain, and has $`N_{\mathrm{gl}}=8m`$. Figures are per statement, in a full batch without junk. An empty or junk slot costs as much as a valid one.

### I.1 Sizes

[A script](../../code/short-proofs/deal-leave-batching/params.py) computes the sizes from the parameters, and checks the proof's bytes and the verifier's calls against [the prototype's output](../../code/short-proofs/deal-leave-batching/bench.out).

| Lanes $m$ | Slots $B$ | Servers $k$ | Correction, zero-trip | Correction and answer, one-trip | Proof, bytes | Verifier's hash calls |
| --- | --- | --- | --- | --- | --- | --- |
| 64 | 1,024 | 2 | 252 kB | 105 kB | 7,549 | 119 |
| 128 | 512 | 2 | 454 kB | 209 kB | 9,930 | 158 |
| 256 | 512 | 2 | 859 kB | 417 kB | 13,546 | 216 |
| 512 | 256 | 2 | 1,668 kB | 832 kB | 22,378 | 359 |
| 1,024 | 128 | 2 | 3,286 kB | 1,664 kB | 41,610 | 669 |
| 128 | 64 | 2 | 454 kB | 209 kB | 18,529 | 297 |
| 128 | 512 | 3 | 454 kB | 209 kB | 14,476 | 229 |

The proof excludes the statements, which here take $m$ bytes each. The upload adds a ciphertext of 1.1 kB for each server, and the wallet downloads $k$ signed keys of 4.5 kB.

In a large batch, the opened columns of level 0 make up about 90% of the proof. Each server adds $218(2^{\kappa+1}(m+192)+416)+32$ bytes to the batch's proof, and about $`218(L_{\mathrm{lf}}+6.5)`$ hash calls to its verifier. So the whole proof grows linearly in $k$, in $B$ and in the number of planes, $m+192$.

Each other server sends the lead 0.33 to 0.37 MB per statement, nearly all of it folds. At $m=128$ and $B=512$, a server keeps 0.27 GB of tables, and computes the opened columns from them again at H5. The lead also keeps 0.13 GB of helpers until H2, and 0.16 GB of folds from H4.

### I.2 Times

Times are in milliseconds on one core of a Xeon Platinum 8375C, in zero-trip mode, and the servers' times are added together. The first three columns of times are [measured](../../code/short-proofs/deal-leave-batching/bench.out), as medians over batches with warm buffers. The last two are [estimates](../../code/short-proofs/deal-leave-batching/costs.out).

| $m,B,k$ | Wallet | Servers in one process | Servers over TCP | Wrap | Servers in all |
| --- | --- | --- | --- | --- | --- |
| 64, 1024, 2 | 1.4 | 2.1 | 2.6 | 0.8–1.5 | 3.3–4.1 |
| 128, 512, 2 | 2.1 | 2.7 | 3.3 | 1.0–2.0 | 4.3–5.3 |
| 256, 512, 2 | 3.7 | 3.6 | 4.7 | 1.4–2.7 | 6.1–7.5 |
| 512, 256, 2 | 8.2 | 6.0 | 7.8 | 2.3–4.5 | 10.1–12.4 |
| 1024, 128, 2 | 18.1 | 11.1 | 15.0 | 4.2–8.4 | 19.3–23.5 |
| 128, 64, 2 | 2.1 | 3.9 | 4.5 | 1.9–3.7 | 6.4–8.3 |
| 128, 512, 3 | 2.7 | 3.7 | 4.7 | 1.4–2.9 | 6.1–7.6 |

The wallet's time includes computing and checking its witness, the signature checks and the KEM. The servers' times include opening the sessions, the KEM and erasure. Over TCP, the uploads and all messages between servers cross the loopback interface under AES-GCM, and both ends of each link are counted.

Part of the servers' cost is the price of privacy. At $m=128$ and $B=512$, a single server that is given the witnesses takes 1.6 ms and 5,384 bytes, against 2.7 ms and 9,930 bytes for two. Verifying a batch takes 3 to 8 ms, or 0.01 to 0.06 ms per statement.

**The wrap** is priced by the verifier's hash calls alone, and not from a circuit for $\mathsf{V}$. [Our wide aggregation prover](wide-aggregation-level.md) takes 9.55 ms on the same processor to merge a proof whose verifier makes 1,516 calls, or 6.3 µs per call, and this is the low price. Besides hashing, a wrap must compute the sums $`\bar{u}_0[x_o]`$ over the opened columns, which hold 36 million bits per batch in the second row of the table. The wide prover's circuits cannot express these sums, and Section K of [the batch prover for verifier traces](../recursion/verifier-trace-batch-prover.md) sketches a separate step for them. A wrap would also have to defer $\mathsf{V}$'s products in $F$. In [our verifier](../../code/short-proofs/deal-leave-batching/src/verify.rs), the weights of the 218 positions opened at level 0 alone take $16\cdot 218\cdot 46\approx 160{,}000$ per batch, two thirds of them by an element of a subfield. The high price doubles the low one to allow for both.

### I.3 Against separate proofs

In our baseline, each wallet makes [a hiding proof from BLAKE3](blake3-leaf-proof.md) with round errors below $2^{-128}$, and the wide aggregation prover merges these by recursion. Their recursion, like a wrap, leaves the random-oracle model. The baseline's figures exclude any final wrap. For each size we time a fast and a short parameter set, and price the merge at the same 6.3 µs per call of the verifier.

| Hash calls | Wallet | Upload | Verifier's hash calls | Aggregator |
| --- | --- | --- | --- | --- |
| 75 | 19 or 60 ms | 56 or 48 kB | 903 or 772 | 5.7 or 4.9 ms |
| 135 | 22 or 65 ms | 64 or 55 kB | 1,034 or 893 | 6.5 or 5.6 ms |
| 263 | 31 or 83 ms | 72 or 59 kB | 1,196 or 1,000 | 7.5 or 6.3 ms |
| 515 | 43 or 114 ms | 84 or 67 kB | 1,398 or 1,135 | 8.8 or 7.1 ms |
| 1,031 | 74 or 141 ms | 93 or 77 kB | 1,558 or 1,296 | 9.8 or 8.2 ms |

Checking a proof on admission adds 1.4 to 2.5 ms at the server. An aggregate of 512 proofs is one merge proof of [556 kB](../../code/short-proofs/wide-aggregation-level/bench.out), or 1.1 kB per statement. Unlike deals, these proofs are private against everyone and can be checked in a mempool.

**For the servers,** the number of lanes is a power of two, so our cost rises in steps. We set deals of 64, 128 and 256 calls against the rows for 75, 135 and 263 calls, and compare like ends of the ranges first. [Our estimates](../../code/short-proofs/deal-leave-batching/costs.out) for two servers are then below the aggregator's up to 128 calls: by 29 to 32% at 64, by 7 to 12% at 75, which needs 128 lanes, and by 19 to 24% at 128. With 256 lanes they are 8 to 15% above it at 135 calls and level with it at 256. They are above it from 257 calls on.

The two ranges have unrelated causes, the price of the wrap and the wallet's choice of parameters, so unlike ends can meet as well. Over all four pairings, the gain is 16 to 42% at 64 calls and 6 to 34% at 128, and at 75 calls it runs from a loss of 8% to a gain of 25%.

The gain needs a large batch and only two servers: at 128 calls and like ends, it is gone with 64 slots, or with a third server. Filling 512 slots takes 5 s at 100 statements per second, all of one class. The gain would also go if a separate proof's verifier made 680 to 840 calls instead of 893.

**For the wallet,** a deal takes 11 to 31 times less computation at 128 calls, and 5 to 14 times less at 512. But at 20 Mbit/s it takes 0.18 s and 0.67 s to upload, against 0.03 s or less for a separate proof. The time saved covers the extra bytes only above 51 to 158 Mbit/s in the first case, and 121 to 365 Mbit/s in the second. These thresholds fall in proportion for a slower wallet.

Other approaches also trust no server. Their relations differ from ours, so these comparisons are rougher. Without any aggregation, [the standalone proof](standalone-leaf-proof.md) of a small Keccak statement is about half as long again as our unwrapped proof's share at 128 calls. [Batching across wallets](../recursion/cross-prover-batching.md) takes one message from each wallet, as deals do. It has the shorter proof and the faster aggregator, and its bound on knowledge soundness gives about 53 to 107 bits. [Batch proofs with shared challenges](../recursion/shared-challenge-batch-proofs.md) keep the wallets online for ten round trips.

### I.4 What a payment would need

A very lean payment, with no check of balance or of the owner's approval, takes 74 hash calls (see [the proofs with one challenge](single-challenge-proofs.md)), which needs $m=128$. There deals gain 7 to 12% at like ends of the ranges, and lose 8% at the high price of the wrap against short proofs (Section I.3). A payment in [the registry design](../systems/registry-specification.md) takes 501 to 583 calls for two inputs and two outputs, once its two signature checks are removed. There separate proofs cost the servers less, and beyond 512 calls a deal needs $m=1024$.

In the demonstration, ports are whole words and the selector bits are fixed to constants. A payment would add positions that depend on an index, range checks, comparisons and field products. The theorems allow any ports, at the cost of one FFT per port and batch. New gates must fit into a lane's 544 unused gates and the 125 unused bits of two ports, or every cost per call grows. Moving a proof to a newer state of the chain, and taking a finished batch apart again, are open.

## J. Lean and the prototype

Theorems 1 to 4 are proved on paper. [Lean](../../lean/short-proofs/deal-leave-batching/) proves two generic steps and the parameters' certificates, and does not model the protocol.

- `SessionHybrids.one` is Lemma 13 for finite randomness and a deterministic challenger. `SessionHybrids.many` is the same for a challenger that interleaves many sessions with independent randomness, which is the form that the last step of Theorem 3 uses. That our two responders meet the hypothesis is Lemma 14, which is on paper.
- `VanishingCurves.vanishing_exists` is a form of the interpolation step under Lemma 5, for any degree $\ell$. That step is Lemma 2 of [the page on correlated agreement](johnson-correlated-agreement.md). `VanishingCurves.certificates` says that the ten triples of Section H are certificates.

The Lean of the page on correlated agreement has our Lemma 5 for $\ell=1$, with a slightly larger bound (`CorrAgreeCount.bad_count`). It also has the counting in our Lemmas 4 and 7 (`LeafProofGame.johnson`, `stratified_count`) and the count of roots for a plain round of our Lemma 8 (`plain_round_sound`). The certificates for $\ell=m+31$ rest on the paper proof of Lemma 5. Section I of [the BLAKE3 wallet proof](blake3-leaf-proof.md) describes Lean proofs of our Lemma 9 and the classical half of our Lemma 10 (Lemmas 7 and 8 there), for a format in which each tweak has one parent cell.

[The prototype](../../code/short-proofs/deal-leave-batching/) implements Section B in both modes, for up to 8 servers and $64\le m\le 1024$. The servers run in the lead's process, or in threads behind TCP links with AES-GCM. Its tests compare the circuit with BLAKE3 and the encodings with their definitions, and check (R1) and (R2) on a real session. They also check that bad deals are dropped while the rest of the batch verifies, that a lead cannot keep a bad deal, that altered proofs are rejected, and that a session answers each step once. It departs from Section B in three ways.

- The description of a class names the circuit and the field bases by their BLAKE3 digest.
- A session erases its buffers and keys, but not every temporary value on the heap, on the stack or in registers. Closing it on a timeout is left to the caller.
- It is not written to run in constant time.

## K. Related work

**Proofs on shares.** The shared quotient, the shares expanded from seeds and the single masked point come from Corrigan-Gibbs and Boneh's Prio (NSDI 2017) and from [Boneh et al.](https://eprint.iacr.org/2019/188), who generalize its proofs as fully linear PCPs. [Rathee, Zhang, Corrigan-Gibbs and Popa](https://eprint.iacr.org/2024/666) check a whole batch of one-message clients at once. The prover of [Yang and Wang](https://eprint.iacr.org/2022/063) sends one message to each verifier, and a majority of the verifiers must be honest. [Escudero, Polychroniadou, Song and Weng](https://eprint.iacr.org/2024/997) deal packed wires to verifiers of whom a majority may be dishonest. These proofs are made to convince the servers, whereas ours must convince everyone.

**Distributed provers.** [Ozdemir and Boneh](https://eprint.iacr.org/2021/1530) describe the commitment that we use, with one tree per share and summed openings, and point out that it multiplies the proof's size by $k$. [Dayama et al.](https://eprint.iacr.org/2021/1599) instead share the oracles under homomorphic commitments. With hashes alone, some growth may be unavoidable. [Doerner, Kondi and Rosenbloom](https://eprint.iacr.org/2023/1381) consider straight-line extractable proofs whose provers use the random oracle as a black box, and of whom all but one may be corrupt. They show that the verifier's queries must grow linearly with the number of provers. Ours grow so too (Section I.1), though we leave open whether our protocol fits their definitions. They note that proofs also grow with the number of provers in the MPC-in-multi-heads of Cui, Zhang, Chen, Liu and Yu (ESORICS 2021).

[Liu et al.](https://eprint.iacr.org/2024/940), [Fang et al.](https://eprint.iacr.org/2025/1388) and, with codes, [Pappas, Papadopoulos and Papamanthou](https://eprint.iacr.org/2026/729) divide the work of one large proof among the servers. A result that anyone can check, even if all servers are corrupt, is the aim of publicly auditable computation, which [Baum, Damgård and Orlandi](https://eprint.iacr.org/2014/075) formalize. Techniques related to ours give the auditable computation of [Baum and Zok](https://eprint.iacr.org/2026/337), the threshold signatures of [Feneuil, Rivain, Vergnaud and Warmé-Janville](https://eprint.iacr.org/2026/1125), and the confidential transfers of [Escudero et al.](https://eprint.iacr.org/2026/850)

**Delegation.** In the Trinocchio of [Schoenmakers, Veeningen and de Vreede](https://eprint.iacr.org/2015/480), a client shares its inputs among three or more workers, who compute a pairing-based proof on the shares. Given a trusted setup, the result is correct whoever is corrupt, and the inputs stay private if only a minority is corrupt, and passively. Closest to our setting is the zkSaaS of [Garg et al.](https://eprint.iacr.org/2023/905), where a client shares its extended witness and leaves, and one large server coordinates the others without learning any secret. It assumes an honest majority and passive corruption. [Yang et al.](https://eprint.iacr.org/2024/1803) allow active corruption, also with an honest majority. The [Eos](https://www.usenix.org/conference/usenixsecurity23/presentation/chiesa) of Chiesa, Lehmkuhl, Mishra and Zhang (USENIX Security 2023) allows a dishonest majority, with the client online. [Hu et al.](https://eprint.iacr.org/2025/296) design a proof system that needs only one layer of multiplications on secrets, and they find and repair a selective-failure attack on Eos. [Garg et al.](https://eprint.iacr.org/2025/1026) show how an invalid witness can leak the honest provers' inputs.

A single server can do the proving under homomorphic encryption, as in the work of [Garg, Goel and Wang](https://eprint.iacr.org/2023/1609), [Gama et al.](https://eprint.iacr.org/2024/1684) and [Huang, Guo, Qu and Zhang](https://eprint.iacr.org/2026/487). [Abbaszadeh, Hafezi, Katz and Meiklejohn](https://eprint.iacr.org/2025/2113) privately hand one server the multi-scalar multiplications of a curve-based prover.

**Components.** [Bui et al.](https://eprint.iacr.org/2023/1610) prove general circuits by packing them into parallel copies, as our lanes do. Handling all lanes at one point $r$ is the univariate skip of [Gruen](https://eprint.iacr.org/2024/108). The glue test of step 3 is a form of the univariate sumcheck of [Aurora](https://eprint.iacr.org/2018/828). The answer at $\zeta$, which singles out one candidate, is the DEEP technique of [Ben-Sasson, Goldberg, Kopparty and Saraf](https://eprint.iacr.org/2019/336). Mutual correlated agreement, and its use to follow lists through a fold, come from WHIR, by [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/1586). The level-0 code follows [Diamond and Posen](https://eprint.iacr.org/2023/1784), the later levels follow [Novakovic and Angeris](https://eprint.iacr.org/2025/1187), and the bound on correlated agreement is that of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056). The argument of Section E goes back to [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834), with the quantum bounds of [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270).
