# One key, any number of addresses: a diversified KEM from Module-LWE

A Zcash wallet can give every payer a different address. Outsiders cannot tell that two of these *diversified addresses* belong together, yet one viewing key finds the payments to all of them, with a single *trial* decryption of each ciphertext on the chain. Sapling and Orchard get this from Diffie–Hellman. Tachyon takes another route, with a KEM key for each sender, stored channel state, and tags that need no trial ([Chapter 9](../../09-delivery.md)). Can lattices give [unlimited unlinkable addresses, found in one scan](../../goals.md#z4)?

It helps to see why Diffie–Hellman can. The address with index $d$ is a base point $B_d$ together with $sB_d$, where $s$ is the wallet's secret. A sender publishes $rB_d$, and the wallet multiplies that by $s$. It reaches the shared secret without knowing which base point was used.

LWE has the same property. Let address $d$ be a fresh matrix $A_d$ together with $`\mathbf{b}_d=A_d\mathbf{s}+\mathbf{e}_d`$, with a fresh error but always the same secret $\mathbf{s}$. These are all LWE samples, so the addresses look independent. To send a random seed $\mu$, the sender picks a short $\mathbf{r}$ and publishes $\mathbf{u}\approx\mathbf{r}A_d$ and $`v\approx\mathbf{r}\cdot\mathbf{b}_d+\frac{q}{2}\mu`$. The wallet computes $v-\mathbf{u}\cdot\mathbf{s}\approx\frac{q}{2}\mu$, and the matrix never enters.

Chosen-ciphertext security seems to spoil this. The Fujisaki–Okamoto transform has the wallet encrypt the seed again and compare, and for that it does need the address. So the ciphertext also carries $d$, masked by a hash of the seed. The wallet decrypts the seed, unmasks $d$, derives that one address and re-encrypts. A single comparison checks both the ciphertext and its address.

We build this KEM on a published parameter set, and [a second page](lwe-diversified-addresses.md) has other sets. Addresses and ciphertexts take 1,584 bytes each, against 1,568 for ML-KEM-1024, and a trial takes about 0.1 ms however many addresses the wallet has. One theorem gives IND-CCA security and anonymity, and shows that addresses are unlinkable as long as no wallet reveals that it accepted a payment. It treats hashes as random oracles, fixes the corrupt wallets in advance and covers classical attackers. Theorem 6 extends it to quantum attackers, with a much weaker bound.

There are two prices. Every address shows more samples under the same secret, so we assume that Module-LWE is hard with unlimited samples. Moreover, a single secret lasts for the life of the wallet while strangers choose what it decrypts, which forces trials to run in constant time. A variant lowers the first price by giving each address the error that it would have if it were a noisy random combination of one hidden batch of samples. It needs only five samples, albeit of an easier instance, and its bound runs out much sooner.

## 1. Syntax and security game

A *viewing key* is a string $`\mathsf{dk}\in\{0,1\}^{256}`$. All the algorithms are deterministic and stateless.

- $\mathsf{Addr}(\mathsf{dk},d)$ maps any 128-bit *index* to an address.
- $\mathsf{Enc}(\mathsf{addr},\mathsf{ad};\mu)$ maps an address, a 256-bit *label* (the associated data) and a 247-bit *seed* to a ciphertext $c$.
- $\mathsf{Key}(\mathsf{addr},\mathsf{ad},\mu,w)$ gives the *shared key* $K$. The optional 256-bit *context word* $w$ ties it to something more, such as the payee's payment key. An absent $w$ is told apart by the length of the input.
- $\mathsf{Dec}(\mathsf{dk},\mathsf{ad},c,w)$ is one trial. It returns $(d,\mu,K)$ or $\bot$, and never the address that it derived. The word $w$ may depend on $d$, which we model as two calls.

We want addresses, ciphertexts and shared keys all to look like random bytes, even to an adversary who can ask for decapsulations. So we compare the real scheme with an ideal world in which they are random bytes. The adversary runs the corrupt wallets itself (*static corruption*) and makes these calls adaptively to the honest ones.

| Call | Real | Ideal |
| --- | --- | --- |
| New($W$), once, before other calls on wallet $W$ | draws $`\mathsf{dk}_W`$ | nothing |
| Issue($W,d$), for a new pair | address $`i=\mathsf{Addr}(\mathsf{dk}_W,d)`$ | $d$ and uniform bytes |
| Chal($i,\mathsf{ad},w$), the $j$-th *challenge* | $(c_j,K_j)$, from a uniform seed $\mu_j$ | uniform bytes |
| Dec($`W,\mathsf{ad}_j,c_j,w`$), on a *challenge pair* $`(\mathsf{ad}_j,c_j)`$ | $\mathsf{Dec}$, with the least such $j$ in place of the seed | if $W$ owns the challenge's address $i$, then $d_i$, $j$ and a key, which is $K_j$ at $w=w_j$ and a random function of $(j,w)$ elsewhere; otherwise $\bot$ |
| Dec($W,\mathsf{ad},c,w$), on other pairs | $\mathsf{Dec}$ | $(d_i,\mu,K)$ if $c=\mathsf{Enc}(i,\mathsf{ad};\mu)$ for some $\mu$ and some address $i$ issued by $W$; otherwise $\bot$ |

Ideal has no viewing keys, and owning an address only decides which wallet answers for it. That much cannot be hidden: whoever pays an address and sees which wallet accepts has found its owner. So for unlinkability, Dec will answer either for all wallets at once or *by address*, accepting only ciphertexts to an address that the adversary names.

The bounds use the following counts, each at most $2^{128}$, the last one included. We call a probability *tiny* if it is below $2^{-800}$.

| Count | Meaning |
| --- | --- |
| $n_W$ | wallets |
| $D$, $D_1$, $\nu$ | addresses: in all, the most for one wallet, and the most with one index |
| $n_C$, $n_1$, $m$ | challenges: in all, the most to one address, and the most with one label |
| $Q_T$ | calls to Dec |
| $Q$, $Q_1$ | oracle queries: in all, and before the last call of any kind |
| $`D^{*}`$ | $D$ if the wallet of each Issue is fixed in advance (*fixed owners*), and $n_WD_1$ otherwise (*adaptive owners*) |

## 2. The scheme

We work at rank 4 over $R=\mathbb{Z}[\zeta]/(\zeta^{256}+1)$ and $R_q=R/qR$, with $q=2^{32}$. Secrets are narrow and errors are wide. The samplers $\mathsf{Nar}$ and $\mathsf{Wide}$ approximate the discrete Gaussians $`\mathcal{D}_4`$ and $`\mathcal{D}_{\sigma}`$ on $\mathbb{Z}$, where $`\mathcal{D}_{\sigma}`$ has mass proportional to $e^{-x^2/2\sigma^2}$ and $\sigma^2=2048(1+2^8+2^{16}+2^{24})$, so that $\sigma\approx 2^{17.503}$.

**Rounding.** With errors this wide, only the top bits of a coefficient are worth sending. Before dropping the rest we add a public random offset, a *dither*. For a step $\Delta\mid q$ and a dither $t\in[0,\Delta)$, we round and lift each coefficient by

```math
\mathsf{Rd}_{\Delta}(y;t)=\lfloor((y+t)\bmod q)/\Delta\rfloor,\qquad\mathsf{Lf}_{\Delta}(b;t)=\Delta b+\Delta/2-t.
```

The dither does two jobs. It makes the rounding error independent of $y$, which lets us bound the failure rate. It also fills in the low bits of a lifted value, so that a uniform $b$ lifts to a uniform element of $`\mathbb{Z}_q`$, as the reduction for the sender needs.

The steps are $\Delta_b=2^{20}$, $\Delta_u=2^{21}$ and $\Delta_v=2^{27}$. They leave 12, 11 and 5 bits per coefficient, just as in ML-KEM-1024. Our 16 extra bytes are the index.

**The algorithms.** The seed is protected by the Reed–Muller code $[256,247,4]$, with encoder $C$. The hashes $S,F,E,X,H,G_c,M,G,T$ are random oracles, each bound to a hash of the parameters. Of these, $F$, $H$ and $G$ return 256 bits and $M$ returns 128. The ciphertext's dithers $(t_u,t_v)=T()$ are fixed.

$\mathsf{Addr}$ derives the secret $\mathbf{s}=\mathsf{Nar}(S(\mathsf{dk}))\in R^4$ and an *address word* $g=F(\mathsf{dk},d)$. The pair $(d,g)$ is the address's *name*, from which anyone can expand a matrix $A\in R_q^{4\times 4}$ and a dither. The address is $(d,g,\mathbf{b})$, where

```math
(A,t)=X(d,g),\qquad\mathbf{e}=\mathsf{Wide}(E(\mathsf{dk},d,g)),\qquad\mathbf{b}=\mathsf{Rd}_{\Delta_b}(A\mathbf{s}+\mathbf{e};t).
```

The word $g$ keeps an index unusable until the wallet issues it, since a sender would have to guess $g$.

$\mathsf{Enc}$ gathers its inputs into the *point* $P=(\mu,\mathsf{ad},d,g,H(\mathbf{b}))$. From the randomness $G_c(P)$ it draws a narrow $\mathbf{r}$ and wide $`\mathbf{e}_1,e_2`$, and computes

```math
\mathbf{u}=\mathsf{Rd}_{\Delta_u}(\mathbf{r}A+\mathbf{e}_1;t_u),\qquad v=\big(\mathsf{Rd}_{\Delta_v}(\mathbf{r}\cdot\mathsf{Lf}(\mathbf{b};t)+e_2;t_v)+16\,C(\mu)\big)\bmod 32.
```

The masked index is $x=d\oplus M(\mu,\mathsf{ad})$. The ciphertext is $c=(\mathbf{u},v,x)$, and the shared key is $K=G(P,w)$.

$\mathsf{Dec}$ computes $z=\mathsf{Lf}(v;t_v)-\mathsf{Lf}(\mathbf{u};t_u)\cdot\mathbf{s}$, with coefficients centered on zero. The sign of $q/4-|z_i|$ suggests a bit of the codeword, and its size says how reliable that bit is. The decoder of Appendix A recovers $\mu$ from these values. Then $\mathsf{Dec}$ sets $d=x\oplus M(\mu,\mathsf{ad})$, runs $\mathsf{Addr}$ and $\mathsf{Enc}$, and accepts if and only if the result equals $c$.

**Samplers.** Appendix C builds samplers that do the same work on every input and have the three properties that the proofs need.

- (S1) No value from $\mathsf{Nar}$ exceeds 72 in size, and the sizes of a vector's 1,024 values sum to at most $1024\cdot 31+16\cdot 72$. The vector $\mathbf{r}$ is drawn from its own bytes of the randomness, and takes no value with probability above $2^{-3400}$.
- (S2) Each of $\mathbf{s}$, $\mathbf{e}$ and $`(\mathbf{r},\mathbf{e}_1,e_2)`$ is within statistical distance $\epsilon=2^{-190}$ of independent exact draws.
- (S3) The joint moment generating functions of the actual outputs are at most the Gaussian ones.

## 3. The assumption

Secrecy, anonymity and unlinkability all rest on decision Module-LWE. Write $\mathsf{L}(\ell)$ for the advantage in telling $\ell$ samples $(\mathbf{a},\mathbf{a}\cdot\mathbf{s}+e)\in R_q^4\times R_q$ from uniform, with $\mathbf{s}$ drawn from $`\mathcal{D}_4`$ and $e$ from $`\mathcal{D}_{\sigma}`$.

We take the parameters from the security guidelines that [Bossuat et al.](https://eprint.iacr.org/2024/463) wrote for homomorphic encryption, where the problem is called GLWE (Definition 8). Their Table 5.3 gives the least error width for dimension 1,024, modulus $2^{32}$ and a Gaussian secret of standard deviation 4. In their highest category, 256, the error needs a standard deviation of $2^{17.4}$. We call this the *category-256 set*. Our $\sigma$ exceeds every width whose logarithm rounds to 17.4, and adding noise turns samples of any such width into ours (Appendix A). Splitting the dimension into rank 4 and degree 256, and using discrete Gaussians, are our choices. At our $\sigma$, [we compute](../../code/delivery/diversified-kem/block_size.py) a block size of 813 by the core-SVP estimate, the same with 5 samples and with 12, against [624 for ML-DSA-65 and 863 for ML-DSA-87](../../conventions.md#block-sizes).

A sender shows only five samples under its $\mathbf{r}$, four in $\mathbf{u}$ and one in $v$. A wallet shows four for every address, without limit. The table comes from the costs of primal and dual lattice attacks, and with many samples the [Arora–Ge](https://doi.org/10.1007/978-3-642-22006-7_34) and BKW algorithms also apply ([Albrecht, Player and Scott](https://eprint.iacr.org/2015/046)). [We estimate](../../code/delivery/lwe-diversified-addresses/many_samples.out) that they do worse here. The coded BKW of [Guo, Johansson and Stankovski](https://eprint.iacr.org/2016/310) takes $2^{373}$ operations, or $2^{347}$ on $2^{330}$ samples with ideal quantizers, against $2^{237}$ for block size 813. Arora–Ge takes far more. Still, hardness with unlimited samples at these parameters is our own assumption.

There are ways to assume less, and none of them needs state (Appendix B).

- **Key-shaped errors.** Give each address the error that it would have if it were a noisy random combination of one hidden batch of samples. Five samples then support any number of addresses (Theorem 7). The reduction loses a factor of about $8D$ and starts from errors of standard deviation 26, just above those of the guidelines' *category-128 set*. For that instance we compute a block size of 350, against 423 for ML-DSA-44. A trial takes about 1.6 times as long.
- **The eight-sample set.** Theorem 3 of [a companion page](lwe-diversified-addresses.md) extends this reduction to ML-DSA-87's own instance, which has eight samples, with a loss of about $30D$. Theorem B of [the page on wallets](one-key-kem-wallets.md#a-variant-on-eight-samples) sketches how our classical results carry over, for up to $2^{64}$ wallets, addresses and challenges. Section 6 gives the cost.
- **An index cap.** Allow each key only $2^k$ indices, so that it shows at most $2^{k+2}$ samples, and assume hardness at that count. This costs one block cipher call. Unless the wallet keeps a counter, its addresses begin to repeat, and so to link, after about $2^{k/2}$ draws.
- **Several secrets.** Divide the addresses among a few keys, by hash or by date. This only divides the samples, unless there is also a cap, and each ciphertext must be decoded under every key. Without a check field that selects one, our proof needs a whole trial under each.

These bound the samples under a wallet's secret. To avoid many samples altogether, the senders' term $A_S$ in Theorem 3 must also be taken as $Dn_1\mathsf{L}(5)$, since its other form uses $5D$ samples.

## 4. Results

The proofs are in Appendix A. We start with a fact that makes everything else easier. There are fewer than $2^{1152}$ points, and $\mathbf{u}$ has so much entropy that we can afford a union bound over all pairs of them.

**Lemma 1 (one point).** Except with tiny probability over $X$, under every name, fresh randomness gives any fixed $\mathbf{u}$ with probability at most $2^{-3400}$. Except with tiny probability over $X$ and $G_c$, the map $P\mapsto\mathbf{u}$ is injective on all points.

We write Inj for the event that this map is injective. It means that a ciphertext has at most one point, even if the addresses are malicious and the adversary has unlimited computation.

For an honest address, $z$ is $\frac{q}{2}C(\mu)$ plus noise. Without the code, one noise coefficient beyond $q/4$ would lose the payment. With it, four coefficients must be about that large on average.

**Theorem 2 (failure).** Call randomness *good* for an address if the sizes of the four largest noise coefficients sum to at most $q-2^{12}$, and *bad* otherwise. This condition does not involve $\mu$. With good randomness the seed decodes correctly. Over $S,E,X,T$ and the randomness, with the actual samplers, the randomness is bad with probability at most $\delta=2^{-255}$.

The proof does not assume that the noise coefficients are independent. It bounds the probability by a sum over all choices of four coefficients and their signs, which [we compute](../../code/delivery/diversified-kem/failure.sh) in floating point with a margin.

**Theorem 3 (real and ideal).** Let the hashes be random oracles, queried classically, and put $`A_S=\min\{n_C\,\mathsf{L}(5D),\ Dn_1\mathsf{L}(5)\}`$. Then $|\mathrm{Real}-\mathrm{Ideal}|\le\Lambda$, where

```math
\begin{aligned}\Lambda={}&n_W\mathsf{L}(4D_1)+A_S+(Q_1+n_C)D^{*}\delta+(Q+n_C)\,m\,2^{-247}\\&+\big((Q+n_W)n_W+Q_T+2(Q_1+D)\nu\big)2^{-256}+(n_W+D+n_C)\epsilon+\text{tiny}.\end{aligned}
```

The reductions are straight-line. Their work is that of the calls, plus one $\mathsf{Enc}$ for each query to $G_c$.

The proof answers Dec from the list of the adversary's queries to $G_c$, so that $\mathbf{s}$ is used only to make addresses. Module-LWE then makes each wallet's addresses uniform, which costs the first term. Once they are uniform they can serve as the public part of the senders' samples, and Module-LWE makes the ciphertexts uniform, which costs $A_S$. These are the two *lattice terms*. The remaining, *statistical* terms pay for decryption failures, for guessed or repeated seeds, keys and address words, and for inexact samplers.

A wallet design has some freedom here. Step 1 of the proof in Appendix A replaces $S,F,E$ under each viewing key by private random functions. From there on, it needs only that they give independent uniform values, and that $K$ is the value of an oracle of its own at an input containing $(\mu,\mathsf{ad},w)$. A further oracle of $(\mu,\mathsf{ad},d,g)$ may add a check field to $c$.

A design may also hash viewing keys and seeds, which the game takes to be uniform, from $n$ uniform secrets of $t$ bits, such as recovery seeds or senders' secrets. Let each secret appear only at a fixed place in oracle inputs, and let no two keys or seeds come from the same input. One more step like step 1 then makes the hashed values uniform. It adds $(Q+n)n2^{-t}$ to $\Lambda$, and $4\sqrt{(\mathfrak{d}+1)Qn2^{-t}}+n^22^{-t}$ to the bound of Theorem 6, where $\mathfrak{d}$ counts rounds of queries. At $t=256$ and $n=n_W$ this doubles the term for guessed viewing keys. At $t=128$ it is vacuous for $2^{64}$ secrets. For $2^{40}$ it [starts](../../code/delivery/diversified-kem/rough_model.out) at $2^{-48}$, adds $2^{-88}$ for each classical query, and reaches 1 near $2^{41}$ quantum ones made in sequence.

**Corollary 4 (the usual notions).** Let $\Lambda_0$ be $\Lambda$ at $n_C=n_1=m=0$. The following hold against an adversary who has every address and may have paid them before.

- (a) *Unlinkable addresses.* Let Dec answer by address, or merge the answers of all wallets, with $Q_T$ counting each wallet's trial. Then two assignments of addresses with distinct indices to wallets can be told apart with advantage at most $2\Lambda$, or $2\Lambda_0$ without challenges, where the counts cover both assignments. A wallet with no state draws $d$ by hashing its key with fresh bits, twice as many as $d$ has, and repeats then add $DD_12^{-128}$.
- (b) *Pseudorandom ciphertexts and keys.* The advantage in the SPR-CCA game of [Xagawa](https://eprint.iacr.org/2021/1323), with a simulator that outputs uniform bytes, is at most $\Lambda+\Lambda_0$. So a dummy ciphertext can be random bytes.
- (c) *Secrecy and anonymity.* The IND-CCA and ANO-CCA advantages are at most $2\Lambda$. Anonymity also holds between two addresses of one wallet.

In (b) and in ANO-CCA, Dec refuses the challenge pair at every $w$. In IND-CCA it refuses the pair at $w_j$, and at any other $w$ its answer omits the seed, as in Section 1. Advantages are differences of acceptance probabilities, as in Xagawa's Definition 2.9. The games there have one challenge, no label and no $w$, and their Dec returns only the key.

With one challenge, viewing keys may also be revealed at any time, as long as the wallets that the challenge names stay closed. For each choice of the named wallet, or pair of wallets, a reduction runs all the others itself. It outputs 0 if asked to reveal its choice or if the challenge names another, and otherwise what the adversary outputs. Summing over the choices, (b) and IND-CCA hold with a factor of $n_W$, and ANO-CCA with $n_W^2$. Here $\Lambda$ and $\Lambda_0$ are taken for one or two wallets, and $Q$ and $Q_1$ also count the queries of the wallets that the reduction runs.

**Theorem 5 (binding, robustness and delivery).** Let the hashes be random oracles, queried classically.

- (a) *Binding.* Except with tiny probability, for any keys and any number of queries, all encryptions and acceptances of one $\mathbf{u}$ agree on $P$. So $c$ fixes the seed, the label, the name and, for each $w$, the shared key. It fixes the address up to a collision of $H$, and $K$ fixes $(P,w)$ up to a collision of $G$.
- (b) *Robustness.* Except with tiny probability, two different viewing keys $\mathsf{dk},\mathsf{dk}'$ accept one $c$ only if $F(\mathsf{dk},d)=F(\mathsf{dk}',d)$ at its index $d$. With both acceptances counted in $Q_T$, that has probability at most $(Q+Q_T)^22^{-257}$ for keys that the adversary chooses, and $`(Q+Q_T+D)\,n_W2^{-256}`$ for honest keys that have leaked, or for one such key and one that the adversary chooses.
- (c) *Delivery.* Consider the event that the key of an honestly derived address rejects an output of $\mathsf{Enc}$ for it, or returns wrong values. Against malicious senders, its probability is at most $\Lambda$ less the lattice terms. If they also hold the viewing keys and pick the indices, it is at most $n_W(Q^2\delta/2+Q2^{-255})$. If they pick the keys, it is at most $(Q+1)^3\delta/6+Q^22^{-255}$. All three bounds count the queries of a final $\mathsf{Addr}$ and $\mathsf{Enc}$ in $Q$ and $Q_1$, and the last two also count those of Issue and Chal. An adversary with the keys runs $\mathsf{Dec}$ itself.

**How large are the bounds?** Take $n_W=D=D_1=n_C=2^{64}$, with one challenge per label, at most eight addresses per index, and every wallet trying every challenge. Before any oracle query, the statistical terms of $2\Lambda$ come to about $2^{-123}$ with fixed owners and $2^{-62}$ with adaptive ones. Each query adds about $2^{-189}$ or $2^{-126}$, respectively. Drawn indices begin to repeat when a wallet has $2^{64}$ addresses, which makes the bound of Corollary 4(a) vacuous there. With $2^{40}$ addresses in all, repeats add at most $2^{-48}$, and a 32-byte index would cure them. Appendix D [evaluates](../../code/delivery/diversified-kem/bounds.py) each term.

The lattice terms are harder to size. The guidelines estimate the classical cost of an attack, whereas a factor such as $n_W$ multiplies an advantage, so we do not derive a level in bits for the whole scheme. As a guide, a *rough model* takes $\mathsf{L}$ to be running time divided by the core-SVP cost, here $2^{237}$. The lattice terms of $\Lambda$ then [come to](../../code/delivery/diversified-kem/rough_model.out) about $2^{-172}$ for each step of a reduction. A reduction runs the whole game, which has $2^{128}$ calls at these counts. So they start near $2^{-44}$, higher than the statistical terms start with either kind of owner.

**Quantum attackers.** Lemma 1 and Theorem 2 involve no adversary, and hold as stated. Theorem 6, in Appendix A, is the counterpart of Theorem 3 for quantum oracle queries. There the senders' term also appears under a square root, and the reductions take quadratic time. On the rough model, the term under the root is the first to give out (Appendix D).

## 5. Constant time, and the price of one key

**Every trial must run whole, in constant time.** A leak of one bit from the re-encryption, repeated over chosen ciphertexts, can reveal a lattice KEM's secret. [Guo, Johansson and Nilsson](https://eprint.iacr.org/2020/743) show this for timing, and [Ueno et al.](https://eprint.iacr.org/2021/849) for power. Our key never rotates and anyone can post a ciphertext. So every step of $\mathsf{Dec}$ runs on every input, no branch, memory index, loop count or division depends on a secret or decoded value, no such value enters floating-point arithmetic, and rejected values are zeroed.

Even the public matrix counts here, because a trial expands it, like the errors, from a decoded value. So the samplers must not reject. [Guo et al.](https://eprint.iacr.org/2021/1485) show how rejection sampling on decoded values leaked the key in HQC and BIKE.

In twelve builds of our prototype, [taint tracking](../../bench/ct/README.md) finds no branch or address in a trial that depends on the key or the ciphertext, apart from masked loads in one AVX-512 build. The vector builds search their sampler tables by permuting registers with secret indices. We assume that such permutes, masked loads and integer multiplications run in fixed time. Power analysis, faults and compilers are outside our model.

**The wallet must keep to the game.**

- It must not react visibly to a payment, as a wallet or over a connection, or it shows who owns the address. [Tramèr, Boneh and Paterson](https://eprint.iacr.org/2020/220) study such reactions.
- It must credit only what the returned index owns. Otherwise a sender could encrypt to one address a payment that names another, and learn from its acceptance that they share a wallet.
- Its seeds must be fresh. If one pair $(\mu,\mathsf{ad})$ goes to both an honest address and a malicious one, the malicious payee can open the other payment, given its address. A seed may instead be derived, under a sender's secret, from the address, label, $w$ and payload. That costs one more step in the proof (Section 4 gives the term), and equal inputs then give equal ciphertexts.
- Its payloads must be authenticated and all of one length.

The game says nothing about ciphertexts sent to a malicious address, which can mark them, or about keys and seeds that are revealed later. Section 4 allows other wallets' keys to be revealed when there is one challenge.

**One key shows everything.** The viewing key $\mathsf{dk}$ issues addresses and reads receipts. The secret $\mathbf{s}$ derived from it is what leaking trials put at risk. A holder of either sees which ciphertexts go to the wallet, with their indices and seeds, and which addresses belong to it. Given the address, label and $w$, they can compute the shared key too. A separate ML-KEM key for each address can be disclosed address by address, and says nothing about the others.

## 6. Cost

The table compares our [prototype](../../code/delivery/diversified-kem/README.md) with ML-KEM-1024, and with two parameter sets from [the companion page](lwe-diversified-addresses.md), which applies the same idea to other instances. Their addresses are counted without that page's 51 bytes of wallet data.

| | This scheme | ML-KEM-1024, one key per address | Gaussian set L34, $q=65537$ | Eight-sample set D87 |
| --- | --- | --- | --- | --- |
| Ciphertext, bytes | 1,584 | 1,568 | 1,488 | 2,384 |
| Address, bytes | 1,584 | 1,568 | 1,456 | 2,512 |
| Trial with AVX2, ms | 0.115 | 0.027 per key, or 0.006 precomputed | 0.049 | 0.41 |
| $\mathsf{Enc}$ with AVX2, ms | 0.081 | | 0.025 | 0.11 |
| Mean failure rate | $2^{-255}$ | $2^{-174.8}$ (FIPS 203) | $2^{-278.6}$ with exact sampling | $2^{-227}$ with exact sampling, apart from bad keys |
| Instance | a published set, with unlimited samples | the standard's | two of ours, one of them with unlimited samples | ML-DSA-87's, with eight samples |

This scheme's failure bound holds for its actual samplers. For the companion page's two sets, counting the sampler's error raises the bounds to $2^{-192}$ and $2^{-170}$, though the theorems there pay that error only once for each key or address. Both eight-sample figures leave out *bad keys*, a share of at most $2^{-128.2}$, for which we prove no bound.

[Our times](../../code/delivery/diversified-kem/timing.out) are medians of three passes with gcc, for one ciphertext at a time. The ML-KEM times are from [our page on trial decapsulation](trial-decapsulation.md), and the last two columns are from [the companion page's run](../../code/delivery/lwe-diversified-addresses/time.out) on the same processor. With AVX-512 a trial takes 0.068 ms, and with SSE4 0.21 ms. Builds that scan whole tables instead of permuting registers take 0.42 ms in SSE4 and 1.5 ms in scalar code. Making an address takes half as long as a trial.

Hence one trial costs roughly as much as four ML-KEM-1024 decapsulations in AWS-LC, or nineteen in the library of [note 000003](../../../000003-fast-mlkem-mldsa/README.md) with precomputed keys. A wallet with many ML-KEM keys can do much better still, by [decrypting under every key and re-encrypting only once](trial-decapsulation.md). Working on batches of ciphertexts, that method tries 8 keys in 0.007 ms per ciphertext and 256 keys in 0.097 ms. Against it, one key saves time only beyond a few hundred addresses. Its real gain is that the addresses never run out.

Sending is costly on a small device. $\mathsf{Enc}$ [takes](../../code/delivery/diversified-kem/device.out) 12.7 million cycles on an emulated Cortex-M4, or 6.8 million if the device has no cache and may read tables at secret indices. [Abdulrahman, Hwang, Kannwischer and Sprenkels](https://eprint.iacr.org/2022/112) reach 1.3 million for Kyber-1024.

Our ciphertexts, and our addresses apart from the index, look like uniform bytes as they stand. ML-KEM-1024 gets there with the encodings of [Günther, Stebila and Veitch](https://eprint.iacr.org/2024/1086), at 1,658 bytes for a ciphertext and 1,530 for a key.

## 7. Use in a wallet

In [the recursive design](../systems/recursive-design.md), a ledger on hash-based proofs that anyone can merge, the *scanning wallet* relies on no files and tries to decrypt every payment. Each of its accounts has eight ML-KEM-1024 keys, and addresses that share one are linked. With our KEM it could issue a fresh address every time, while a payment stays at 2,272 bytes without its proof.

[The page on wallets with fresh addresses](one-key-kem-wallets.md) works this out. With one use of our game, its Theorem 4 sketches why an account's addresses are unlinkable until it spends or delegates a proof. That wallet uses its own pseudorandom function to derive $g$ and the key that it gives to $S$ and $E$. It derives its shared key from $(\mu,\mathsf{ad},d)$ alone, so the last clause of Theorem 5(a) does not apply to it.

The full scan remains, and gets slower. For a wallet with eight accounts, each with its own viewing key, eight whole trials [take](../../code/delivery/one-key-kem-wallets/timing.out) 0.93 ms per payment with AVX2, against 0.027 ms for those accounts' 64 ML-KEM keys in batches. A *shared trial* decodes under all eight keys, selects one in constant time and re-encrypts once, in 0.14 ms. Lemma 1 of that page bounds what it adds to the theorems on funds and privacy.

## 8. Related work, Lean and open problems

The scheme can be read as Fujisaki–Okamoto on public keys that are resampled under one secret. [Liu and Tromer](https://eprint.iacr.org/2021/1256) resample lattice keys in this way to make oblivious message retrieval unlinkable (their Section 9.3). [Ling, Nguyen, Wang and Xu](https://eprint.iacr.org/2018/1251) rerandomize lattice keys, after the key-oblivious encryption of [Kohlweiss and Miers](https://eprint.iacr.org/2014/824), and [Young and Yung](https://eprint.iacr.org/2016/341) discuss the kindred notion of incomparable public keys. [Eaton, Lamontagne and Matsakis](https://eprint.iacr.org/2024/946) prove keys derived from one Kyber key unlinkable in the presence of decapsulation oracles, with one trial per key. Recovering the index and recomputing the address follows the Lelantus Spark of [Jivanyan and Feickert](https://eprint.iacr.org/2021/1173).

Among our tools, adding public noise to a rounded key appears in [Bos et al.](https://eprint.iacr.org/2017/634) and in [Lyu, Liu and Ling](https://eprint.iacr.org/2024/714). Giving every key its own samples in the reduction is Lemma 3 of [Badrinarayanan, Masny and Mukherjee](https://eprint.iacr.org/2022/415). [Grubbs, Maram and Paterson](https://eprint.iacr.org/2021/708) study anonymity and robustness for post-quantum KEMs. Theorem 5(a) and (b) are binding properties of the kind that [Cremers, Dax and Medinger](https://eprint.iacr.org/2023/1933) define for honest, leaked and malicious keys. Theorem 7 builds on the analysis of hints by [Kim, Lee, Seo and Song](https://eprint.iacr.org/2023/623).

The core of Theorem 3 is the usual argument for the Fujisaki–Okamoto transform. It tests ciphertexts against the list of queries, at a cost set by the failure rate and the ciphertext's entropy, as in Theorem 3.1 of [Hofheinz, Hövelmanns and Kiltz](https://eprint.iacr.org/2017/604). For quantum queries and explicit rejection, [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2021/280) extract from a compressed oracle instead, and [Hövelmanns, Hülsing and Majenz](https://eprint.iacr.org/2022/365) combine that with one-way to hiding, as Theorem 6 does. [Duman et al.](https://eprint.iacr.org/2021/1351) analyze hashing the recipient's key into the transform's oracles, as our point does for $G_c$ and $G$.

**Lean.** [Our Lean proofs](../../lean/delivery/diversified-kem/README.md) cover the deterministic parts of the scheme, whatever the oracles and samplers output. They prove the rounding facts of Appendix A, and that a ciphertext made with good randomness decodes and is accepted. When $\mathbf{r}$ and $\mathbf{s}$ come from the narrow sampler, bad randomness pushes some signed sum of four coefficients past the threshold in the proof of Theorem 2. Given Inj, two acceptances of one $\mathbf{u}$ agree on the point, as in Theorem 5(a) and (b). On the prototype's test vectors, the kernel checks that the Lean definitions give the same decoded bits and narrow draws. With the outputs of the hashes and samplers entered as data, it also checks that they give one vector's address and ciphertext, and that its randomness is good. The probabilities of Inj and of bad randomness, the samplers' distributions, the games and the C code lie outside Lean.

**Open problems.** What security level, classical or quantum, do the lattice terms support? Does the game survive adaptive corruption, beyond the case of one challenge? Is there a failure bound for the worst key, rather than the average one? Does robustness hold when the address word can be chosen apart from the key given to $S$ and $E$? And what would it cost to protect a trial against leaks other than timing?

## Appendix A. Proofs

### Rounding

Three facts follow from the definitions, for any even step $\Delta\mid q$.

- (R1) If $y$ is uniform, then $`\mathsf{Rd}_{\Delta}(y;t)`$ is uniform for every $t$.
- (R2) The map $`(b,t)\mapsto\mathsf{Lf}_{\Delta}(b;t)`$ is a bijection onto $`\mathbb{Z}_q`$.
- (R3) Rounding and then lifting adds $\Delta/2-((y+t)\bmod\Delta)$ to $y$, which we write as $\frac{1}{2}+\varepsilon$. For fixed $y$ and uniform $t$, the error $\varepsilon$ is uniform on $\Delta$ points centered on zero, and $\mathbb{E}e^{a\varepsilon}\le\sinh(a\Delta/2)/(a\Delta/2)\le e^{a^2\Delta^2/24}$.

### The code and its decoder

The code is built by doubling. A codeword of length 4 repeats one bit. A codeword of length $2n$ is $`(a\oplus b\,\Vert\,b)`$, where $a$ is a codeword of length $n$ and $b$ is any $n$ bits of even weight. So the XOR of the two halves is $a$, and once $a$ is known, each half gives a copy of $b$.

The decoder follows this recursion on the integers $L_i=\lfloor(2^{30}-|z_i|)/2^{10}\rfloor$, reading a negative value as a 1.

1. Going down, it replaces each pair $`L_i,L_{n+i}`$ by $`\min(|L_i|,|L_{n+i}|)`$ times the product of their signs. This estimates $a_i$, with the reliability of the weaker parent.
2. At length 4, the values vote by their sum.
3. Going up, it adds the two copies of $b_i$ to get $`y_i=L_{n+i}+(-1)^{a_i}L_i`$, and reads $b_i$ from the sign. If $b$ comes out with odd weight, it flips the bit with the least $|y_i|$.

### Proof of Lemma 1

We first show that, once the error is fixed, $\mathbf{u}$ determines $\mathbf{r}$. If $\mathbf{r}\ne\mathbf{r}'$ give the same $\mathbf{u}$ with the same $`\mathbf{e}_1`$ and $t_u$, then for $\mathbf{f}=\mathbf{r}-\mathbf{r}'$ every coefficient of $\mathbf{f}A$ lies in $(-\Delta_u,\Delta_u)$.

Fix $\mathbf{f}$. By (S1) its coefficients lie in $[-144,144]$, so one of its entries is outside $2^8R_q$. The prime 2 is totally ramified, so the ideals of $R_q$ form a chain, and the entries generate an ideal $I\supseteq 2^8R_q$. For uniform $A$, the product $\mathbf{f}A$ is uniform on $I^4$. Given its class modulo $2^8R_q$, its coefficients are independent and uniform on cosets of $`2^8\mathbb{Z}_q`$. So they all lie in the interval with probability at most $(2\Delta_u/q)^{1024}=2^{-10240}$.

There are $`289^{1024}<2^{8372}`$ differences $\mathbf{f}$. There are at most $2^{385}$ matrices, one for each name and $`D^{*}`$ more that the proof of Theorem 3 draws ahead. So except with probability $2^{-1483}$, no matrix has such an $\mathbf{f}$. Now $\mathbf{r}$ is independent of $`\mathbf{e}_1`$ and takes no value with probability above $2^{-3400}$, which gives the first claim.

Distinct points have independent randomness. There are fewer than $2^{1152}$ points, each used with its name's matrix or one of the $`D^{*}`$ others. So two of them give the same $\mathbf{u}$ with probability below $2^{2(1152+129)-3400}$. In what follows, Inj includes these extra matrices. ∎

### Proof of Theorem 2

By (R3), and since $16\Delta_v=q/2$, we have $z=\frac{q}{2}C(\mu)+\xi$ with the noise

```math
\xi=\mathbf{r}\cdot(\mathbf{e}+\varepsilon_b)-(\mathbf{e}_1+\varepsilon_u)\cdot\mathbf{s}+e_2+\varepsilon_v+o.
```

Here $\varepsilon_b,\varepsilon_u,\varepsilon_v$ are the three rounding errors, and $o$ collects the halves from (R3). By (S1), $`|o_i|\le(\Vert\mathbf{r}\Vert_1+\Vert\mathbf{s}\Vert_1+1)/2<2^{15.1}`$.

*Good randomness decodes.* Negate each of the decoder's values whose true bit is 1, so that a positive value points the right way. The inputs then exceed $(2^{30}-|\xi_i|)/2^{10}-1$, so with good randomness any four of them have a positive sum. Going down, a value is at least its smaller parent, and distinct values have disjoint parents. So the property passes to every level, and the vote is right.

Going up, $y_i$ is the sum of two parents, so any two of the $y_i$ have a positive sum. At most one of them is not positive, and that one is strictly the least in size. The parity check flips it if and only if it was read wrongly.

*Bad randomness is rare.* Let $\kappa$ range over the elements of $R$ with four coefficients $\pm 1$ and the rest zero. Bad randomness has $\langle\kappa,\xi-o\rangle\ge\theta$ for some $\kappa$, with the threshold $\theta=q-2^{12}-2^{17.1}$. We bound each such event through its moment generating function. The oracles and dithers make $`\mathbf{r},\mathbf{s},\mathbf{e},(\mathbf{e}_1,e_2),\varepsilon_b,\varepsilon_u,\varepsilon_v`$ independent, so only the products need thought.

Let $y$ and $y'$ be independent vectors with $\mathbb{E}e^{\langle a,y\rangle}\le e^{V|a|^2/2}$ for all $a$, and likewise for $y'$ with $V'$. For any matrix $B$ and a standard normal vector $\gamma$,

```math
\mathbb{E}e^{y^{\top}By'}\le\mathbb{E}e^{V|By'|^2/2}=\mathbb{E}e^{\sqrt{V}\gamma^{\top}By'}\le\mathbb{E}e^{VV'|B^{\top}\gamma|^2/2}=\det(I-VV'BB^{\top})^{-1/2},
```

as long as $VV'BB^{\top}\prec I$. For ring elements, the bilinear form $\langle\kappa,yy'\rangle$ has the singular values $|\kappa(\omega)|$, at the roots $\omega$ of $\zeta^{256}+1$. We integrate the wide terms first, jointly by (S3), and put $V_b=16(\sigma^2+\Delta_b^2/12)$ and $V_u=16(\sigma^2+\Delta_u^2/12)$. Markov's inequality then bounds the probability of bad randomness by

```math
\sum_{\kappa}\min_{\tau}e^{-\tau\theta+2\tau^2\sigma^2}\Big(\frac{\sinh(\tau\Delta_v/2)}{\tau\Delta_v/2}\Big)^4\prod_{\omega}\big[(1-\tau^2V_b|\kappa(\omega)|^2)(1-\tau^2V_u|\kappa(\omega)|^2)\big]^{-4},
```

where $\omega$ takes one root from each of the 128 conjugate pairs, and $\tau>0$ keeps every factor positive. Multiplying $\kappa$ by $\zeta$ preserves $|\kappa(\omega)|$, so the sum is 128 times the sum over the $8\binom{255}{3}$ elements with constant coefficient $+1$. [We enumerate these](../../code/delivery/diversified-kem/failure.sh), and the total is below $\delta=2^{-255}$. ∎

This is a mean over $T$ too. A fixed $T$ has a failure rate of at most $2^a\delta$, except with probability $2^{-a}$.

### Proof of Theorem 3

Put $p=2^{-256}$, and assume the conclusions of Lemma 1. We go from Real to Ideal in eight steps, and call the result of step $k$ game $k$. Each bad event is bounded in the later of its two games.

*Step 1 (viewing keys).* Replace $S,F,E$ under each $`\mathsf{dk}_W`$ by private random functions. The viewing keys are now unused, so the probability that a query names one, or that two are equal, is at most $(Q+n_W)n_Wp$.

*Step 2 (unissued indices).* Let Dec reject if $W$ has not yet issued the decoded index. Under Inj, $\mathbf{u}$ belongs to at most one point, which is fixed by $X,G_c,T$. For game 1 to accept, that point's address word must equal a $g$ that has never been read. This costs $Q_Tp$.

*Step 3 (names).* Let Issue overwrite $X(d,g)$ with a fresh matrix and dither. Nothing changes unless an earlier address, or an earlier query to any oracle, contains the name $(d,g)$, and then we stop the game with output 0. Each query or address can meet at most $\nu$ fresh words, so this costs $(Q_1+D)\nu p$.

Each address now gets a fresh matrix, dither and error, whatever its index, so we can fix these before the game starts. Draw ahead the random strings for each $\mathbf{s}$, and for $(A,t,\mathbf{e})$ in each of $`D^{*}`$ *slots*, which Issue will use in turn. With adaptive owners every wallet needs $D_1$ slots of its own. Each slot $i$ now has a fixed share $\delta_i$ of bad random strings, independent of $G_c$, and $`\mathbb{E}\max_i\delta_i\le D^{*}\delta`$.

*Step 4 (Dec without the secret).* Answer a challenge pair by ownership, with the least $j$ and the shared key $G(P_j,w)$. Names are distinct, so the pair has one owner. For any other pair, search the adversary's queries to $G_c$ for a point, with this label and at an address of $W$, that encrypts to $c$.

If its randomness is good, the ciphertext of such a point, or of one of Chal's, decodes, unmasks the right index and is accepted in game 3 too. So, given Inj, the games can differ in only two ways. One of the $Q_1+n_C$ fresh values of $G_c$ may be bad, which costs $`(Q_1+n_C)D^{*}\delta`$. Or game 3 may accept at a point that neither the adversary nor Chal has read. (A point that Chal has read encrypts to its own challenge pair.) The value of $G_c$ there is independent of what was decoded, so this costs $Q_T2^{-3400}$.

*Step 5 (addresses).* Now $\mathbf{s}$ and $\mathbf{e}$ are used only in $\mathbf{b}$. Draw them when they are needed, from exact Gaussians, at a cost of $(n_W+D)\epsilon$. Then run one hybrid per wallet. At each Issue the reduction takes four samples as the rows of $A$ and $A\mathbf{s}+\mathbf{e}$, draws $t$ and rounds. This costs $n_W\mathsf{L}(4D_1)$. By (R1) it leaves $(A,t,\mathbf{b})$ uniform, and so by (R2) the $4\times 5$ matrix $Y_i=(A\mid\mathsf{Lf}(\mathbf{b};t))$ of each address $i$ is uniform.

*Step 6 (private randomness).* Let Hit be the event that the adversary ever queries $G_c$, $M$ or $G$ at an input that starts with some $`(\mu_j,\mathsf{ad}_j)`$, or that two challenges share both seed and label. Let Chal, and Dec on challenge pairs, use private randomness, masks and shared keys in place of these oracles. On other pairs, Dec reads $M$ and $G$ only where the adversary has queried $G_c$. So for each bit $\beta$, the probability of output $\beta$ without Hit is unchanged. Then give the challenges exact Gaussians, at a cost of $n_C\epsilon$.

*Step 7 (ciphertexts).* Make each $`(\mathbf{u}_j,v_j)`$ uniform in turn. It comes from five samples under the secret $\mathbf{r}$, whose public parts are the columns of some $Y_i$. The reduction for challenge $j$ cannot know $i$ in advance, so it draws five samples at *every* Issue and, by (R2), makes their public parts that address's $Y_i$. When the challenge comes, it rounds the samples of the address named and discards the rest. Earlier challenges are uniform, and it computes later ones itself. This costs $n_C\mathsf{L}(5D)$. Alternatively, order the hybrids by address and then by use of that address. Each reduction then plants five samples once, and the cost is $Dn_1\mathsf{L}(5)$.

The reductions draw the seeds, so they can test for Hit. In game 7 the seeds are unused, and Hit has probability at most $(Q+n_C)m2^{-247}$. Writing $\Pr_k$ for probabilities in game $k$,

```math
\Pr_5[\beta]\ge\Pr_7[\beta]-A_S-n_C\epsilon-\Pr_7[\mathrm{Hit}].
```

This holds for both values of $\beta$, so it bounds the difference between the games with each term paid only once.

*Step 8 (Ideal).* Drop the stop and the overwriting of step 3, which costs $(Q_1+D)\nu p$ again. Finally, let Dec search all seeds, as Ideal does. A point that nobody has read matches some call with probability at most $Q_TD2^{247-3400}$. ∎

**The prototype's oracles.** The prototype splits each of $S,X,E,G_c$ into eight parallel streams, and a query to any stream counts as a query at that input. Its hash is cSHAKE256. Treating that as a sponge adds to $\Lambda$ about $2^{-512}$ times the square of the total number of permutation calls, of which a trial [makes](../../code/delivery/diversified-kem/timing.out) 489.

**Widening.** Let $2^{17}\le\sigma_0\le 2^{17.45}$, and put $\sigma^{\prime 2}=\sigma^2-\sigma_0^2$. By Lemma 8 in Appendix B, adding a draw from $`\mathcal{D}_{\sigma'}`$ to one from $`\mathcal{D}_{\sigma_0}`$ gives $`\mathcal{D}_{\sigma}`$ up to a tiny distance. The same addition keeps a uniform value uniform. So Module-LWE at our width is at least as hard as at any such $\sigma_0$.

### Proof of Corollary 4

(a) Move each of the two worlds to Ideal. There the answer for address $i$ says whether $c$ is an encryption to $i$ or a challenge to it. By Inj, and since names are distinct, at most one address answers. So neither the answers by address nor the merged ones depend on the owners. This stays true for drawn indices unless one repeats within a wallet of either world, or two names coincide. Counting repeats of the fresh bits, that has probability at most $D(D_1-1)(2^{-128}+p)+D\nu p$. This is at most $DD_12^{-128}$ whenever the latter is below 1, since $D_1-1+\nu\le DD_1$.

(b) With the challenge pair refused, the world with real challenges is within $\Lambda$ of Ideal. In the other world the reduction draws the uniform strings itself and never calls Chal, so it pays $\Lambda_0$. The two Ideal games are the same, since both refuse the challenge pair and judge other pairs by one test. In use, wallets do try a dummy. They accept only the $\mathbf{u}$ of some point, and $\mathbf{u}$ has 11,264 bits, so a uniform $c$ is accepted with probability below $2^{1152-11264}$.

(c) Move both worlds to Ideal, where $K_j$ is uniform and $c_j$ does not depend on the address. ∎

### Proof of Theorem 5

Part (a) is Inj. In (b), both acceptances are at one point by (a), so $F(\mathsf{dk},d)=F(\mathsf{dk}',d)$. With chosen keys, a new value of $F$ may collide with any earlier one. If either key is honest, the value under the other key must hit one of the $n_W$ honest words at its index, whether or not they have been read.

For (c), let the adversary end by running $\mathsf{Addr}$ and $\mathsf{Enc}$, so that it has queried the point in question. Game 4 above accepts at every such point, which gives the bound against senders.

Against an adversary who holds the keys, we draw everything ahead in an array. Number the keys by $k$, either by wallet or in order of first use. Number each key's indices by $a$, in order of first use, and the queries to $G_c$ at each name by $b$. Unless a fresh $g$ meets a name that was already queried or made, which gives the last term of each bound, all answers come from the array. Each cell $(k,a,b)$ is bad with probability at most $\delta$. And $Q$ queries can reach only cells with $a+b\le Q$, or with $k+a+b\le Q+1$ if the adversary picks the keys. ∎

### Quantum oracles

The proof of Theorem 3 reads the list of the adversary's queries, and asks whether any of them hit a secret value. Neither makes sense for queries in superposition, but the same eight steps go through with other tools.

**Theorem 6 (quantum oracles).** Let the adversary query the oracles in superposition, in $\mathfrak{d}$ rounds of parallel queries, while its calls to the game stay classical. A query to one stream counts twice, in the numbers of queries and of rounds. Let $n_S$ be the number of distinct pairs $(\mathsf{ad},c)$ given to Dec, and put $p=2^{-256}$ and $p'=2^{-247}$. Take $\mathsf{L}$ against quantum reductions that have random oracles of their own and sample the exact distributions to within $2^{-1000}$. Then $|\mathrm{Real}-\mathrm{Ideal}|$ is at most

```math
\begin{aligned}&n_W\mathsf{L}(4D_1)+A_S+2\sqrt{(2\mathfrak{d}+1)(A_S+8Qmp')}+4\sqrt{(\mathfrak{d}+1)Qn_Wp}\\&+\Big(\big(\sqrt{n_S+n_C}+\sqrt{32(2\mathfrak{d}+1)Q_1}\big)^2+2\Big)D^{*}\delta+3D\sqrt{Q_1p}\\&+(n_W^2+Q_T+2D\nu)p+(n_S+n_C)mp'+(n_W+D+2n_C)\epsilon+2^{-300}.\end{aligned}
```

If each wallet's list of indices is fixed before any query (*fixed lists*), as when wallets draw them, the term $3D\sqrt{Q_1p}$ goes. Then $D_1$ is the length of the longest list, $\nu$ counts the listings of one index, and $`D^{*}`$ is the lists' total length, which replaces $D$ in $A_S$ and $D\nu$. With adaptive owners that length is $n_WD_1$.

Corollary 4 follows as before, and steps 1 to 4 give delivery against malicious senders. Theorem 5(b), delivery against key holders and the sponge term remain classical. ([Our indifferentiability bound](../quantum-proofs/sponge-quantum-indifferentiability.md) treats the sponge under quantum queries.)

The proof uses three tools.

- *One-way to hiding*, from Theorem 1 and Corollary 1 of [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904). Let two oracles agree outside a set. Imagine measuring whether each query lies in the set, and let Find, of probability $`P_{\mathrm{find}}`$, be the event that one does. Swapping the oracles changes the probability of an output, and also its square root, by at most $`2\sqrt{(\mathfrak{d}+1)P_{\mathrm{find}}}`$. If the set is independent of one oracle and of the algorithm's input, then $`P_{\mathrm{find}}`$ is at most $4Q$ times the largest probability that a given element is in the set.
- *Adaptive reprogramming*, from Theorem 1 of [Grilo, Hövelmanns, Hülsing and Majenz](https://eprint.iacr.org/2020/1361). After $Q_1$ queries, resampling an oracle at an input with a fresh 256-bit word costs at most $\frac{3}{2}\sqrt{Q_1p}$, even given a side output drawn with that input.
- *Compressed oracles*, due to [Zhandry](https://eprint.iacr.org/2018/276), as in Section 2.2 of [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2021/280). The oracle is held in superposition, with one cell for each input. A change of basis on every cell turns it into a database with at most one entry per query.

That database stands in for the list of queries. Let *full Dec* answer challenge pairs by ownership. On other pairs, it finds the first point at $W$'s issued addresses whose $G_c$ value gives $(\mathbf{u},v)$, and then tests $x$. Under Inj, this is Ideal's Dec.

**Claim (database search).** Fix matrices that meet Lemma 1, and compress $G_c$, treating Chal's reads as ordinary queries. If full Dec searches the database instead of the function, the run changes by a tiny amount. This also holds with the measurements for Find, since they commute with compression.

*Proof.* The search is a unitary $V$ controlled by at most $D2^{247}$ cells. Its two forms are $V$ and $UVU$, where $U=\bigotimes U_P$ is the compression. With the other cells fixed, $V=\Pi\otimes o_1+(1-\Pi)\otimes o_2$, where $\Pi$ projects cell $P$ onto the values that give $(\mathbf{u},v)$, and $o_1,o_2$ write the two possible answers. By our Lemma 1 and Lemma 3.3 of Don et al., $\Vert[U_P,\Pi]\Vert\le\sqrt{2\cdot 2^{-3400}}$. Summing over cells and calls gives at most $2Q_TD2^{249-1700}$. The sparse encoding in their Appendix B makes the search of the database efficient. ∎

*Proof of Theorem 6.* We follow the steps of Theorem 3. A stopped game outputs 0.

*Steps 1 to 3.* Draw the viewing keys at the start, which repeats one with probability at most $n_W^2p$. Make the adversary's oracles fresh at the inputs that name a key. One-way to hiding applies, with $`P_{\mathrm{find}}\le 4Qn_Wp`$. Step 2 is unchanged, since $g$ now comes from a private function. In step 3, stop on a repeated name, and apply adaptive reprogramming to each Issue in turn. The distinguisher overlays the earlier matrices itself, so only $Q_1$ queries come before. With fixed lists, overwrite at all the distinct names at the start instead, which leaves the distribution unchanged. Draw $g$ ahead with each slot.

*Step 4 (full Dec).* Real and full Dec differ only through bad randomness, so we make badness an oracle of its own. Fix everything but $G_c$. A point *matches* a slot if it has that slot's $g$ and $H(\mathbf{b})$. Let its *bad set* be the union of the bad strings of the slots that it matches, padded if need be to a share of $2^{-1070}$. Points that match no slot have none. The largest share $m_0$ is at most $\sum_i\delta_i+2^{-1070}$, so it has mean at most $`D^{*}\delta+2^{-1070}`$. We give up if $m_0>\frac{1}{2}$, which costs twice that mean. Now write $`G_c(P)=G_{\varphi(P)}(P)`$, where $G_0(P)$ is drawn from outside the bad set and $G_1(P)$ from inside. The bits $\varphi(P)$ are independent, and each is 1 with probability equal to its bad set's share.

Under either function, a value of $\mathbf{u}$ has probability at most $2^{-2330}$, and there are $2^{760}$ choices of seed, label, index, slot and function. So except with probability $2^{-810}$, each pair has at most one *candidate*, a point that gives its $(\mathbf{u},v)$ under either function. Let an algorithm $B$ run the adversary and answer its calls with $G_0$ and full Dec. It lists Chal's points and each pair's candidate, using the matrix of the issued slot. Games 3 and 4 both equal this run until a listed point has $\varphi=1$.

To bound that event, give $B$ the functions as input, and an oracle for $\varphi$. It queries this twice for each of the adversary's queries, up to the last call. Its final test of the list reads $\varphi$ from its input. With the zero oracle in place of $\varphi$, the run up to that test ignores $\varphi$. So the test fires with probability at most $(n_S+n_C)m_0$. Find is decided before the test, by a run whose input is independent of $\varphi$, so $`P_{\mathrm{find}}\le 8Q_1m_0`$. The square-root form of one-way to hiding now gives a bound that is linear in $m_0$, and we take its mean.

*Step 5 (addresses).* Swap in the exact Gaussians. Compress $G_c$, so that by the claim Dec is efficient, run the classical step 5, and decompress.

*Step 6 (private randomness).* Let Dec skip Chal's points in its search. This is free under Inj, since such a point passes the test of $x$ only on its own challenge pair. Then couple each of Chal's random strings with an exact draw, and use that draw. By Chernoff's bound, the probability of a mismatch averages less than $2\epsilon$ over the $2^{247}$ seeds of any label and address. So this costs $2n_C\epsilon$.

Next we fix the seeds in advance. The $k$-th challenge with a label takes the seed $\varsigma(\mathsf{ad},k)$, for a random function $\varsigma$. Let the bit $\psi(\mu,\mathsf{ad})$ mark these seeds, for all labels and all $k\le m$. Take two independent copies $H_0,H_1$ of the oracles $(G_c,M,G)$, and answer each query from $`H_{\psi}`$, which leaves the distribution unchanged. Chal, and Dec on challenge pairs, now read $H_1$.

On other pairs, let Dec run on $H_0$, without the skip. It raises a flag if $\psi=1$ at a candidate under $H_0$, or at a candidate under $H_1$ that is not yet one of Chal's points. On a repeated seed, Chal raises the flag and draws private values. While the flag is down, every candidate that would not have been skipped has $\psi=0$, so the old and new Dec agree in their searches and in their reads of $M$ and $G$. Hence the probability of output $\beta$ with no flag is unchanged. Finally, use one-way to hiding to replace $\psi$ by zero in the answers to the adversary's queries, each of which reads $\psi$ twice.

*Step 7 (ciphertexts).* With the zero oracle, whether or not we measure for Find, the adversary's queries never read $H_1$. So the challenges' values are private, and other cells of $H_1$ are candidates only with tiny probability. Compress $H_0$. The run, the flag and Find are now all efficient, so the classical step 7 applies. It costs $A_S$, taken as the maximum over three reductions, one for each $\beta$ and one for Find. After that $\varsigma$ is unused, so $`P_{\mathrm{find}}\le A_S+8Qmp'+\text{tiny}`$.

*Step 8 (Ideal).* Decompress by the claim. Each pair now has at most one candidate, so the flag costs $(n_S+n_C)mp'$. Undo step 3. The tiny terms, some of them under a square root, come to less than $2^{-300}$. ∎

The reductions keep a quantum database of $2Q+n_C$ cells and search it at each call to Dec that is not on a challenge pair. For each query they read tables of $D$ (or $`D^{*}`$) entries in superposition and evaluate $\varsigma$ at $m$ inputs. So they take up to $Q_T(2Q_1+n_C)$ encryptions, and a number of further steps of order $Q(Q+n_C+D+m)$. As [Zhandry](https://eprint.iacr.org/2012/076) shows, they can do without oracles of their own, using functions that are $2k$-wise independent for a run with $k$ reads, the game's included. Each read then takes about $2k$ field operations.

## Appendix B. Bounding the number of samples

We describe three variants on paper. All leave $\mathsf{Enc}$ as it is. A wallet hashes its choice of variant and parameters, with its recovery seed, into $\mathsf{dk}$ and every other key that it derives, and leaves the oracles' parameter hash alone. So senders need not know the variant, and two variants share no secret or matrix. A restored wallet must know its variant or try each.

### Key-shaped errors

Suppose that the wallet kept one hidden batch of samples $`\mathbf{b}_0=A_0\mathbf{s}+\mathbf{e}_0`$, and made each row of an address as a noisy random combination of them, $`(\rho A_0+\eta,\ \rho\cdot\mathbf{b}_0+e)`$. Such a row is an encryption of zero under the public key $`(A_0,\mathbf{b}_0)`$, and any number of those look uniform by Module-LWE with five samples. It is also a sample under $\mathbf{s}$, because

```math
\rho\cdot\mathbf{b}_0+e=(\rho A_0+\eta)\cdot\mathbf{s}+(\rho\cdot\mathbf{e}_0-\eta\cdot\mathbf{s}+e).
```

An address made in that way would have to carry its whole matrix, where ours carries a short name. So we keep the hashed matrix and borrow only the error. The wallet's key gains $`\mathbf{e}_0\in R^4`$ from $`\mathcal{D}_{26}`$. Each row of an address adds $`\rho\cdot\mathbf{e}_0-\eta\cdot\mathbf{s}`$ to its error, with fresh Gaussian $\rho,\eta\in R^4$ of variances 36 and 800, drawn from $E$. The matrix $A_0$ appears only in the proof. There the wide $e$ hides $\rho$ and $\eta$ so well that, even given the error, $\rho A_0+\eta$ looks like a uniform row.

Let $\mathsf{L}'$ be the Module-LWE advantage at five samples, with the secret from $`\mathcal{D}_4`$ and the errors from $`\mathcal{D}_{26}`$. The category-128 set asks for errors of standard deviation $2^{4.6}$ at our dimension and modulus, and Lemma 8 below widens any value that rounds to this, up to $2^{4.65}$, to 26.

**Theorem 7 (five samples).** Let $`(\mathbf{s},\mathbf{e}_0)`$ and $(\mathbf{e},\rho,\eta)$ come from fixed-work samplers that meet (S2) and (S3), such as those of Lemma 9. Then Theorem 3 holds for key-shaped errors, with $n_W\mathsf{L}(4D_1)$ replaced by

```math
\min\{n_W\mathsf{L}(4D_1),\ (8D+n_W)\mathsf{L}'+n_W2^{-250}+D2^{-218}\}.
```

A share of at most $2^{-251}$ of the keys are bad, so the failure terms gain $n_W2^{-251}$, or $Q2^{-251}$ when the adversary picks the keys in Theorem 5(c). Leaving those keys out, the proof of Theorem 2 gives $\delta=2^{-255}$, with $V_b$ larger by $16\cdot 2^{31}$. The reductions add one matrix factorization in dimension 2,048. Theorem 6 holds with the same changes, for $\mathsf{L}'$ against quantum reductions. With fixed lists, $`D^{*}`$ then replaces $D$ in the bound above.

So with $A_S=Dn_1\mathsf{L}(5)$, no assumption needs more than five samples. The factor $8D$ is $2^{23}$ for one wallet with $2^{20}$ addresses. On the rough model of Section 4, with the core-SVP cost $2^{102}$ of block size 350, the five-sample bound [reaches 1](../../code/delivery/diversified-kem/rough_model.out) there after $2^{79}$ steps. At both counts of Appendix D, the $Q_T$ calls alone make it vacuous. At a cost of $2^{128}$, the level that names the category-128 set, it starts near $2^{-5}$ at counts of $2^{40}$, and is still vacuous at $2^{64}$.

A trial also samples and multiplies 32 more ring elements. A build that does this work, with the tables of $\mathsf{Wide}$ in place of the variant's own, [takes](../../code/delivery/diversified-kem/timing.out) 0.19 ms instead of 0.115 with AVX2, and 0.106 ms instead of 0.068 with AVX-512.

The proof needs the familiar fact that wide enough discrete Gaussians add like continuous ones, as in the convolution theorem of [Peikert](https://eprint.iacr.org/2010/088). Write $`\mathcal{D}_{\Sigma,c}`$ for the discrete Gaussian on $\mathbb{Z}^n$ with covariance parameter $\Sigma$ and center $c$.

**Lemma 8 (Gaussian sums).** Let $\lambda\ge 1$, and put $\iota=2.1e^{-2\pi^2\lambda}$ and $\varrho=\big((1+\iota)/(1-\iota)\big)^n$.

- (a) If $\Sigma^{-1}\preceq I/\lambda$, then a Gaussian density of covariance $\Sigma$ sums over $\mathbb{Z}^n$ to a value between $(1-\iota)^n$ and $(1+\iota)^n$, whatever its center.
- (b) If $\Sigma_1^{-1}+\Sigma_2^{-1}\preceq I/\lambda$, then the sum of independent draws from $`\mathcal{D}_{\Sigma_1,0}`$ and $`\mathcal{D}_{\Sigma_2,c}`$ takes each value with the probability given by $`\mathcal{D}_{\Sigma_1+\Sigma_2,c}`$, up to a factor in $[1/\varrho,\varrho]$.
- (c) If $\Sigma^{-1}\preceq I/\lambda$, then $n$ draws from one-dimensional discrete Gaussians sample $`\mathcal{D}_{\Sigma,c}`$, up to the same factor.

Such a factor means a statistical distance of at most $\varrho-1$, which is below $2^{-223}$ at $\lambda=8.3$ and $n\le 2304$.

*Proof.* Write $`f_{\Sigma,c}`$ for the density on $\mathbb{R}^n$.

(a) In one dimension, with variance $V\ge\lambda$, Poisson summation gives $`\sum_xf_{V,c}(x)=\sum_{k\in\mathbb{Z}}e^{-2\pi^2Vk^2-2\pi ikc}`$. Since $k^2\ge 1+3(k-1)$, the terms with $k\ne 0$ sum to at most $`2e^{-2\pi^2\lambda}/(1-e^{-6\pi^2\lambda})\le\iota`$ in size. In $n$ dimensions, write the density as a product of the conditional densities of $x_k$ given $`x_1,\ldots,x_{k-1}`$. Each is a one-dimensional Gaussian, whose center depends on the earlier coordinates and whose variance is $`V_k=1/(\Sigma_{[k]}^{-1})_{kk}`$, for the leading $k\times k$ block $`\Sigma_{[k]}`$. The hypothesis says $\Sigma\succeq\lambda I$, so $`\Sigma_{[k]}\succeq\lambda I`$ and $V_k\ge\lambda$. Sum over $x_n$, then over $`x_{n-1}`$, and so on. Each sum contributes a factor in $[1-\iota,1+\iota]$.

(b) Completing the square in $x$ gives $`f_{\Sigma_1,0}(x)\,f_{\Sigma_2,c}(y-x)=f_{\Sigma_1+\Sigma_2,c}(y)\,f_{\Sigma_3,c'}(x)`$, where $\Sigma_3^{-1}=\Sigma_1^{-1}+\Sigma_2^{-1}$ and $c'$ depends on $y$. So the probability of the sum $y$ is proportional to $`f_{\Sigma_1+\Sigma_2,c}(y)\,\vartheta(y)`$, where $`\vartheta(y)=\sum_xf_{\Sigma_3,c'}(x)`$ lies in the interval of (a). Its ratio to the target probability is $\vartheta(y)$ divided by the mean of $\vartheta$ under the target.

(c) Draw $`x_1,\ldots,x_n`$ in turn, each from the discrete Gaussian on $\mathbb{Z}$ with the conditional center and variance of (a), which one Cholesky factorization of $\Sigma$ provides. The result $x$ has probability $`f_{\Sigma,c}(x)`$ divided by a product of $n$ one-dimensional sums, and the target divides it by the sum in (a). Both divisors lie between $(1-\iota)^n$ and $(1+\iota)^n$. ∎

*Proof of Theorem 7.* For the first bound, map each sample $(\mathbf{a}',y)$ to $`(\mathbf{a}'+\eta,\ y+\rho\cdot\mathbf{e}_0)`$. This turns ordinary samples into key-shaped ones exactly, and keeps uniform ones uniform.

For the second, call a key *good* if, at every root $\omega$,

```math
\sum_j|\mathbf{e}_{0,j}(\omega)|^2\le 200\cdot 256\cdot 676\quad\text{and}\quad\sum_j|\mathbf{s}_j(\omega)|^2\le 200\cdot 256\cdot 16.
```

Divided by $256\cdot 676$ and $256\cdot 16$ respectively, the sums have moment generating functions of at most $(1-\tau)^{-4}$. So a key is bad with probability at most $`256\cdot 50^4e^{-196}<2^{-251}`$, which we pay on entering and on leaving step (i) below. Draw one uniform $A_0$, and give each wallet its $`\mathbf{b}_0=A_0\mathbf{s}+\mathbf{e}_0`$. Put $\mathbf{x}=(\rho,\eta)$, and write a row's error as $`y=\rho\cdot\mathbf{e}_0-\eta\cdot\mathbf{s}+e=\Gamma\mathbf{x}+e`$.

(i) Row by row, replace the uniform $\mathbf{a}$ by $\rho A_0+\eta$. The error $y$ is a hint about $\mathbf{x}$. Completing the square, as in Lemma 7 of [Kim, Lee, Seo and Song](https://eprint.iacr.org/2023/623), shows that given $y$, the vector $\mathbf{x}$ is exactly a discrete Gaussian with $\Sigma_0^{-1}=\mathrm{diag}(\frac{1}{36},\frac{1}{800})+\Gamma^{\top}\Gamma/\sigma^2$. For good keys $\Gamma^{\top}\Gamma\preceq\mathrm{diag}(2^{26.1},2^{20.7})$, so $\Sigma_0-\mathrm{diag}(16,676)\succeq\mathrm{diag}(17.4,92)$. By Lemma 8 at $\lambda=8.3$, we may therefore split $\mathbf{x}$ into a fresh secret and error for $\mathsf{L}'$, plus a surplus $(\rho',\eta')$. The reduction holds the keys, draws $y$ and the surplus, and adds $\rho'A_0+\eta'$ to the samples that it was given. There are $4D$ rows.

(ii) Every row is now $`(\rho A_0+\eta,\ \rho\cdot\mathbf{b}_0+e)`$. Make each $`\mathbf{b}_0`$ uniform, in $n_W$ steps.

(iii) Make the $4D$ rows uniform, in the order of the calls. Each is five samples under its $\rho$, with surplus noise added as before. The earlier rows are already uniform and use no $`\mathbf{b}_0`$, so the reduction can give this row's wallet the public part of the fifth sample as its $`\mathbf{b}_0`$.

For failure, integrate $\rho$ and $\eta$ first. On good keys they add a variance below $`36\cdot 2^{25.1}+800\cdot 2^{19.7}<2^{31}`$, and [we recompute](../../code/delivery/diversified-kem/failure.sh) the sum with it.

In the proof of Theorem 6, only steps 4 and 5 see the errors. Step 4 uses only the slots' shares of bad strings, and step 5 runs the classical hybrids on values of private functions. With fixed lists every slot's rows are set at the start, so each slot counts as an address. ∎

### An index cap

Let $\pi$ be a 128-bit block cipher, with a 256-bit key hashed from $\mathsf{dk}$. Allow only the indices $`d=\pi(i\,\Vert\,0^{128-k})`$ with $`i<2^k`$, which still look random to outsiders. Before issuing an address, the wallet deciphers $d$ and refuses any other form. (A refusal is a visible reaction in the sense of Section 5.) A repeated $i$ returns the same address and shows no new sample, and each address can take any number of payments.

After step 1 of the proof of Theorem 3, replace $\pi$ by a random permutation. This costs the cipher's strong-PRP advantage for each key, plus $2^{k-128}$ for each deciphering call. The cap then only restricts Issue. So with these terms added, Theorems 3 and 7 hold with $D_1\le 2^k$. With the same terms, Theorem 6 holds with fixed lists, where a wallet's list has the indices of all the values $i$ that it may use. By step 2, $\mathsf{Dec}$ need not test the index, and it must not exit early on such a test.

Distinct values of $i$ never give one wallet the same index, whereas independent indices might collide. For this difference Corollary 4(a) adds $DD_12^{-128}$, which is $2^{-24}$ at $k=40$ and $D=2^{64}$. A wallet that draws $J$ values of $i$ repeats one with probability at most $J^2/2^{k+1}$, or $2^{-21}$ for a thousand addresses at $k=40$.

### Several secrets

Derive $n$ viewing keys from one recovery seed, with the same $n$ for all wallets. Choose an address's key by a keyed hash of its index (of $i$, if there is a cap), or by the period in which it is issued. Each key is a wallet of Theorem 3, so $n_W$ and $Q_T$ grow $n$-fold, and Corollary 4(a) hides the choice. This argument needs $n$ whole trials per ciphertext. It is cheaper to decode under every key, let a check field select one in constant time, and re-encrypt once. Lemma 1 of [the page on wallets](one-key-kem-wallets.md) bounds what this costs for the check field of its memo.

A period can hold any number of addresses, so periods bound the samples only together with a cap. The wallet must also scan under every period's key for life, unless addresses expire. And a hardware wallet with no clock takes the date from the computer that drives it. A false future date then hides incoming payments, since the wallet does not yet scan under that key.

## Appendix C. Samplers and products

### Samplers

To meet (S2), a single cumulative table would need entries of about 200 bits, and scanning it for each of a trial's ten thousand draws would be slow. So we split the Gaussian in two. A coarse table holds almost all of its mass. A draw that falls beyond that table *escapes*, and takes one of sixteen *spares*, drawn from the remaining mass with a precise table. The spares are drawn whether or not they are needed.

Fix a variance $V$ and table lengths $h_1,h_2$. Let $p_i=\Pr[|x|=i]$ for $x$ from $`\mathcal{D}_{\sqrt{V}}`$. The coarse weights are $a_i=\lfloor 2^{31}p_i\rfloor$ for $`i<h_1`$, and zero otherwise. The probability of an escape and the precise table are

```math
p_e=1-2^{-31}\sum_ia_i,\qquad c_i=2^{189}\sum_{j\le i}(p_j-2^{-31}a_j)/p_e.
```

A *run* of length $l$ reads $l$ words $\chi$ of 31 bits, each with a sign bit, and sixteen words $Y$ of 189 bits. The size of $\chi$ is the number of $`i<h_1`$ with $\chi\ge a_0+\ldots+a_i$, and $\chi$ escapes if that number is $h_1$. The spare of $Y$ is the number of $`i<h_2`$ with $Y\ge\lceil c_i\rceil$. The first sixteen escapes, in a fixed order of positions, each take a spare as their size, and later ones take 0. On every input, this is $l$ searches of the coarse table, sixteen full scans of the precise one and $16l$ masked moves.

$\mathsf{Nar}$ is one run with variance 16. $\mathsf{Wide}$ is one run with variance 2,048, whose draws are combined in fours as $z_0+16z_1+256z_2+4096z_3$. The table gives the parameters, and [the base-2 logarithms](../../code/delivery/diversified-kem/sampler_bounds.py), rounded up, of $p_e$ and of the three terms in Lemma 9(a). Its last three lines are for key-shaped errors.

| Run | $V$ | $h_1$ | $h_2$ | $l$ | $p_e$ | Overflow | Rounding | Cutoff |
| --- | --: | --: | --: | --: | --: | --: | --: | --: |
| $\mathbf{s}$ or $\mathbf{r}$ | 16 | 32 | 68 | 1,024 | −27.2 | −342 | −200.2 | −206.9 |
| $\mathbf{e}$ | 2,048 | 256 | 769 | 4,096 | −23.6 | −246 | −191.03 | −200.9 |
| $`(\mathbf{e}_1,e_2)`$ | 2,048 | 256 | 769 | 5,120 | −23.6 | −240 | −190.7 | −200.6 |
| $`\mathbf{e}_0`$ | 676 | 256 | 442 | 1,024 | −24.7 | −299 | −194.98 | −203.3 |
| $\rho$ | 36 | 64 | 102 | 4,096 | −26.8 | −300 | −197.1 | −203.4 |
| $\eta$ | 800 | 256 | 481 | 4,096 | −24.6 | −263 | −192.7 | −201.4 |

**Lemma 9 (samplers).** (a) On uniform input, a run is within statistical distance

```math
\binom{l}{17}p_e^{17}+lp_eh_2\,2^{-189}+l\Pr[|x|>h_2]
```

of $l$ independent draws from $`\mathcal{D}_{\sqrt{V}}`$. Its output $y$ has $\mathbb{E}e^{\langle\alpha,y\rangle}\le e^{V|\alpha|^2/2}$ for all $\alpha\in\mathbb{R}^l$.

(b) $\mathsf{Nar}$ and $\mathsf{Wide}$ meet (S1) to (S3), and $\Vert\mathbf{r}\Vert_1,\Vert\mathbf{s}\Vert_1\le 1024\cdot 31+16\cdot 72$. For key-shaped errors, draw $`\mathbf{e}_0`$ from further bytes of $S$, and the $\rho$ and the $\eta$ of all four rows from further bytes of $E$, by one run each. Then $`(\mathbf{s},\mathbf{e}_0)`$ is within $2^{-194.9}$ and $(\mathbf{e},\rho,\eta)$ within $2^{-190.6}$ of independent exact draws, and both meet (S3), as Theorem 7 requires.

*Proof.* (a) We couple the run with an exact one on the same words. Add a uniform real in $[0,1)$ to each $Y$ to get $`Y^{*}`$, and let the exact spare be the number of all $i\ge 0$ with $`Y^{*}\ge c_i`$. It equals $j$ with probability $(p_j-2^{-31}a_j)/p_e$, which makes up just the mass that the coarse table lacks. Give fresh spares to the escapes after the sixteenth. Distinct escapes take distinct spares, independent of the words $\chi$, so the exact run gives independent draws from $`\mathcal{D}_{\sqrt{V}}`$.

The two runs differ only if 17 words escape, or if a spare in use differs from the exact one. The latter needs $`Y^{*}\in[c_i,\lceil c_i\rceil)`$ for some $`i<h_2`$, or an exact spare above $h_2$, which has probability at most $`h_2\,2^{-189}+\Pr[|x|>h_2]/p_e`$. The number of spares in use is independent of the $`Y^{*}`$, with mean at most $lp_e$. This gives the distance.

Every actual size is at most the exact one, and the signs are independent of all the sizes. Since $\cosh$ grows with size, the joint moment generating function is at most the exact one, which Lemma 2.8 of [Micciancio and Peikert](https://eprint.iacr.org/2011/501) bounds.

(b) A narrow run has at most sixteen values above 31 in size, and none above 68. A draw takes a given value only through its table entry or an escape, independently of the other draws, so no $\mathbf{r}$ has probability above $`(p_0+p_e)^{1024}<2^{-3400}`$. Runs on disjoint bytes are independent, so their distances add and their moment generating functions multiply. $\mathsf{Wide}$ is linear in its draws, which gives the variance $\sigma^2$. Each of its three additions sums a Gaussian over a coset, with $\lambda\ge 2048/257$ in Lemma 8, and these add at most $2^{-212}$ to a run's distance. ∎

### Products

The prototype multiplies ring elements with integer arithmetic only. One factor is always narrow, so the product over $\mathbb{Z}$ is small, and we compute it modulo the four primes $p_1,\ldots,p_4=7681,10753,11777,12289$, whose product $P$ exceeds $2^{53}$. Each prime is 1 modulo 512, so $\zeta^{256}+1$ splits into linear factors, and a number-theoretic transform of eight levels turns products into products of residues. The four residues of a coefficient take 16 bits each and share a 64-bit word, so that one vector instruction serves all four primes. The next lemma joins the residues.

**Lemma 10 (exact products).** Let $x$ be an integer with $`|x|<2^{47}`$. Let $t_i\equiv x\,(P/p_i)^{-1}\pmod{p_i}$ with $`|t_i|<2^{13}`$, let $w_i$ be the integer nearest to $2^{27}/p_i$, and let $k$ be the integer nearest to $`2^{-27}\sum_it_iw_i`$. Then $`x=\sum_it_iP/p_i-kP`$.

*Proof.* The sum $`\sum_it_iP/p_i`$ is congruent to $x$ modulo each prime, so it equals $x+k'P$ for an integer $k'$. So $`\sum_it_i/p_i`$ is within $2^{-6}$ of $k'$. Replacing $1/p_i$ by $2^{-27}w_i$ moves this sum by at most $4\cdot 2^{13}\cdot 2^{-28}$. Hence $k=k'$. ∎

The prototype evaluates this formula modulo $q$. It reads each coefficient of $A$, $\mathsf{Lf}(\mathbf{b};t)$ and $\mathsf{Lf}(\mathbf{u};t_u)$ as two signed 16-bit halves, which give a size of at most $2^{31}+2^{15}$. By the bound on $`\Vert\mathbf{r}\Vert_1`$ and $`\Vert\mathbf{s}\Vert_1`$ in Lemma 9(b), every coefficient of a sum of four products is then below $2^{47}$, whatever the sampler outputs. The transforms use Montgomery multiplication and reduce only some of their sums. Following the sizes through every step, [we compute](../../code/delivery/diversified-kem/sizes.cc) that for all inputs each sum and result stays below $2^{15}$ and each $t_i$ below $2^{13}$. The products $`\rho\cdot\mathbf{e}_0`$ and $\eta\cdot\mathbf{s}$ of Appendix B have coefficients below $2^{26}$ by the cutoffs $h_2$, and the same computation covers $`\mathbf{e}_0`$ as the narrow factor, so they are exact too.

## Appendix D. Evaluating the bounds

Most statistical terms have a part that is there even with no oracle queries, which we call the *floor*, and a part that grows with them. A bound's *end* is the number of queries at which it reaches 1.

We set $n_W=D=D_1=n_C$ to $2^{64}$ or $2^{40}$, with $\nu=8$, $m=1$ and $Q_T=n_Wn_C$. Entries in the tables are [base-2 logarithms](../../code/delivery/diversified-kem/bounds.out), rounded toward the weaker bound. The first four lines below are terms of $\Lambda$, before any doubling in Corollary 4.

| Term | Counts $2^{64}$: floor | Per query | Counts $2^{40}$: floor | Per query |
| --- | --: | --: | --: | --: |
| Failure, fixed owners | −127 | −191 | −175 | −215 |
| Failure, adaptive owners | −63 | −127 | −135 | −175 |
| Guessed or repeated seeds, keys and address words | −127 | −192 | −175 | −216 |
| Inexact samplers | −124 | none | −148 | none |
| Repeats of drawn indices, in Corollary 4(a) | vacuous | none | −48 | none |

The lattice terms lose a factor of $n_W+n_C$, which is $2^{65}$ or $2^{41}$. With the senders' term taken at five samples and $n_1=n_C$, they lose about $2^{128}$ or $2^{80}$. On the rough model of Section 4, with one step for each of the $Q_T$ calls, they [start](../../code/delivery/diversified-kem/rough_model.out) near $2^{-44}$ or $2^{-116}$ in the first form. In the second they are vacuous at counts of $2^{64}$, and start near $2^{-77}$ at $2^{40}$.

The bounds for delivery against key holders, and those for quantum queries, grow faster than linearly, so we give their ends. For Theorem 6 we count only the statistical terms, with $\mathfrak{d}=Q$, $n_S=n_C$ and every query made to a single stream.

| End of the bound | Counts $2^{64}$ | Counts $2^{40}$ |
| --- | --: | --: |
| Theorem 5(c), holding one wallet's key | 128 | 128 |
| Theorem 5(c), holding every wallet's key | 96 | 108 |
| Theorem 5(c), picking the keys | 85 | 85 |
| Theorem 6, fixed owners | 91 | 103 |
| Theorem 6, adaptive owners | 59 | 83 |

The ends for Theorem 6 leave out the senders' term under the square root. Take the rough model with the quantum core-SVP cost, $2^{215}$, and count only the calls and the steps of order $Q^2$. This fits calls to Dec on challenge pairs, which need no search of the database. The term then [starts](../../code/delivery/diversified-kem/rough_model.out) near $2^{-10}$ or $2^{-46}$ at the two counts. It reaches 1 near $2^{19}$ or $2^{56}$ queries, and near $2^{69}$ for a single challenge. If instead all $Q_T$ calls are on other pairs, and each tries the $2Q_1$ cells of the adversary's queries at one step a cell, the first two ends fall to near $2^{8}$ and $2^{44}$.

The statistical floors of Theorem 6 are near the classical ones. If instead every call to Dec has a new pair, so that $n_S=Q_T$, they rise to $2^{-63}$ and $2^{-135}$ at the two counts with fixed owners. With adaptive owners the first is then vacuous and the second is $2^{-95}$. Unless the lists of indices are fixed, even a few queries matter, since they add about $2^{-62}\sqrt{Q_1}$ or $2^{-86}\sqrt{Q_1}$ at the two counts.

**A lower failure rate.** The ends in the table mark where a proof from the mean failure rate $\delta$ runs out. Keeping 12 bits per coefficient of $\mathbf{u}$ and 4 of $v$ adds 96 bytes to a ciphertext, and [gives](../../code/delivery/diversified-kem/failure.sh) $`\delta<2^{-448}`$. All three ends for Theorem 5(c) are then $2^{127}$ or more. The statistical terms of Theorem 6 end at $2^{93}$ or $2^{105}$, where the term for guessed viewing keys takes over.

**A 32-byte index.** This would add 16 bytes to each ciphertext and address. It takes a 256-bit mask $M$ and a new parameter hash, and is not combined with the index cap, whose cipher has 128-bit blocks. Repeats then cost only $D(D_1+\nu)2^{-256}$. There are more points, so the union bounds weaken. The proofs [carry over](../../code/delivery/diversified-kem/bounds.out) with *tiny* meaning $2^{-600}$, and in Theorem 6 with bad sets padded to $2^{-943}$ and a last term of $2^{-230}$.
