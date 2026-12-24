# Shuffling lattice keys with one short broadcast

Anyone can rerandomize an elliptic-curve key, any number of times. Write the key as a pair of points $(G,sG)$ and multiply both by a random scalar. The new pair looks unrelated to the old one, yet the holder of $s$ still recognizes it. So a stranger can re-key and shuffle a whole list while the owners are offline, and each owner finds their key on returning.

That suggests a private ledger in the spirit of [Quisquis](https://eprint.iacr.org/2018/990), by Fauzi, Meiklejohn, Mercer and Orlandi. Shuffle the unspent notes from time to time. A spender can then point to their note, and validators can simply delete it. There would be no need for *nullifiers*, the values that mark notes as spent. Those pile up, which is why [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, lets validators [prune](../../05-sets.md) them.

This page builds such a shuffle from LWE, for a bounded number of repetitions. We call each one a *hop*, and whoever makes it a *mixer*. To follow their key through a hop, an owner reads one broadcast. With parameters chosen for the length of the list, it takes 4 to 7 MB, whether there are $2^{20}$ keys or $2^{32}$. Mixers prove their work, so a malicious one cannot drop or corrupt a key, and one honest hop is enough to unlink the keys that pass through it. The shuffle also gives a way to elect a leader in secret. As a way to prune a ledger it is impractical, because each key takes 13 to 22 kB and every hop rewrites them all.

## The idea

### Add to the key

An LWE public key is $p=As+f\bmod q$, where the matrix $A$ is public and the secret $s$ and noise $f$ are short. The nearest thing to the curve trick is to multiply $A$ and $p$ by a short random matrix, and [Boneh, Partap and Rotem](https://eprint.iacr.org/2023/1241) develop this into rerandomizable commitments. Owners need no help to recognize theirs. But the noise is multiplied at each step, so $\log_2 q$ is linear in the number of steps.

The other way is to add a fresh key: $p'=p+As'+f'$, where the *shift* $(s',f')$ has coordinates in $`\{-1,0,1\}`$. A fresh LWE key looks uniform, so it hides $p$. After $E$ hops each coordinate of the secret has grown by at most $E$, so $\log_2 q$ need only be logarithmic in $E$. The updatable encryption of [Abou Haidar, Passelègue and Stehlé](https://eprint.iacr.org/2023/1400) also works by adding to keys, as does the key shuffle of [Abdolmaleki et al.](https://eprint.iacr.org/2026/1540)

The catch is that the secret is now $s+s'$, so the owner must be told the shift. [Alwen, Fuchsbauer, Mularczyk and Riepel](https://eprint.iacr.org/2025/365) derive it by hashing a short encrypted message. We hash too, but we would rather not post a ciphertext for every key.

### One header for everyone

The mixer picks a secret short matrix $R$ with 256 rows and posts a single *header*, $U=RA+\text{noise}$. For each key the mixer can compute $Rp$, and the key's owner can compute $Us$. Both vectors are close to $RAs$. Each side keeps the top bit of every coordinate, and hashes those 256 bits to get the shift and a new *name* for the key. Sorting the list by the new names shuffles it.

Two nearby numbers have the same top bit unless a *boundary*, 0 or $q/2$, lies between them. The usual cure is to send a *hint bit* for every coordinate, as in [Peikert's](https://eprint.iacr.org/2014/070) reconciliation. [Wang et al.](https://eprint.iacr.org/2025/1000) combine that with a shared header, and reach many recipients at about 33 bytes each. With a large modulus, though, few coordinates come anywhere near a boundary, and the hint bits for the others can be left out.

### Hint bits only near a boundary

Take $q=1024$, and suppose that the mixer's coordinate $v$ and the owner's coordinate $w$ differ by at most 4. An owner with $w=300$ knows that $v$ is below 512, and needs no help. An owner with $w=510$ has to ask whether $v$ lies just below the boundary or just above it.

The mixer does not know $w$, so it posts the answer whenever $v$ is within 8 of a boundary. That covers every case in which the owner asks, and it happens for only 17 of every 512 values. The answer does not say which boundary is meant: $v=2$ and $v=514$ get the same hint bit, and their top bits differ.

The hint bits go into a *retrieval table*, which stores them without their positions at little more than one bit each. It returns junk at any other position, where the owner never looks. So that nobody can plant keys that land near boundaries, both sides add a public *offset*, hashed from the header and the key's name. [Gajland et al.](https://eprint.iacr.org/2023/271) use such an offset in the key exchange Swoosh. At our parameters for $2^{32}$ keys, the table costs under 0.002 bit per key.

Having few hint bits also helps the proof. One $R$ meets every key on the list, and the attacker may own most of them. For its own keys the attacker knows $w$, so whatever it learns about $v$ tells it about $v-w$, a linear function of the mixer's secrets. The mixer masks this with extra noise, whose width grows as the square root of the number of leaks. But far from a boundary nothing leaks, since the attacker could have predicted the top bit. So the noise has to cover only about $2^{15}$ keys for each row of the header, out of $2^{32}$.

The price is a large modulus. To keep all but $Q$ of $M$ keys away from the boundaries in each row, $q$ grows roughly in proportion to $ME/\sqrt{Q}$. Lemma 7 gives the exact condition, along with a second one that makes keys binding.

## What it gives

An *entry* on the list is a name and a public key that carries a *payload*, such as a note commitment. Setup fixes a *horizon* $E$, the most hops that an entry can pass through. Whoever adds an entry or makes a hop proves in zero knowledge that it is well formed. Our proofs cover classical attackers in the random-oracle model. They assume LWE, the properties of hashes listed in Section A, and a proof system with straight-line extraction, used without recursion.

- **Entries are safe from everyone** (Theorems 1 to 3). Whatever payers and mixers do, an entry keeps the payload with which it was issued. After any accepted hop, its owner can compute its new name and secret key.
- **One honest hop unlinks** (Theorem 4 and Corollary 5). The entries of honest, uncompromised owners leave an honest hop looking uniform, even if every other hop is malicious.
- **Commitments and elections follow** (Corollaries 7 and 8). We get a batch variant of rerandomizable commitments, in which owners read the *trail* of past broadcasts. We also get *single secret leader election*, in which a group picks one member at random, and only that member knows until they speak up. It holds for static corruptions, given unbiasable public randomness that nobody knows before the list is final, signatures, available data and an honest hop.
- **Deleting spent notes by name is sound** on one chain, if spending pauses until each hop is activated or discarded for good, and new names are remembered until their labels expire (Proposition 9). Heavy rewriting is unavoidable in the model of Section I, where each note has one public string and a spend reliably deletes that string alone. To restore privacy after malicious mixers while the owners are idle, a scheme in that model must rewrite a constant fraction of the strings of the notes that it protects (Theorem 10).

## What it costs

We [compute](../../code/delivery/broadcast-key-shift/sizes.py) these sizes for a statistical parameter of 128. Their LWE problems have block size 624 to 627 by the core-SVP estimate, against 624 for ML-DSA-65, with no allowance for the losses of our reductions (Section J).

| Entries $M$ | Horizon $E$ | $\log_2 q$ | One entry | Header and table, per hop |
| --- | --- | --- | --- | --- |
| $2^{20}$ | $2^{14}$ | 43 | 13.2 kB | 4.4 MB |
| $2^{32}$ | 256 | 49 | 17.3 kB | 5.6 MB |
| $2^{32}$ | $2^{14}$ | 55 | 21.8 kB | 6.9 MB |

The lattice work is cheap. In [a program that makes and follows hops](../../code/delivery/broadcast-key-shift/hop.c), without their proofs, an owner [takes](../../code/delivery/broadcast-key-shift/hop_time.out) 0.9–1.5 ms to hash a broadcast and 0.3–0.5 ms to follow a key through it. A mixer takes 0.3–0.4 ms per entry. The heavy part is the mixer's proof. From a count of its hash calls alone, [we estimate](../../code/delivery/broadcast-key-shift/costs.py) 12 core-hours for $2^{20}$ entries, and 7 to 9 core-years for $2^{32}$.

Every hop also republishes the list, and validators hash all of it. In an election among $2^{20}$ parties that is 14 GB per hop, and a party who restores from a seed after $2^{14}$ hops reads 72 GB of trail.

Now take a ledger at 100 transactions per second, and assume that a note lives for 30 *epochs* on average, an epoch being 4,096 blocks or 3.6 days. Validators hold two lists, a hop's input and its output, which [we estimate](../../code/delivery/broadcast-key-shift/costs.out) at 58–69 TB. Keeping two epochs of nullifiers and note commitments takes [an estimated 18 GB](../sets/healing-exposed-nullifiers.md), at 0.3 kB per transaction. Even an archive that keeps 64 bytes for every note ever made would be smaller than our scheme for more than 150 years (Section J).

## Where it stops

We have no way to carry entries past the horizon, and malicious mixers can use it up. The broadcast is short only for lists of about the length that the modulus was chosen for, or shorter, since at a fixed modulus the table grows as $M^2$.

Whoever learns an entry's secret key can follow that entry forever, and a newly issued entry may show its payload to anyone who holds the owner's address. Privacy rests on the soundness of the proofs, because malformed entries could probe the mixer's secret. An owner who looks for a name that is not on the list must not be seen doing so, so lookups have to be local or private.

The lists and the trail must stay available, and some honest hop must escape censorship. On a ledger, a wallet that restores from its seed has to try every name under which it might have been paid, which limits how many addresses and payments it can have. Sections H and I explain these limits.

## A. Notation, building blocks and assumptions

### Keys and entries

Setup fixes these parameters.

| Symbol | Meaning |
| --- | --- |
| $\lambda$ | The statistical parameter, 128 or 256. Digests have 256 or 384 bits to match |
| $q=2^{\kappa}$, $\Delta=q/2$ | The modulus, and the distance between boundaries |
| $d=256$ | The number of rows in a header |
| $`A\in\mathbb{Z}_q^{n\times n'}`$, $m=n+n'$ | A uniform public matrix for keys |
| $`A_2\in\mathbb{Z}_q^{l\times n'}`$ | A uniform public matrix for payloads |
| $n_b\le n$ | The number of rows of $A$ that a proof of opening covers |
| $E$, $\beta=E+2$ | The horizon, and the largest coordinate that a key can reach |
| $\gamma$, an integer with $`2\beta<2^{\gamma}<q`$ | The number of low bits left for noise beneath a payload |

Expanding $A$ and $A_2$ from a seed is the usual further idealization. The reductions plant their challenges in these matrices, so the expansion is an oracle that they program and that no relation calls. Relations take the matrices as constants of $(n+l)n'\kappa$ bits, or 35 to 77 MB in the sets of Section J. An attacker who picks the seed among $N$ candidates gains a factor of at most $N$ in the bounds of Theorems 1 and 4.

A string $\mathsf{par}$ names the network, these parameters and the choices made below: $\sigma_x$, $\alpha$, the rules for $Q$, $\mathsf{cap}$ and $\mathsf{len}$, Build, Look, the mode, $\Psi$ and $\Phi$. Every hash and every call of the keyed function $F$ absorbs $\mathsf{par}$, though the notation omits it.

From here on a *key* is the secret, an integer vector $x=(s,f,g)\in\mathbb{Z}^{n'}\times\mathbb{Z}^n\times\mathbb{Z}^l$. Its public key is

```math
K(x)=(As+f,\;A_2s+g)\bmod q,
```

which is additive in $x$. The *norm* of a key is $`\Vert x\Vert_{\infty}`$, and $\mathcal{K}$ is the set of *ternary* keys, those with coordinates in $`\{-1,0,1\}`$.

An entry is a triple $(a,p,b)$ of a name $a$ and vectors $`p\in\mathbb{Z}_q^n`$ and $`b\in\mathbb{Z}_q^l`$. A payload $`\mu\in\mathbb{Z}_{q/2^{\gamma}}^l`$ rides in the high bits of $b$: the key $x$ *opens* the entry to $\mu$ if $(p,b)=K(x)+(0,2^{\gamma}\mu)$. It *partly opens* the entry if this holds for $b$ and the first $n_b$ rows of $p$.

A name is a tag bit and a digest. The tag separates *birth names* $`\mathcal{N}_0`$, which entries get when they are issued, from *pool names* $`\mathcal{N}_1`$, which they get in hops. A *list* is a set of entries with distinct names, sorted by name.

### Rounding and Gaussians

The boundaries are the multiples of $\Delta$. For an integer $v$:

- $\mathrm{top}(v)=\lfloor v/\Delta\rfloor\bmod 2$ is the top bit.
- $\mathrm{dist}(v)$ is the distance to the nearest boundary.
- $\mathrm{rnd}(v)=\lfloor(2v+\Delta)/(2\Delta)\rfloor$ says which multiple of $\Delta$ that is.
- $\mathrm{bit}(v)$ is the hint bit. It is 1 if $v$ lies below that boundary, meaning $v\bmod\Delta\ge\Delta/2$, and 0 otherwise.

Since $q=2\Delta$, the functions dist, top, bit and $\mathrm{rnd}\bmod 2$ depend only on $v\bmod q$.

Let $`\psi_{\sigma}(x)=\exp(-\Vert x\Vert^2/2\sigma^2)`$. The discrete Gaussian $`D_{c,\sigma}`$ on $\mathbb{Z}$ has mass proportional to $`\psi_{\sigma}(x-c)`$, and $`D_{\sigma}=D_{0,\sigma}`$. We treat sampling as exact, and Section J gives the cost of an inexact sampler.

### Hashes and the table

- $`X_{ad}`$, $X_0$ and $X_1$ are one fixed extendable-output function under three domains. Each returns a pair. The first part is a digest, a birth name or a pool name respectively, and the second is a ternary key.
- $F$ is a keyed function, with separate domains for its uses.
- $\mathsf{rt}(\mathsf{ctx},S)$, the *root* of a list $S$, hashes a context string with the whole list: its length, all names and all $n+l$ rows.
- $\mathsf{lf}$ is a hash that makes the leaves of a Merkle tree $\mathsf{mt}$. A tag bit separates its outputs from those of the tree's node hash.
- $H$ is a random oracle, and is only ever called outside proofs.

The retrieval table is a pair of algorithms. $\mathsf{Build}(k,Z)$ is deterministic, and takes a hash key $k$ and a set $Z$ of triples $(a,i,\text{bit})$. It either fails or returns a table $\mathsf{T}$ such that $\mathsf{Look}(k,\mathsf{T},a,i)$ is the stored bit for every triple in $Z$. Look returns some bit on every input. Section B fixes a number $\mathsf{cap}$ of triples and a length $\mathsf{len}$. We write $p_T$ for a bound on the probability, over a uniform $k$, that Build fails or exceeds $\mathsf{len}$ on a given set of at most $\mathsf{cap}$ triples.

### Assumptions

Each symbol bounds the advantage of any adversary whose size is that of the whole game, plus $O(dQm)$ Gaussian samples.

- $`\varepsilon_{CR}`$ (collision resistance): finding a collision in the first output of $`X_{ad}`$, $X_0$ or $X_1$, or in $\mathsf{rt}$, $\mathsf{lf}$, the node hash of $\mathsf{mt}$, or $H$.
- $\varepsilon_F$ (pseudorandomness): telling $F(k;\cdot)$, for a uniform key $k$ of at least 256 bits, from a random function. Seeds are such keys. The bounds pay this term once for each wallet's seed, so seeds of 128 bits would leave 96 for $2^{32}$ wallets.
- $\varepsilon_X$ (pseudorandomness): telling $`X_{ad}(k',pk)`$ from uniform, for uniform $`k'\in\{0,1\}^{256}`$ and one chosen $pk$.
- $`\varepsilon_{tcr}`$ (tweakable correlation robustness): telling the oracle $(\mathsf{tw},z)\mapsto X_1(\mathsf{tw},z\oplus\theta)$, for uniform $`\theta\in\{0,1\}^d`$, from a random function into $`\mathcal{N}_1\times\mathcal{K}`$, with at most $M$ queries on distinct tweaks. This is Definition 3 of [Guo, Katz, Wang and Yu](https://eprint.iacr.org/2019/074), with a longer tweak and output. We need it because the entries of one address have related keys, and hence related top bits.
- $\varepsilon_t$ (ternary LWE, for keys and shifts): telling $(A,A_2,K(x))$, for uniform $x\in\mathcal{K}$, from uniform. The dimension is $n'$, with $n+l$ samples. [Baum et al.](https://eprint.iacr.org/2016/997) (Definition 2) and [Esgin et al.](https://eprint.iacr.org/2019/1287) (Definition 2.2) state module versions. We assume it directly, without a worst-case reduction.
- $\varepsilon_s$ (Gaussian LWE, for headers): telling $`(\bar{A},\;r\bar{A}+\bar{e})`$ from uniform, for uniform $`\bar{A}\in\mathbb{Z}_q^{n\times(n'+1)}`$ and $`(r,\bar{e})\gets D_{\sigma}^{m+1}`$. Here $\sigma=\sigma_x/2$ is half the width $\sigma_x$ that mixers use. The dimension is $n$, with $n'+1$ samples.

Both LWE problems are unstructured. Section H says what Module-LWE would need. The terms $\varepsilon_X$ and $`\varepsilon_{tcr}`$ compare with exactly uniform ternary keys, and Section J gives the cost for a circuit that reads a fixed number of bytes.

The last assumption is a perfectly complete non-interactive proof system $\Pi$, with a simulator and a *straight-line* extractor, one that does not rewind the prover. A distinguisher has two oracles: Prove, which takes a statement and a witness in the relation, and Verify. In *world 0* they run the prover, with fresh randomness, and the verifier. In *world 1*, Prove runs the simulator on the statement alone. Verify runs the verifier, and if that accepts a statement never given to Prove, it runs the extractor. If the result is not a witness, the experiment halts with output 0. If $\Pi$ uses a random oracle, that oracle is independent of $H$, and the distinguisher queries it too, so as to make proofs of its own. In world 1 the simulator may program it, and the extractor sees the queries. We write $`\varepsilon_{\Pi}`$ for a bound on the difference between the two worlds' probabilities of output 1. Norm bounds in relations are exact, with no slack.

The instance we have in mind is the [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116) compiler, applied to an honest-verifier zero-knowledge interactive oracle proof with straight-line *state-restoration* extraction, which works even if the prover may retry earlier rounds. [Chiesa and Fenzi](https://eprint.iacr.org/2024/724) analyze this in the classical random-oracle model, and Theorem 6 of [our hiding proof system](../zero-knowledge/hiding-binary-iop.md) is a related result, on extracting from an attacker who has seen simulated proofs.

No relation below contains a verifier of $\Pi$ or an oracle query, since $X$, $F$, $\mathsf{rt}$, $\mathsf{lf}$, $\mathsf{mt}$ and Look are circuits. So the impossibility result of [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728), on succinct proofs about computations that query the oracle, does not apply. In return, validators check every proof themselves. Aggregating the proofs by recursion would be a heuristic step outside our theorems.

In place of fresh randomness, an implementation gives the prover $F(k;\mathsf{build},\text{statement},\text{witness})$, where $k$ is a fresh key and the string $\mathsf{build}$ names the code of the sampler and prover. If $k$ is ever replayed, equal inputs return the same proof and other inputs get independent randomness. This costs one $\varepsilon_F$ per key. The games below give honest provers fresh randomness, so their bounds do not include it.

## B. Construction

### Addresses and new entries

An address is a public key, together with a secret that the owner shares with payers. A payer makes an entry by shifting that public key and adding the payload. The shift and the birth name are hashed from the shared secret and a *label*, so an owner who knows the label can compute both.

**Gen**$`(\mathsf{seed},i,pk)`$ takes an index string $i$ and any string $pk$, such as an authorization key. Set $`(k',k_{ad})=F(\mathsf{seed};i,pk)`$, $`(ad,x_{ad})=X_{ad}(k',pk)`$ and $`P=K(x_{ad})`$. The address is $`(ad,P,k_{ad})`$.

Every entry must be proved to have a short key, and a payer does not know the payee's. So setup fixes one of two modes. In *own-key mode*, owners issue their own entries. In *registry mode*, a payer can issue to an offline owner who once posted the leaf $\mathsf{lf}(ad,P)$ with a proof for the relation $`\mathcal{R}_{reg}`$. Its statement is the leaf, and its witness is a pair $(k',pk)$ that gives $(ad,P)$ as in Gen. A registry root is $\mathsf{mt}$ of a sequence of accepted leaves.

**Iss**$`(\text{address},\ell,\mu,\mathsf{st},\omega)`$ issues an entry with label $\ell$ and payload $\mu$. Set $`(a,\delta_0)=X_0(k_{ad},ad,\ell)`$ and $(p,b)=P+K(\delta_0)+(0,2^{\gamma}\mu)$, and prove $`\mathcal{R}_{iss}`$.

The statement of $`\mathcal{R}_{iss}`$ is the entry, a public string $\mathsf{st}$ and, in registry mode, a registry root. The witness is $`(k_{ad},ad,P,\ell,\mu,\omega)`$ and *evidence* for the address. In own-key mode the evidence is a pair $(k',pk)$ that gives $(ad,P)$, and in registry mode it is a Merkle path for $\mathsf{lf}(ad,P)$. The relation checks the evidence, the name, all $n+l$ rows and a predicate $\Psi(\mathsf{st},\mu,ad,\ell,\omega)$ that the application chooses.

### The bounds of a hop

Mixer and owner need a common bound $B$ on the gap between their values. Fix a width $\sigma_x>1$ for the mixer's secrets and a factor $\alpha>1$. The secret of a header row has Euclidean length at most $b_r=\alpha\sigma_x\sqrt{m}$, and an owner's $(s,f)$ has length at most $B_w=\beta\sqrt{m}$, so together they contribute at most $b_rB_w$. The rest of the gap is the masking noise. To cover $Q\ge 1$ leaks per row, it has width $\sigma_y$ and is cut off at $B_y$:

```math
\sigma_y=\sigma_xB_w\sqrt{Q+1},\qquad\tau=\sqrt{2\ln(2^{\lambda+1}dQ)},\qquad B_y=\lceil\tau\sigma_y\rceil,\qquad B=B_y+\lceil b_rB_w\rceil.
```

Three zones then surround each boundary. The owner asks for a hint bit within $B$, the mixer posts one within $2B$, and the proof of privacy counts a leak within $3B$. A uniform value lands in that widest zone with probability $\eta=\min(1,(6B+1)/\Delta)$.

More masking noise widens the zones, and wider zones mean more leaks, so $Q$ has to cover the leaks that it causes. Put $\Lambda=(\lambda+8)\ln 2$ and $\mathrm{bn}(\xi)=\xi+\sqrt{2\Lambda\xi}+\Lambda$, which is a safe bound on a count of independent events with mean $\xi$ (Lemma 2). For a list of $M$ entries, take the least integer $Q\ge 1$ with

```math
Q\ge\min(M,\mathrm{bn}(\eta M)).
```

The table is sized for $\mathsf{cap}=\mathrm{bn}(dM(4B+1)/\Delta)$ triples, and $\mathsf{len}$ is the length allowed for that many. All of these are public functions of $M$. A hop on $M$ entries is valid only if $`4B<\Delta`$.

### Making a hop

**Hop**$`(\mathsf{seed}_m,\mathsf{ctx},S)`$ takes a fresh random seed, a context string and a list.

1. Output $\bot$ if $S$ is not a list or $4B\ge\Delta$. Recompute $\varrho=\mathsf{rt}(\mathsf{ctx},S)$ from the whole list. The randomness for steps 2 and 3 is $`F(\mathsf{seed}_m;\mathsf{build},\varrho)`$, so a seed that is replayed on another list gives unrelated secrets.
2. For $i=1,\ldots,d$, draw $`(r_i,e_i)\gets D_{\sigma_x}^n\times D_{\sigma_x}^{n'}`$ conditioned on $\Vert(r_i,e_i)\Vert_2\le b_r$, and set the header row $U_i=r_iA+e_i$. Set $hd=H(\varrho,U)$.
3. For each entry $(a,p,b)$, compute the offset $`c=F(hd;0,a)\in\mathbb{Z}_q^d`$. For each row, draw $`y_i\gets D_{\sigma_y}`$ conditioned on $|y_i|\le B_y$, and set $v_i=\langle r_i,p\rangle+y_i+c_i$. The pair $(a,i)$ is *listed* if $\mathrm{dist}(v_i)\le 2B$. Set $(a',\delta)=X_1((hd,a),\mathrm{top}(v))$ and $(p',b')=(p,b)+K(\delta)$. We call $(a',p',b')$ the *image* of the entry.
4. Let $`\mathsf{T}=\mathsf{Build}(F(hd;1),\{(a,i,\mathrm{bit}(v_i)):(a,i)\text{ listed}\})`$. Output $\bot$ if Build fails, if $\mathsf{T}$ is longer than $\mathsf{len}$, or if two new names agree.
5. Let $S'$ be the sorted list of images, and $\varrho'=\mathsf{rt}(\mathsf{ctx},S')$. Prove $`\mathcal{R}_{hop}`$ with fresh randomness, derived as in Section A. Post the proof, the list $S'$ and the *item* $J=(\mathsf{ctx},\varrho,\varrho',M,U,hd,\mathsf{T})$, which is the broadcast that owners read. Erase the seed.

The statement of $`\mathcal{R}_{hop}`$ is $J$. Outside the circuit, the verifier checks that $hd=H(\varrho,U)$, $`4B<\Delta`$ and $|\mathsf{T}|\le\mathsf{len}$. A validator who applies $J$ also hashes both lists, and checks that their roots are $\varrho$ and $\varrho'$. The witness is $S$, $S'$, the rows $(r_i,e_i)$ and all the $y_i$. The relation checks:

- both roots, both lengths and strict sorting;
- the bounds $b_r$ and $B_y$, and the equations of steps 2 and 3, except the one for $hd$;
- that Look returns $\mathrm{bit}(v_i)$ on every listed pair;
- that $S'$ is the set of images.

A witness thus defines an input list $I_J$, and a bijection $\pi_J:a\mapsto a'$ from its names to those of $S'$.

### Following and opening

A *candidate* is an address and a label, under which an entry may or may not have been issued. Its owner starts from the name and key $`(a_0,x_0)=(a,x_{ad}+\delta_0)`$, with $(a,\delta_0)$ as in Iss, and *follows* it through the items one at a time. No list is needed until the end, when the owner looks up the name that they have reached.

**Fol**$`((a,x),J)`$ is run only on accepted items, with $U$ and $\mathsf{T}$ read whole. Let $c=F(hd;0,a)$ and $w_i=\langle U_i,s\rangle+c_i$. Recover the top bits as

```math
t_i=\begin{cases}\mathrm{top}(w_i)&\text{if }\mathrm{dist}(w_i)>B,\\ \mathrm{rnd}(w_i)-\mathsf{Look}(F(hd;1),\mathsf{T},a,i)\bmod 2&\text{otherwise.}\end{cases}
```

Set $(a',\delta)=X_1((hd,a),t)$ and return $(a',x+\delta)$.

**Acc**$`(x,\text{entry})`$ returns $\mu$ if $x$ has norm at most $\beta$ and opens the entry to $\mu$, and rejects otherwise. The key and the entry determine $\mu$.

**Open** proves ownership of an entry. It is a zero-knowledge proof, since a key must never be shown in the clear (Section H). The statement of its relation $`\mathcal{R}_{op}`$ is $a$, $b$, the first $n_b$ rows of $p$, and a string $\mathsf{st}$. The witness is a partial opening of norm at most $\beta$ to some $\mu$, and an $\omega$ with $\Phi(\mathsf{st},\mu,\omega)=1$, for a predicate $\Phi$ that the application chooses.

## C. Histories and games

### Histories

An attacker may fork the chain, drop entries and merge lists, so we reason about every list that it can build. A *history* is a growing set of *nodes*, each with a list and a *depth*, which counts hops. There are five ways to make a node:

- Take the empty list, at depth 0.
- Add to a node an entry with an accepted issue proof and a new name, keeping the depth. In registry mode, the root in its statement must be a registry root.
- Take a subset of a node, keeping the depth.
- Take the union of two nodes with disjoint names, at the larger depth.
- Apply an accepted item $J$ to a node $N$ of depth below $E$ with $\mathsf{rt}(\mathsf{ctx},N)=\varrho$. The new node holds a submitted list of root $\varrho'$, and its depth is one more.

A *path* is any sequence of items, each already applied to some node. Lists are submitted in the clear. For safety this loses nothing, since a withheld list is still in the witness.

Let $h$ count the honest addresses, and $q_H$ all oracle queries and submissions. A history is *witnessed* if every accepted statement has a stored witness, the first one stored being kept. In world 1 of $\Pi$, every history is witnessed. A history is *collision-free* if two conditions hold. No collision of the kinds under $`\varepsilon_{CR}`$ occurs among the inputs in submitted data, witnesses and honest computations. And each honest $k'$ differs from the other honest ones, and from every $k'$ in a witness stored before it was made.

So a publicly testable event that is impossible in witnessed, collision-free histories has probability at most $`\varepsilon_{\Pi}+\varepsilon_{CR}`$. An argument that uses the condition on $k'$ adds $h\varepsilon_F+hq_H2^{-256}$.

### Records

The reductions will not know every honest key, but they do know how each entry was put together. Apart from its payload, an entry is the public key of a known short vector, plus at most one honest public key. A *record* keeps track of this.

Let the honest addresses be $`(ad_j,P_j,k_{ad,j})`$ with keys $x_j$, for $1\le j\le h$, and put $P_0=0$. Each entry of each node gets a record $(\mathsf{ty},z,\mu)$, whose first part is its *type*. At an issue whose witness has $(ad,P)=(ad_j,P_j)$, the record is $(j,\delta_0,\mu)$. At any other issue it is $(0,\tilde{x}+\delta_0,\mu)$, where the key $\tilde{x}$ comes from the evidence $(k',pk)$, or in registry mode from the stored witness of the leaf. Subsets and unions copy records, and a hop adds $\delta$ to $z$.

**Records lemma.** Suppose that no collision of $\mathsf{rt}$, $\mathsf{lf}$ or $\mathsf{mt}$ occurs, and that the $ad_j$ are distinct. Suppose that every accepted statement either has a witness or was made by an honest registration, issue or hop, whose equations $(p,b)=P_j+K(\delta_0)+(0,2^{\gamma}\mu)$ and $(p',b')=(p,b)+K(\delta)$ hold with ternary shifts. Then records are defined, and every entry in a node of depth $e$ satisfies

```math
(p,b)=P_{\mathsf{ty}}+K(z)+(0,2^{\gamma}\mu),
```

with $`\Vert z\Vert_{\infty}\le e+2`$ for type 0 and $`\Vert z\Vert_{\infty}\le e+1`$ otherwise. This holds whatever the $P_j$ are.

*Proof.* Induct on nodes. Take an issue whose $(ad,P)$ is not an honest pair. In own-key mode the evidence gives $P=K(\tilde{x})$ with $\tilde{x}$ ternary. In registry mode the path starts at a registry root. As the node hash has no collision, it follows that tree, and by the tag bits it ends at one of its leaves, which are accepted ones. That leaf is not an honest one, as $\mathsf{lf}$ has no collision. So it has a witness, whose pair hashes to the leaf and hence equals $(ad,P)$. Thus $z$ starts with norm at most 2 for type 0, and at most 1 for the other types.

When a hop is applied to $N$, the lists of $N$ and of the new node equal those of the witness, as $\mathsf{rt}$ has no collision. The equation carries over because $K$ is additive, and the norm grows by at most 1 because $\delta$ is ternary. Subsets and unions do not lower the depth. ∎

### The real game

In **game Real**, the adversary $\mathcal{B}$ gets $A$, $A_2$, the oracle $H$ and the oracles of $\Pi$. It builds the history, drives the honest parties through the calls below, and ends by outputting a bit.

- New$`(w,i,pk)`$ runs Gen with the seed of wallet $w$. It returns the address, with its leaf and proof in registry mode, so the adversary knows all that a payer knows. There are at most $h$ distinct calls.
- Reveal$`(j)`$ returns $`k'_j`$, which gives away the key of address $j$.
- Issue$`(j,\ell,\mu,\mathsf{st},\omega)`$ returns the honest entry and proof, provided that $\Psi$ holds and, in registry mode, that the supplied root and path are valid.
- Mix$`(\mathsf{ctx},S)`$ runs Hop with one fixed $`\mathsf{seed}_m`$ and build, on any input, whether or not it is the list of a node, any number of times. This models a mixer that is cloned, rolled back or shown a false chain.
- Chal$`(\mathsf{ctx},N^{*},\mathcal{P},C)`$ makes the honest hop under attack, and is called once. Here $`N^{*}`$ is a node of depth below $E$ whose root $`\varrho^{*}`$ was never given to Mix, $\mathcal{P}$ is a set of unrevealed addresses, and $C$ is a set of names. It runs Mix and applies the resulting item $`J^{*}`$ to $`N^{*}`$. If Mix returns $\bot$, so does Chal, and there is no $`J^{*}`$. Addresses in $\mathcal{P}$ cannot be revealed afterward. Later Mix calls on $`\varrho^{*}`$ return $`J^{*}`$ and its list, with a new proof.
- Name$`(j,\ell,\text{path},N)`$ follows the candidate $(j,\ell)$ along the path, reaching $(a_k,x_k)$. If $a_k$ is a name of $N$, the call is a *hit*, and returns $a_k$ and the result of Acc. Otherwise it returns only the symbol *miss*.
- Open$`(j,\ell,\text{path},N,\mathsf{st},\omega)`$ returns a proof for $`\mathcal{R}_{op}`$ if Name gives a hit with payload $\mu$ and $\Phi(\mathsf{st},\mu,\omega)=1$. Otherwise it returns $\bot$.

The adversary sees neither the name reached on a miss nor the owner's table lookups.

We may also let it run a wallet's seed under another $\mathsf{par}$, or a mixer's seed under another $\mathsf{par}$ or build, as long as those runs use the seed only through $F$. They call $F$ on disjoint inputs, so once $F$ is a random function the adversary could run them itself, and no bound changes. A wallet's keys are the same in every build, so running a build that leaks one counts as a call to Reveal.

### The ideal game

To prove privacy, we will replace an honest public key by a uniform vector. The game must then answer Name and Open without the owner's key. It can, because the mixers' witnesses say where every entry went.

**Track**$`(j,\ell,J_1\ldots J_k,N)`$ sets $a_0$ to the name that $`X_0(k_{ad,j},ad_j,\ell)`$ outputs. For $i=1,\ldots,k$, it returns miss if $`a_{i-1}`$ is not a name of $`I_{J_i}`$, and otherwise sets $`a_i=\pi_{J_i}(a_{i-1})`$. It returns miss if $a_k$ is not a name of $N$. Otherwise it returns $a_k$ and the payload recorded under $a_0$ in the first node to which $J_1$ was applied (in $N$, if $k=0$). It never uses $x_j$.

**Game $G_2$** is Real with these changes. The functions $F(\mathsf{seed};\cdot)$ of the wallets and the mixer are random functions, $\Pi$ is in world 1, and Name and Open use Track. The game also halts with output 0 on any of five rare events:

- (a) An extraction fails.
- (b) $\mathsf{rt}$, $\mathsf{lf}$ or $\mathsf{mt}$ has a collision among the inputs that the game has seen.
- (c) $H$ was queried at $`(\varrho^{*},U^{*})`$ before Chal computed $`U^{*}`$.
- (d) A new $ad_j$ equals an earlier one, or the value $ad$ of a witness stored earlier.
- (e) After Chal, Track for address $j$ holds a name of $`N^{*}`$ whose record in $`N^{*}`$ has a type other than $j$. This is tested just before Track first uses $`J^{*}`$, or at its end if $`N=N^{*}`$ and the path does not contain $`J^{*}`$.

**Game Ideal** is $G_2$ with one more change. Let $C^{\circ}$ be the entries of $`N^{*}`$ with name in $C$ and type in $\mathcal{P}$, and let $\nu$ bound $|C^{\circ}|$. In Chal, their images $(a',p',b')$ are independent uniform elements of $`\mathcal{N}_1\times\mathbb{Z}_q^{n+l}`$, with empty records. Such an image carries no trace of the entry that it came from. In place of a witness for $`J^{*}`$, the game stores the list of $`N^{*}`$ as $`I_{J^{*}}`$, and the map from each name to the name of its image as $`\pi_{J^{*}}`$.

## D. Tools

The first two lemmas are standard estimates, with the constants that we need. Write SD for statistical distance, and let $`\zeta(u)=2\sum_{j\ge 1}\exp(-2\pi^2uj^2)`$. This bounds how much a Gaussian of variance $u$, summed over the integers, depends on its center.

**Lemma 1 (Gaussian facts).**

- (i) If $\Sigma$ is positive definite of size $k$ with least eigenvalue at least $\alpha_0$, then $`\sum_{y\in\mathbb{Z}^k}\exp(-(y-c)^{\top}\Sigma^{-1}(y-c)/2)=C_{\Sigma}(1+\vartheta_c)`$, where $`C_{\Sigma}`$ does not depend on $c$ and $|\vartheta_c|\le(1+\zeta(\alpha_0))^k-1$.
- (ii) $\Pr[|x|>\tau\sigma]\le 2e^{-\tau^2/2}$ for $`x\gets D_{\sigma}`$.
- (iii) $\Pr[\Vert x\Vert_2>\alpha\sigma\sqrt{m}]\le(\alpha e^{(1-\alpha^2)/2})^m$ for $`x\gets D_{\sigma}^m`$ and $\alpha>1$.
- (iv) If a distribution $P$ has mass proportional to $D(v)(1+\vartheta_v)$, for a distribution $D$ and $|\vartheta_v|\le\epsilon$, then $\mathrm{SD}(P,D)\le 2\epsilon$.

*Proof.* (i) Poisson summation turns the sum into $`(2\pi)^{k/2}\det(\Sigma)^{1/2}\sum_{w\in\mathbb{Z}^k}e^{-2\pi^2w^{\top}\Sigma w}\cos(2\pi\langle w,c\rangle)`$. The term $w=0$ is 1, and the others sum in absolute value to at most $`\sum_{w\ne 0}e^{-2\pi^2\alpha_0\Vert w\Vert^2}=(1+\zeta(\alpha_0))^k-1`$. For $k=1$ the same formula shows that $`\psi_{\sigma}(\mathbb{Z}-c)\le\psi_{\sigma}(\mathbb{Z})`$ and $`\psi_{\alpha\sigma}(\mathbb{Z})\le\alpha\psi_{\sigma}(\mathbb{Z})`$.

(ii) Completing the square, $`\mathbb{E}\,e^{ux}=e^{u^2\sigma^2/2}\psi_{\sigma}(\mathbb{Z}-u\sigma^2)/\psi_{\sigma}(\mathbb{Z})\le e^{u^2\sigma^2/2}`$. Apply Markov's inequality with $u=\pm\tau/\sigma$.

(iii) For each coordinate, $`\mathbb{E}\exp((1-\alpha^{-2})x^2/2\sigma^2)=\psi_{\alpha\sigma}(\mathbb{Z})/\psi_{\sigma}(\mathbb{Z})\le\alpha`$. Markov's inequality at $\Vert x\Vert^2=\alpha^2\sigma^2m$ gives $\alpha^me^{-(\alpha^2-1)m/2}$.

(iv) The normalizing sum is at most $1+\epsilon$, so $P\ge D(1-\epsilon)/(1+\epsilon)$, and $\mathrm{SD}\le 1-(1-\epsilon)/(1+\epsilon)\le 2\epsilon$. ∎

**Lemma 2 (binomial tail).** A sum of independent bits whose mean is at most $\xi$ exceeds $\mathrm{bn}(\xi)$ with probability at most $e^{-\Lambda}$.

*Proof.* By Bernstein's inequality, the sum exceeds its mean $\xi_0\le\xi$ by $u$ with probability at most $\exp(-u^2/(2\xi_0+2u/3))$. This is at most $e^{-\Lambda}$ once $u\ge\Lambda/3+\sqrt{\Lambda^2/9+2\Lambda\xi_0}$, and $u=\sqrt{2\Lambda\xi}+\Lambda$ is larger. ∎

The next lemma says that a header row survives its leaks. Each leak is a *hint*: a noisy inner product of the row's secret with a short vector that the attacker chooses. We reduce to LWE by the method of [Kim, Lee, Seo and Song](https://eprint.iacr.org/2023/623), which [Hwang et al.](https://eprint.iacr.org/2026/1585) extend to adaptively chosen hints. All $Q$ hints can be answered from $Q$ very noisy copies of the secret. Those copies only halve the secret's variance, and what remains leaves room to plant an LWE challenge.

**Lemma 3 (adaptive hints).** A distinguisher gets a uniform $`\bar{A}\in\mathbb{Z}_q^{n\times(n'+1)}`$ and then picks $Q\ge 1$. The challenger draws $`\chi=(r,\bar{e})\gets D_{\sigma_x}^{m+1}`$, and gives it either $r\bar{A}+\bar{e}$ (real) or a uniform vector (random). The distinguisher then adaptively asks up to $Q$ vectors $\phi\in\mathbb{Z}^{m+1}$ with $\Vert\phi\Vert_2\le B_w$. For each it gets $\langle\phi,\chi\rangle+y$, with a fresh $`y\gets D_{\sigma_y}`$ and $\sigma_y=\sigma_xB_w\sqrt{Q+1}$. If $`Q\le Q_{max}`$, its advantage is at most

```math
\varepsilon_s+2(m+1)\epsilon_1+4Q_{max}\epsilon_2,
```

where $\epsilon_1=\zeta(\sigma_x^2/8)$ and $\epsilon_2=(1+\zeta(\sigma_x^2/2))^{m+1}-1$.

*Proof.* *Step 1: answer from noisy copies.* Put $\sigma'=\sigma_x\sqrt{Q}$. Let the challenger draw $`z_k=\chi+y'_k`$ with $`y'_k\gets D_{\sigma'}^{m+1}`$, for $k\le Q$. It answers the $k$-th vector with $\langle\phi,z_k\rangle+f_k$, where $`f_k\gets D_{\sigma_f}`$ tops up the noise: $\sigma_f^2=\sigma_y^2-\sigma^{\prime 2}\Vert\phi\Vert^2\ge\sigma_x^2B_w^2$.

Both $\phi$ and $\chi$ are independent of $`(y'_k,f_k)`$. The mass of the total noise $`\langle\phi,y'_k\rangle+f_k`$ at $u$ is proportional to $`\sum_y\psi_{\sigma'}(y)\psi_{\sigma_f}(u-\langle\phi,y\rangle)`$. The exponent is $-1/2$ times a quadratic in $y$, with matrix $\Sigma^{-1}=I/\sigma^{\prime 2}+\phi\phi^{\top}/\sigma_f^2$ and minimum $u^2/(\sigma_f^2+\sigma^{\prime 2}\Vert\phi\Vert^2)=u^2/\sigma_y^2$. The largest eigenvalue of $\Sigma^{-1}$ is at most $1/\sigma^{\prime 2}+1/\sigma_x^2\le 2/\sigma_x^2$. So by Lemma 1(i) and (iv), each answer moves by at most $2\epsilon_2$ in statistical distance. Over the real and random cases this costs $`4Q_{max}\epsilon_2`$.

*Step 2: plant the challenge.* Fix a coordinate. Given $z_1,\ldots,z_Q$, the mass of $\chi$ at $u$ is proportional to $`\psi_{\sigma_x}(u)\prod_k\psi_{\sigma'}(z_k-u)`$. This is $`D_{c,\sigma_0}`$, with $\sigma_0^{-2}=\sigma_x^{-2}+Q\sigma^{\prime-2}=2\sigma_x^{-2}$ and $c=\sigma_0^2\sum_kz_k/\sigma^{\prime 2}$. So $\sigma_0^2=2\sigma^2$ for $\sigma=\sigma_x/2$, and we can split $\chi$ in two. Let $`\chi_1\gets D_{\sigma}`$ and $`\chi_2\gets D_{c,\sigma}`$. The mass of $\chi_1+\chi_2$ at $u$ is proportional to $`\psi_{\sigma_0}(u-c)\sum_x\psi_{\sigma/\sqrt{2}}(x-(u-c)/2)`$, so this sum is within $2\zeta(\sigma^2/2)=2\epsilon_1$ of $`D_{c,\sigma_0}`$.

The reduction gets an LWE challenge $(\bar{A},\bar{b})$ and forwards $\bar{A}$. Once $Q$ is picked, it draws its own $\chi$ and the $z_k$, and then $`\chi_2=(r_2,\bar{e}_2)`$ coordinate by coordinate. It gives out $`\bar{b}+r_2\bar{A}+\bar{e}_2`$ and answers from the $z_k$. If $\bar{b}$ is uniform, this is exactly the random case of step 1. If $\bar{b}$ has the secret $\chi_1$, the pair $(\chi_1+\chi_2,z)$ is within $2(m+1)\epsilon_1$ of $(\chi,z)$, which is the real case. ∎

The last tool is the opening example in general form. Part (a) is the owner who needs no help, part (b) is the owner who asks, and part (c) lets the top bit change while the hint bit stays the same.

**Lemma 4 (zones).** Let $`4B<\Delta`$, and let $v$ and $w$ be integers with $v\equiv w+u\pmod q$ and $|u|\le B$.

- (a) If $\mathrm{dist}(w)>B+B'$ with $B'\ge 0$, then $\mathrm{top}(v)=\mathrm{top}(w)$ and $\mathrm{dist}(v)>B'$.
- (b) If $\mathrm{dist}(w)\le B$, then $\mathrm{dist}(v)\le 2B$ and $\mathrm{top}(v)=\mathrm{rnd}(w)-\mathrm{bit}(v)\bmod 2$.
- (c) For any integer $v_0$ and bit $\theta$, adding $\Delta\theta$ to $v_0$ keeps dist and bit, and $\mathrm{top}(v_0+\Delta\theta)=\mathrm{top}(v_0)\oplus\theta$.

*Proof.* Everything depends only on residues modulo $q$, so take $v=w+u$. (a) Both neighboring boundaries are more than $B+B'$ from $w$, so $v$ lies between the same two, and more than $B'$ from each. (b) As $`B<\Delta/4`$, the index $j=\mathrm{rnd}(w)$ satisfies $|w-j\Delta|\le B$, so $`|v-j\Delta|\le 2B<\Delta/2`$. If $v\ge j\Delta$, then $\lfloor v/\Delta\rfloor=j$ and the hint bit is 0. Otherwise $\lfloor v/\Delta\rfloor=j-1$ and $v\bmod\Delta>\Delta/2$, so the hint bit is 1. (c) The residue modulo $\Delta$ is unchanged, and the quotient grows by $\theta$. ∎

## E. Safety against all parties

A malicious party might try to change an entry's payload, to make its owner lose track of it, or to leave a bogus entry under the name that the owner will look up. One theorem rules out each, and none needs LWE to be hard.

**Theorem 1 (binding).** (a) In a witnessed, collision-free history, every entry has an opening of norm at most $\beta$ to its recorded payload, which is the payload of the issue that it descends from. (b) Except with probability

```math
\delta_A=\sum_{0\le i<\gamma}(4\beta/2^i+1)^{n_b+n'}(2^i/q)^{n_b}
```

over $A$, any two partial openings of one entry, both of norm at most $\beta$, have the same $s$ and the same payload. So in such a history, for such an $A$, every accepted Open of an entry extracts to the issued payload.

*Proof.* (a) By the records lemma the opening is $z$ or $x_j+z$, of norm at most $e+2\le\beta$ at depth $e\le E$. No rule changes a recorded payload.

(b) Two openings with different $s$ would differ by a short kernel vector, and we show by counting that there is none. Let $A^{\flat}$ be the first $n_b$ rows of $A$. Call $(s,f)$ *bad* if $s\ne 0$, its norm is at most $2\beta$, and $A^{\flat}s+f\equiv 0$. Write $s=2^is'$ with some coordinate of $s'$ odd. Then $2^i\le 2\beta$, so $`i<\gamma`$. An odd number is a unit modulo $q$, so each row of $A^{\flat}s'$ is uniform, and each row of $A^{\flat}s$ is independently uniform on the $q/2^i$ multiples of $2^i$. Hence a bad pair has $f$ divisible by $2^i$, and a fixed pair of that kind is bad with probability $(2^i/q)^{n_b}$. Each coordinate has at most $4\beta/2^i+1$ values, and the union bound gives $\delta_A$.

If no pair is bad, the two openings have equal $s$. Then $g-g'+2^{\gamma}(\mu-\mu')\equiv 0\pmod q$, so $2^{\gamma}$ divides $g-g'$. As $`\Vert g-g'\Vert_{\infty}\le 2\beta<2^{\gamma}`$, we have $g=g'$, and so $\mu=\mu'$ in $`\mathbb{Z}_{q/2^{\gamma}}^l`$. ∎

All the parameter sets of Section J have $\delta_A\le 2^{-256}$.

**Theorem 2 (following).** Let the accepted item $J$ have a witness, and let $x$, of norm at most $\beta$, open the entry named $a$ in $I_J$ to $\mu$. Then the bits $t$ that Fol computes equal the witness's $\mathrm{top}(v)$. So Fol returns $(\pi_J(a),x+\delta)$, and $x+\delta$ opens the image to $\mu$.

*Proof.* From $p=As+f$ and $U_i=r_iA+e_i$ we get

```math
v_i-w_i\equiv y_i+\langle r_i,f\rangle-\langle e_i,s\rangle\pmod q.
```

By Cauchy–Schwarz on $(r_i,e_i)$ and $(f,-s)$, the right side is at most $B_y+b_r\beta\sqrt{m}\le B$ in absolute value. If $\mathrm{dist}(w_i)>B$, use Lemma 4(a). Otherwise Lemma 4(b) shows that $(a,i)$ is listed. The relation then makes Look return $\mathrm{bit}(v_i)$, and Lemma 4(b) gives the top bit. ∎

Following has no failure probability. The theorem holds for any secrets and noise that a malicious mixer picks within the relation, and whoever issued the entry.

An owner also follows candidates that were never issued or have been deleted, and may be led along a false path. They then reach some name all the same. The next theorem says that if this name is on any list in the history, the entry under it is theirs.

**Theorem 3 (hits).** In a witnessed, collision-free history, let the candidate $(j,\ell)$ pass through the pairs $(a_i,x_i)$ along a path $J_1,\ldots,J_k$. If $a_k$ is a name of a node $N$, then $N$ has depth at least $k$, the entry under $a_k$ has type $j$, and Acc accepts it with $x_k$. In all cases Name equals Track. So whether a call hits or misses is a function of the history and $`k_{ad,j}`$, and gives the adversary no oracle on the key of address $j$.

*Proof.* A name is a hash of the previous name, so equal names have equal pasts. We show by induction on $k$ that, for every node $N$ of which $a_k$ is a name:

- the depth is at least $k$, the type is $j$, and $x_k$ opens the entry to its recorded payload;
- if $k\ge 1$, then $`a_{k-1}`$ is a name of $`I_{J_k}`$, $`a_k=\pi_{J_k}(a_{k-1})`$, and $`x_{k-1}`$ opens the entry under $`a_{k-1}`$ in $`I_{J_k}`$ to the same payload.

Trace the entry back through additions, subsets and unions to the rule that made it.

For $k=0$, the name's tag says that this rule is an issue. Its witness gives the name $a_0$ under $X_0$, so it has the same $`(k_{ad},ad_j,\ell)`$ and $\delta_0$. By the proof of the records lemma, its pair $(ad_j,\tilde{P})$ comes from some $(\tilde{k}',\widetilde{pk})$ with digest $ad_j$, which must be $`(k'_j,pk_j)`$. So $\tilde{P}=P_j$. By collision-freeness, address $j$ existed when this witness was stored, so the type is $j$.

For $k\ge 1$, the rule is an item $\tilde{J}$ applied to a node $\tilde{N}$, with input name $\tilde{a}$ and top bits $\tilde{t}$. Equal names under $X_1$ give $`(\widetilde{hd},\tilde{a},\tilde{t})=(hd_k,a_{k-1},t)`$, and hence the same shift. Equal $hd$ gives equal $\varrho$, so $\tilde{N}$ has the list $`I_{J_k}`$. Apply the induction hypothesis to $\tilde{N}$. Its depth is between $k-1$ and $E-1$, so $`\Vert x_{k-1}\Vert_{\infty}\le k+1\le\beta`$ and $`\Vert x_k\Vert_{\infty}\le k+2\le\beta`$. The claims on depth, type and opening follow, and Theorem 2 for $J_k$ gives $`a_k=\pi_{J_k}(a_{k-1})`$.

So on a hit, Track passes every test and returns $a_k$. Its payload is right too. The key $x_0$ opens the entry under $a_0$ in $`I_{J_1}`$ to one payload, which by the case $k=0$ is the recorded one in every node with that list, and which is carried along. Conversely, as long as Track's name equals Fol's and lies in $`I_{J_i}`$, the claim for a node with that list and Theorem 2 make the next names equal. So a hit of Track is a hit of Fol. ∎

Only the claim on types uses the condition on the values $k'$. That $x_k$ opens the entry to its issued payload follows from $\tilde{P}=P_j$ alone. So an entry keeps one payload, its owner finds its image, and a name that is found opens to the issued payload, all except with probability $`\varepsilon_{\Pi}+\varepsilon_{CR}+\delta_A`$.

An attacker might also fill the list with keys that overflow an honest mixer's table. The offsets prevent this, since they are hashed from a header that the attacker cannot predict.

**Lemma 5 (an honest mixer succeeds).** Let $p_r$ be the mass that the condition $\Vert(r_i,e_i)\Vert_2\le b_r$ cuts from a row's Gaussian, and suppose that $p_r\le 1/2$, $`b_r<q/2`$ and $n'\ge 2$. On any list with $`4B<\Delta`$, chosen before the mixer draws its seed, an honest hop outputs $\bot$ with probability at most $`2\varepsilon_F+\varepsilon_{CR}+q_H2^{-256}+e^{-\Lambda}+p_T`$.

*Proof.* Make the mixer's randomness uniform, at a cost of $\varepsilon_F$. For fixed values of $U_i$ and $r_i$, at most one $e_i$ with coordinates below $q/2$ fits. Its mass before the cut is at most $`\psi_{\sigma_x}(\mathbb{Z})^{-n'}\le 2^{-n'}`$, since $`\psi_{\sigma_x}(\mathbb{Z})\ge 1+2e^{-1/2}>2`$. So any fixed $U$ has probability at most $2^{-d(n'-1)}\le 2^{-256}$, and $hd$ is fresh except with probability $q_H2^{-256}$.

The names and the values $v_i-c_i$ are fixed without $hd$, so a distinguisher with an oracle for $F(hd;\cdot)$ can test whether the table is built within $\mathsf{len}$. For a random function the $dM$ offsets $c_i$ are independent and uniform, as names are distinct, and each pair is listed with probability $(4B+1)/\Delta$. By Lemma 2, more than $\mathsf{cap}$ pairs are listed with probability at most $e^{-\Lambda}$. The key $F(hd;1)$ is uniform and independent of the triples, so otherwise the table fails with probability at most $p_T$. Two equal new names are a collision of $X_1$, whose inputs differ in $a$. ∎

The largest term is $p_T$, which is about 1% or less for the table of Section J, at the sizes of its six sets. After a failure the mixer draws a new seed, before it has proved anything, and the lemma applies again. The bounds grow with $M$, so padding the list cannot shut out honest mixers while leaving malicious hops valid, as long as $`4B<\Delta`$ and the rule for $\mathsf{len}$ keeps $p_T$ small at every length of list. At a fixed number of bits per triple, the table of Section J fails more often as it grows, so a longer list must be allowed more bits per triple.

## F. One honest hop unlinks

Suppose first that the list holds a single entry, whose owner is honest. By LWE, the vector $p$ might as well be uniform. It is then just one more column of $A$, and the header and the mixer's values $Rp+\text{noise}$ together form LWE samples with secret $R$. So the top bits look uniform, and so do the name and the shift that are hashed from them.

The difficulty is the rest of the list, because the reduction has to make the whole hop without knowing $R$. But the records tell it how each entry was put together, so it can work from the header as an owner would. Far from a boundary, that gives the top bit. Near one, the reduction needs the mixer's exact value, and asks for a hint. We chose $Q$ to cover these cases, and Lemma 3 says that a row survives that many hints.

### The theorem

Three Gaussians are cut off along the way. Recall that $p_r$ is the mass cut from a row. Let $p_y$ be the mass cut from one $y_i$, and $p_e$ the mass of $`D_{\sigma_x}`$ beyond $\pm b_r\sqrt{m}$. Lemma 1 gives

```math
p_r\le(\alpha e^{(1-\alpha^2)/2})^m,\qquad p_y\le 2e^{-\tau^2/2},\qquad p_e\le 2e^{-\alpha^2m^2/2}.
```

Our choices of $\tau$ and $\Lambda$ make $dQp_y\le 2^{-\lambda}$ and $de^{-\Lambda}=2^{-\lambda}$ for every $M$. With $`Q_{max}`$ a bound on $Q$ for every list that the adversary can give to Chal, we collect the statistical errors in

```math
\varepsilon_{st}=2\cdot 2^{-\lambda}+d(p_r+p_e)+2d(m+1)\epsilon_1+4dQ_{max}\epsilon_2.
```

The argument above is run twice for each of the $h$ honest addresses, and each run costs

```math
\Gamma=\varepsilon_X+\varepsilon_t+\varepsilon_F+d\,\varepsilon_s+\varepsilon_{tcr}+\varepsilon_{st}.
```

**Theorem 4 (real or ideal).** Suppose, as in Lemma 5, that $p_r\le 1/2$, $`b_r<q/2`$ and $n'\ge 2$. If Ideal replaces at most $\nu$ images, the probabilities that Real and Ideal output 1 differ by at most

```math
\varepsilon(\nu)=\varepsilon_{\Pi}+\varepsilon_{CR}+(h+1)\varepsilon_F+(h+1)q_H2^{-256}+\nu\,\varepsilon_t+2h\,\Gamma.
```

*Proof.* *From Real to $G_1$.* Replace $F$ by random functions under $`\mathsf{seed}_m`$ and the at most $h$ wallet seeds, at a cost of $(h+1)\varepsilon_F$. Mix calls on different roots now have independent randomness. Every honest proof is made on a pair in its relation (for Open, Acc has checked it), so moving $\Pi$ to world 1 costs $`\varepsilon_{\Pi}`$. Call this game $G_1$. A new proof of a statement that was once proved honestly is not extracted, and the honest witness is the stored one. Later games read only part of it: $(ad,P)$, $\delta_0$ and the payload for a registration or an issue, and the lists, $\pi_J$ and the shifts for a hop.

*From $G_1$ to $G_2$.* In $G_1$ the history is witnessed. If it is also collision-free, Name equals Track by Theorem 3, so Open answers the same queries with the same simulator. Nor do rules (b), (d) and (e) fire; for (e), apply Theorem 3 to the prefix of the path and the node $`N^{*}`$. The game knows all preimages, so a collision costs $`\varepsilon_{CR}`$. Some fresh $`k'_j`$ meets an earlier value with probability at most $hq_H2^{-256}$. Rule (c) fires with probability at most $q_H2^{-256}$, as in Lemma 5.

From now on the halting rules are part of every game, and every reduction runs them, so we never bound their probabilities again. That is why $\Pi$ need only be secure when true statements are simulated, although later games simulate false ones. In all later games, the records lemma holds up to the node $`N^{*}`$ unless the game halts.

*One address at a time.* For $0\le j\le h$, let $Y_j$ be $G_2$ with the pair $(a',\delta)$ drawn uniformly from $`\mathcal{N}_1\times\mathcal{K}`$ for each entry of $C^{\circ}$ of type at most $j$. So $Y_0=G_2$.

The games $`Y_{j-1}`$ and $Y_j$ are identical unless Chal is called with $j\in\mathcal{P}$. Let $`Y_{j-1}^{\circ}`$ and $Y_j^{\circ}$ be the same games, except that they output 0 as soon as Reveal$`(j)`$ is called, or Chal is called with $j\notin\mathcal{P}$, or the game ends without Chal. This leaves the difference between the two unchanged, so we need not guess an address. Six steps will take each of them to one common game. The reductions know the keys of all other addresses. Call an entry of $`N^{*}`$ *related* if its type is $j$.

*Step 1: make the public key uniform.* Proofs are simulated and Track ignores $x_j$. So $`k'_j`$ is used only in $`X_{ad}(k'_j,pk_j)`$, and $x_j$ only in $P_j$. Make $(ad_j,x_j)$ uniform, at a cost of $\varepsilon_X$, and then make $`P_j=(p^{*},b^{*})`$ uniform, at a cost of $\varepsilon_t$.

*Step 2: compute Chal from the owners' side.* By the records lemma, each entry of $`N^{*}`$ has $`p=\chi_ap^{*}+As+f`$ with $(s,f)$ known. For a related entry, $\chi_a=1$ and $(s,f)$ has norm at most $\beta-1$. For any other, $\chi_a=0$ and the norm is at most $\beta$.

Extend each header row to the column $`p^{*}`$ by setting $`u_i=\langle r_i,p^{*}\rangle+e_i^{*}`$, where $`e_i^{*}\gets D_{\sigma_x}`$ is conditioned on $`|e_i^{*}|\le b_r\sqrt{m}`$. The stand-in for the owner's value is $`\tilde{w}_i=\langle U_i,s\rangle+c_i+\chi_au_i`$, and the mixer's value differs from it by a hint:

```math
v_i\equiv\tilde{w}_i+y_i+\langle(r_i,e_i,e_i^{*}),\phi_a\rangle,\qquad\phi_a=(f,-s,-\chi_a).
```

We have $\Vert\phi_a\Vert_2\le B_w$, since $m(\beta-1)^2+1\le m\beta^2$. The hint is at most $B$ in absolute value, since $b_r(\beta-1)\sqrt{m}+b_r\sqrt{m}=b_rB_w$. Call the pair $(a,i)$ *asked* if $`\mathrm{dist}(\tilde{w}_i)\le 3B`$. By Lemma 4(a) with $B'=2B$, any other pair is unlisted and has $`\mathrm{top}(v_i)=\mathrm{top}(\tilde{w}_i)`$. So the game can compute $v_i$ for asked pairs only, with no change in the adversary's view.

*Step 3: bound the number of hints.* Halt with output 0 if a row has more than $Q$ asked pairs. If rule (c) did not fire, $hd$ is a fresh uniform key. The names and the values $`\tilde{w}_i-c_i`$ are fixed without it, so a distinguisher with an oracle for $F(hd;\cdot)$ can test the event and stop. For a random function, each pair is asked independently with probability at most $\eta$. By Lemma 2 and the choice of $Q$, the step costs $\varepsilon_F+de^{-\Lambda}$.

*Step 4: restore the tails.* Remove the conditioning from the $d$ rows, the $d$ values $`e_i^{*}`$ and the at most $dQ$ values $y_i$ of asked pairs. This costs $d(p_r+p_e+Qp_y)$. The other $y_i$ are unused.

*Step 5: make the header uniform.* Row by row, replace $`(U_i,u_i)=r_i[A\mid p^{*}]+(e_i,e_i^{*})`$ by a uniform vector, while asked pairs go on using $`(r_i,e_i,e_i^{*})`$. The reduction to Lemma 3 receives $`[A\mid p^{*}]`$ at the start and draws $A_2$ and $`b^{*}`$. It announces $Q$ when Chal fixes $M$, makes the other rows itself, and computes $hd$ and the offsets. Then it asks $\phi_a$ for the at most $Q$ asked pairs of row $i$. That row's secret has no other use, since later Mix calls on $`\varrho^{*}`$ copy $`J^{*}`$. The step costs $`d(\varepsilon_s+2(m+1)\epsilon_1+4Q_{max}\epsilon_2)`$.

*Step 6: make names and shifts uniform.* Split off the top bits by writing $u_i=\Delta\theta_i+u_i^{lo}$ with $`0\le u_i^{lo}<\Delta`$. Then $`\theta\in\{0,1\}^d`$ is uniform, and independent of $U$, $u^{lo}$ and the row secrets. By Lemma 4(c), $\theta$ has no effect on the asked pairs, the halting test, the listed pairs, the hint bits or the table. By the same lemma, a related entry has top bits $\theta\oplus z_a$, where $z_a$ is computed with $u^{lo}$ in place of $u$.

So $\theta$ is used only in the calls $X_1((hd,a),z_a\oplus\theta)$, whose tweaks $(hd,a)$ are distinct. There is one call for each related entry in $`Y_{j-1}^{\circ}`$, and one for each related entry outside $C^{\circ}$ in $Y_j^{\circ}$. At a cost of $`\varepsilon_{tcr}`$ their outputs become uniform. Both sequences have now reached the same game, in which every related entry has a uniform $(a',\delta)$. The six steps cost $\Gamma$, so $Y_0$ and $Y_h$ differ by at most $2h\Gamma$.

*From $Y_h$ to Ideal.* The game $Y_h$ reads types only in $`N^{*}`$ and payloads only under birth names, and it never reads a record's $z$. So the shift $\delta$ of an entry of $C^{\circ}$ is used only in $K(\delta)$. Replace these vectors by uniform ones, one at a time, at a cost of $\nu\varepsilon_t$. Adding a uniform vector to $(p,b)$ gives a uniform vector. ∎

*Stolen seeds.* Reveal gives away the key of one address, never a wallet's seed. We can also let the adversary steal a seed whenever it likes, if that counts as Reveal on all the wallet's addresses and ends its New calls. Number the addresses by wallet and by place within it, and let $h$ be the number of wallets times the most addresses that one has. Then Theorem 4 holds with $2h\varepsilon_F$ more, when $G_2$ and Ideal keep the real $F$ for wallets. The condition on the values $k'$ costs $h\varepsilon_F+hq_H2^{-256}$ as before, by a test for each wallet that stops at the theft. The games $`Y_{j-1}^{\circ}`$ and $Y_j^{\circ}$ output 0 once the seed of address $j$ is stolen, so each can first make $F$ random under that seed alone.

### Unlinkability

Uniform images are interchangeable. The ideal game can draw them first, and leave it open which belongs to whom until an owner follows an entry through the hop.

**Lemma 6 (exchangeability).** In Ideal, let $\nu'=|C^{\circ}|$. Draw independent uniform triples $`o_1,\ldots,o_{\nu'}`$ and a uniform bijection $\varphi$ from $C^{\circ}$ to $`\{1,\ldots,\nu'\}`$, and let $`o_{\varphi(a)}`$ be the image of the entry named $a$. This is the same game, and $\varphi$ is used only when Track evaluates $`\pi_{J^{*}}`$ at a name of $C^{\circ}$.

*Proof.* Relabeling independent, identically distributed triples keeps their joint distribution. The sorted list, its root, the collision test and the simulated proof depend only on the set of triples. The other maps $\pi_J$ come from extraction, or from Mix on public lists. Rule (e) reads $`N^{*}`$, and payloads are read under birth names, which only issues create. ∎

In the *linking game*, an adversary $\mathcal{A}$ watches two honest entries go into the hop, is shown the two that come out, and must say which is which. It plays Real, with paths that use $`J^{*}`$ at most once, and tries to guess a random bit $\mathsf{b}$.

1. At any time after Chal, it picks candidates 0 and 1, of addresses in $\mathcal{P}$. It gives each a path that does not contain $`J^{*}`$, and the two must hit distinct names $a^0,a^1\in C$ of $`N^{*}`$.
2. It then gets two more oracles. Oracle $i$ follows candidate $i\oplus\mathsf{b}$ along its path, through $`J^{*}`$, and along any further items that $\mathcal{A}$ chooses. The oracle answers like Name, but without the payload. It also answers like Open, but only if given $\mathsf{st}$, $\omega^0$ and $\omega^1$ such that $\Phi(\mathsf{st},\mu^c,\omega^c)=1$ for the payload $\mu^c$ of each candidate $c$. It then uses $`\omega^{i\oplus\mathsf{b}}`$.
3. No other Name or Open query, earlier or later, may enter $`J^{*}`$ at $a^0$ or $a^1$.

**Corollary 5 (unlinkability).** Under the conditions of Theorem 4, an adversary in the linking game outputs $\mathsf{b}$ with probability at most $1/2+\varepsilon(\nu)$. If it picks the two candidates when it calls Chal, we can take $\nu=2$.

Suppose instead that $\mathcal{A}$ decides afterward which of $q_J$ honest hops is $`J^{*}`$. Let these hops be indexed in advance by seed and call number, and let each be first called on a node. Let $\mathcal{P}$ be a fixed set of addresses that are never revealed, and let $C$ be all names, so that $\nu$ may reach $M$. Then the bound is $1/2+q_J\varepsilon(\nu)$.

Both forms fix $\mathcal{P}$ no later than the hop. If, in the second, $\mathcal{A}$ may reveal any address at any time except those of its two candidates, the bound is $1/2+q_J(h+1)\varepsilon(M)$, for lists of at most $M$ entries.

*Proof.* A wrapper $\mathcal{B}$ draws $\mathsf{b}$, enforces the rules by calling Name on prefixes of paths, and outputs 1 if $\mathcal{A}$ outputs $\mathsf{b}$. It tests the two hits by calling Name after Chal, again if it already did so to set $C$. So in Ideal, either $a^0$ and $a^1$ are in $C^{\circ}$, or rule (e) halts the game before the two oracles answer. By Lemma 6, $\varphi(a^0)$ and $\varphi(a^1)$ are unused until the candidates are picked. After that, oracle $i$ starts from the triple $`o_{\varphi(a^{i\oplus\mathsf{b}})}`$, and its hits, names and simulated proofs depend only on that triple. So flipping $\mathsf{b}$ while swapping $\varphi(a^0)$ and $\varphi(a^1)$ gives an equally likely run, with the same view and the same halting. Hence $\mathcal{B}$ outputs 1 in Ideal with probability at most $1/2$, and Theorem 4 gives the bound.

For the late choice, wrapper $`\mathcal{B}_k`$ uses Chal for the $k$-th honest hop and Mix for other hops with the same seed, and runs the rest itself. It outputs a random bit if $\mathcal{A}$ picks another hop or none. In Real, each wrapper exceeds $1/2$ by at most $\varepsilon(\nu)$, and these excesses add up to that of $\mathcal{A}$.

For late reveals, move $`\mathcal{B}_k`$ to $G_2$ once, with $\mathcal{P}$ empty. Then take one game for each set of one or two address indices. It uses that set as $\mathcal{P}$, and outputs a random bit unless $\mathcal{A}$ picks this hop and candidates of exactly those addresses, and never reveals them. The excesses of these games add up to at least that of $`\mathcal{B}_k`$ in $G_2$, and in Ideal each is at most 0. At most two of the steps from $`Y_{j-1}`$ to $Y_j$ change such a game, so together they cost $\binom{h+1}{2}\cdot 4\Gamma=(h+1)\cdot 2h\Gamma$. An entry of $`N^{*}`$ is in $C^{\circ}$ for at most $h$ of the sets, so a reduction that draws the entry and the set at Chal covers the last step of all the games at a cost of $hM\varepsilon_t$. ∎

Say that a list is *below* $`J^{*}`$ if it descends from that hop's output. On every other list, the adversary may see the names of both entries. So an opening that was dropped, or left on an abandoned fork, *heals* at the next honest hop: when the owner retries, the adversary cannot tell the exposed entry from another entry of that hop whose address is unrevealed and which could be opened on the same $\mathsf{st}$.

## G. Encryption, commitments and elections

### Encrypting to a shifted key

An entry can serve as an encryption key, even if every hop that it has passed through was malicious. A ciphertext is a header of one row. To encrypt a bit $\mathsf{b}$ to the entry $(a,p,b)$, draw $`(r,e)\gets D_{\sigma_x}^m`$ and a Gaussian $y$ of width $\sigma_xB_w\sqrt{2}$, and send

```math
(rA+e,\;\langle r,p\rangle+y+\Delta\mathsf{b}).
```

The owner subtracts $\langle rA+e,s\rangle$ from the second part, and rounds.

**Corollary 6 (re-keying).** Take $B$ and $p_y$ at $Q=1$. If $`4B<\Delta`$, decryption fails with probability at most $p_r+p_y$. Let $\mathcal{A}$ play Real without Chal, pick a hit of an address that it never reveals, and get an encryption of a random bit $\mathsf{b}$ to that entry. It has no decryption oracle. Then it outputs $\mathsf{b}$ with probability at most

```math
1/2+\varepsilon_{\Pi}+\varepsilon_{CR}+(h+1)\varepsilon_F+hq_H2^{-256}+h(\varepsilon_X+\varepsilon_t+\varepsilon_s+2(m+1)\epsilon_1+4\epsilon_2).
```

*Proof.* The decryption noise is the gap of Theorem 2 with $Q=1$, so outside the two tails it is at most $`B<\Delta/2`$.

For secrecy, move to $G_2$, and halt if the chosen entry's type is not the chosen address, which Theorem 3 allows. For each $j$, consider the game that outputs a random bit unless address $j$ is chosen. The excesses of these games over $1/2$ add up to at least that of $G_2$. In each, apply step 1 of Theorem 4. Put $U_1=rA+e$ and $`u=\langle r,p^{*}\rangle+e^{*}`$, with $`e^{*}\gets D_{\sigma_x}`$. As in step 2, the ciphertext's second part is $`u+\langle U_1,s\rangle+\langle(r,e,e^{*}),\phi_a\rangle+y+\Delta\mathsf{b}`$. Lemma 3 with $Q=1$ makes $u$ uniform and independent of the rest, which hides $\mathsf{b}$. ∎

### Commitments with a trail

A rerandomizable commitment is one that anyone can refresh, and that its owner can still test and recognize. Entries give a variant in which commitments are refreshed in batches.

**Corollary 7 (rerandomizable commitments with a trail).** Commit with Iss in own-key mode, rerandomize with Hop, and test by running Fol along the trail and then Acc. This scheme binds the payload as in Theorem 1, stays correct through $E$ malicious hops as in Theorem 2, and is unlinkable as in Corollary 5. It also binds the owner: two different tuples $`(k',pk,k_{ad},\ell)`$ that reach one name along one path give a collision in $X_1$, $X_0$ or $`X_{ad}`$.

*Proof.* For the last claim, walk the path backward. Without a collision, equal names come from equal earlier names, then from equal $`(k_{ad},ad,\ell)`$, and finally from equal $(k',pk)$. ∎

The commitments of [Boneh, Partap and Rotem](https://eprint.iacr.org/2023/1241) have a simpler interface, since their test needs no trail. We give that up to make $\log_2 q$ logarithmic in the number of hops. As they note, a commitment is much simpler to construct if opening it needs the randomness of each refresh, or a function of it. Ours needs such a function, the shift, which the owner derives from their key and one shared broadcast. Our test takes one step per hop, and our hops carry proofs. A newly issued entry also need not hide its payload (Section H).

### Electing a leader in secret

Each party puts one entry on the list, and mixers shuffle it. A *beacon*, a public source of randomness, then picks a position. The party who finds their own entry there is the leader, and can prove it by opening the entry.

We run this on a chain, in own-key mode. Corruptions are static. Each party $id$ has a key for a stateless signature scheme, and $`\varepsilon_{sig}`$ bounds the probability of a forgery under any honest key. Consensus checks every proof, and keeps the lists and items available.

- **Registering.** A party draws a fresh public salt, and runs Gen with $i=(id,\mathsf{salt})$. They issue an entry with a fixed label, $\mu=\mathsf{lf}(id)$ and $\mathsf{st}=(id,\mathsf{salt})$, and sign it. The predicate $\Psi$ checks $\mu$. Consensus accepts one registration per party, and a party's candidate on a chain is the one with the salt registered there.
- **Shuffling.** A hop takes the whole list as it stands at some block, whose height and hash are its $\mathsf{ctx}$. That hop is then pending until it is accepted, or until a deadline discards it for good. Meanwhile no other hop starts, and registrations and exits wait. Consensus accepts only an item whose $\varrho$ is the root of the pending list, and at most $E$ of them. So an item occurs only once on a chain.
- **Electing.** An election names a list of the chain, and the beacon then picks a uniform position in it. We assume that the list is final before anyone can know the beacon's value, and that the value cannot be biased.
- **Claiming and leaving.** A *claim* or an *exit* is a signed Open with $\mathsf{st}=(id,\text{root},\text{position},\text{kind})$, where $\Phi$ checks that $\mu=\mathsf{lf}(id)$. Consensus checks that the opened entry is the one at that position of the list with that root, which for an exit must be the current list. An exit deletes the entry, and a claim leaves it in place.

A claim or an exit gives away the party's position, so secrecy can hold only for the others. Relative to an honest hop $`J^{*}`$, a party is *shown* once they attempt an exit on a list below $`J^{*}`$. A party is also shown if they owned the picked position in an earlier election on such a list, on any branch, and some honest party saw that election.

**Corollary 8 (single secret leader election).**

- *Uniqueness.* Two parties have accepted claims for one position with probability at most $`\varepsilon_{\Pi}+\varepsilon_{CR}+\delta_A`$.
- *Fairness.* Except with that probability plus $`\varepsilon_{sig}`$, each honest party whose registration was accepted by the time of the named list, and who has signed no exit, owns exactly one position of that list, finds it and can claim it, and no party can claim two positions.
- *Unpredictability.* Assume the conditions of Theorem 4. Let $\mathcal{P}$ be the honest addresses, and let $`J^{*}`$ be an honest hop on the chain, designated when it is called. The adversary fixes a list on that chain, below $`J^{*}`$ and with at least $M_0$ entries. It then sees the beacon and names a party, before any honest party claims the position and before the beacon of a later election. It wins if that party is honest, has a hit in $`N^{*}`$, is not shown, and owns the picked position. It wins with probability at most $1/M_0+\varepsilon(h)$. If it picks $`J^{*}`$ only when it fixes the list, among $q_J$ honest hops as in Corollary 5, the bound is $1/M_0+q_J\varepsilon(h)$.

*Proof.* For uniqueness, both claims extract to the issued payload by Theorem 1, so $\mathsf{lf}(id)=\mathsf{lf}(id')$.

For fairness, an accepted hop replaces the current list one for one, because nothing changes the list while a hop is under way. So each issue on a chain has at most one descendant per list, and exactly one until an exit deletes it. An exit or claim on an entry extracts to its issued payload, so it names the party who registered it. Each party has one issue, and so can claim at most one position. Unless a signature is forged, an honest party's registration is their own, and nobody else can exit it. Theorem 2 and the completeness of $\Pi$ let them find and claim it.

For unpredictability, a wrapper calls Name to find the honest candidates that hit in $`N^{*}`$. It calls Chal with $C$ the set of their names, so $\nu\le h$, and then repeats those Name calls. In Ideal, rule (e) therefore puts these names in $C^{\circ}$, one per address. In each earlier election the wrapper calls Name for all honest candidates and forwards only the winner's claim, from which the silence of every other party follows.

Now use Lemma 6. On a path below $`J^{*}`$, a candidate's tracked name comes from the name of its triple through injective maps that do not use $\varphi$. So whether a position belongs to a triple $o_k$ does not depend on $\varphi$. A claim reveals $\varphi^{-1}(k)$, and an exit reveals $\varphi$ at one address. Given the view when the beacon is drawn, $\varphi$ is thus a uniform bijection between the $h'$ candidates that are not shown and their $h'$ triples. On a chain, each triple has at most one descendant in the list. So the beacon picks a descendant of one of those $h'$ triples with probability at most $h'/M_0$, and its owner is then uniform among the $h'$ candidates. Exits after the beacon do not help. Reveal the rest of $\varphi$ only as they ask for it: each exit is by the owner with probability one over the number of candidates left, and the adversary has then lost. After $k$ exits the owner is still hidden with probability $(h'-k)/h'$, and a guess is right with probability $1/(h'-k)$. So the chance of winning is $1/h'$, whenever the adversary stops.

For the late choice of hop, sum over wrappers as in Corollary 5, and let each output 1 with probability $1/M_0$ when another hop or none is picked. ∎

The term $1/M_0$ is what a guess made without the beacon would achieve. For the bound to cover every honest party, an honest hop must follow the last honest registration and each party's last claim. Parties must also answer only elections on the consensus chain. If they answered on private forks, or under forged beacon values, the adversary could make them show themselves at its own pace. A party who falls silent cannot be removed before the next setup, which comes after at most $E$ hops.

Parties need no state beyond their secret keys. They read their salt, the trail and the lists from the chain, and follow their entry from their seed. They look names up locally, so no miss is seen. Clones of a party yield one accepted registration, and repeated openings of one statement.

A mixer that is cloned, rolled back or misled only makes more Mix calls, which Theorem 4 covers. This holds across setups and builds because its randomness absorbs $\mathsf{par}$ and $\mathsf{build}$ (Section C). Losing the mixer's seed wastes one attempt at a hop. If the seed is kept and later stolen, that hop counts as malicious.

## H. What the construction does not give

**A leaked key is followed forever.** By Theorem 2, whoever learns one pair $(a,x)$ can follow that entry through all later hops, honest or not. So a hop heals an exposed name, but not an exposed key. This is why openings must be zero-knowledge in both modes.

**Visible misses link.** A malicious mixer may set $r_i$, $e_i$ and $y_i$ to zero, which satisfies $`\mathcal{R}_{hop}`$ whenever the table fits. Then $U=0$, and the bits that Fol computes depend only on $(a,hd,\mathsf{T})$. So anyone who holds an address can compute the names of its candidates along such hops, whether they were issued or not.

Now suppose that a wallet is seen looking up some of those names, together with the name of an older entry that did pass through an honest hop. The misses identify the address, and the honest hop is wasted. Lookups must therefore be local or private, and their number must be fixed by public data.

**Privacy rests on soundness.** Here is a sketch of how an attacker who could forge issue proofs would undo our shuffle, in the style of [Fluhrer's](https://eprint.iacr.org/2016/085) attack on reused key shares. It takes a public key of its own and adds a large number to one coordinate of $p$. That moves the mixer's values by a multiple of one column of $R$. The attacker picks the number so that only a few top bits are in doubt, and tries the possibilities until it finds the new name on the list. Each bit that it settles says something about that column. Enough such entries reveal $R$, and $R$ links every entry to its image.

So an issue proves all the rows of its entry, and a root hashes all of them. Owners likewise apply their keys only to accepted items.

**A new entry need not hide its payload.** Anyone who holds the address and knows or guesses the label can read $\mu$ from a newly issued entry. And two issues to one address under one label show $2^{\gamma}(\mu-\mu')$ to everyone. To keep its contents from those without the address, a payload should have two parts: a commitment with fresh randomness that absorbs $ad$ and $\ell$, and a ciphertext under the key $`F(k_{ad};\text{commitment})`$.

**The data must stay available.** The public cannot recompute a hop's output list from its input and its item. So a mixer that withholds part of the list can strand an owner, or stop further hops. That lists and items are available is a separate assumption.

**Someone must decide who may hop.** The construction has no rule for this. In an open race, malicious mixers could win every time, since a hop with zero rows is the fastest to make, and they could use up the horizon.

**Addresses are large.** An address is about as large as an entry. In registry mode, each one also costs a leaf and a proof on chain.

We leave two questions open. The first is how to carry entries past the horizon. The second is whether the scheme can be proved secure from Module-LWE, which would shorten the header. Two steps would need new arguments over a ring. The count in Theorem 1(b) uses the facts that odd integers are units and that the rows of $A$ are independent, and step 5 of Theorem 4 treats the header's rows one at a time.

## I. Deleting spent notes by name

We return to the ledger. Each note is an entry, and a spend names that entry and deletes it. Nothing has to remember the spend, provided that a deleted entry can never come back. It might come back in two ways. Someone could replay the issue, so we let labels expire. Or a hop that was already under way could deliver the entry's image, so we pause spending during a hop.

### A ledger with a pause

Take registry mode, on one chain. Call an entry *live* while it is on the ledger's current list.

- **Issuing.** A label contains an epoch $\mathsf{ep}$, which is in $\mathsf{st}$ and is checked by $\Psi$. The label is *admissible*, and can be used for an issue, in epochs $\mathsf{ep}$ and $\mathsf{ep}+1$. For that long, consensus remembers every name issued under it and refuses a repeat. It also checks the registry root.
- **Spending.** A spend names a live entry, carries an accepted Open whose statement has that entry's name, its $b$ and the first $n_b$ rows of its $p$, and deletes the entry.
- **Hopping.** Every $L$ epochs, consensus takes a *snapshot* of the entries with pool names, and of the newly issued entries whose labels are no longer admissible. So a label fixes the first snapshot that can hold its entry. If that snapshot is discarded, the entry enters the next one, unless it is spent first. A mixer makes a hop on the snapshot, with the snapshot's height and block hash as $\mathsf{ctx}$. When the hop is *activated*, its output replaces those entries. There are at most $E$ activations.
- **Pausing.** A snapshot is *pending* from the moment it is taken until its hop is activated or a deadline passes. Only the pending snapshot can be activated, no other is taken meanwhile, and none of its entries can be spent. After the deadline it is discarded for good.

Consensus keeps no record of spends. It holds at most two lists, the names under admissible labels, the registry roots and at most $E$ items.

**Proposition 9 (paused deletion).** In a witnessed, collision-free run, and for $A$ outside the event of probability $\delta_A$ in Theorem 1:

- each issue is spent at most once, and with its issued payload;
- an unspent issue has exactly one live entry;
- a spent name is never live again.

*Proof.* The live list changes by an issue, a deletion or an activation. An activated item's input is the pending snapshot, from which nothing has been deleted. So it is a subset of the live list, and it is replaced one for one by its images. So each issue has one descendant until a spend deletes it, and none afterward. Theorem 1 gives the payload.

It remains to see that each name becomes live at most once. A birth name becomes live only by an issue. Two issues with one name have one label, and hence one epoch $\mathsf{ep}$. Both fall in epoch $\mathsf{ep}$ or $\mathsf{ep}+1$, so the second is refused. A pool name becomes live only by an activation. Two activations on a chain have different $\mathsf{ctx}$, and hence different $\varrho$, $hd$ and names. ∎

The proposition does not say who may spend. A full ledger would put spend authority, the rule that only approved spends pass, in the predicate $\Phi$.

For privacy, suppose that the wallet's lookups reveal nothing. A spend is then a call to Name and a call to Open. If two entries of honest, unrevealed addresses have passed through the same honest, activated hop, no other spend after that hop, earlier or later, shows which of the two it spends (rule 3 of the linking game), and $\Phi$ holds for both payloads on the same $\mathsf{st}$, Corollary 5 hides which of them is spent. Earlier spends that were dropped heal at that hop.

### What the ledger asks of its users

**A restored wallet must try every name.** Suppose that it allows $I$ addresses and $`C_{\ell}`$ labels per epoch, over $T$ epochs. It must look up $`IC_{\ell}T`$ candidates, after about $`IC_{\ell}T^2/(2L)`$ steps of Fol. So $I$ and $`C_{\ell}`$ become limits on how the wallet is used. Anyone who holds an address can run through the same labels, see which have received payments, and take the unused ones first. This falls short of three of our goals: [wallets whose files are only a cache](../../goals.md#r39), [unlimited, reusable addresses](../../goals.md#r41) and [notes that nobody else can block](../../goals.md#r42).

**Every spend needs a private lookup.** A wallet that is out of date would otherwise show a name that misses. So it must first check its name privately against the $M$ on the list.

**The pause is long.** It lasts while a whole list is proved and published. We see two ways to allow spends during a hop, and have proved neither. The mixer could send a later message that depends on its secret, but it would then have to keep state. Or a spend could show its entry's image, which appears to link spends across hops.

**Young notes have no privacy.** Until an entry has been through an honest hop, the mixers can trace its spend to its issue. And miners can drop honest hops unnoticed. For illustration, take a note's life to be log-uniform between 4 hours and 2.5 years, as in Section 8.4 of [the page on flat evolving tags](../sets/flat-evolving-tags.md). Its mean is then 30 epochs. Let the time of issue be uniform between two hops. If the first hop after the issue is honest, [we compute](../../code/delivery/broadcast-key-shift/costs.py) that 32% of spends come too early at $L=2$, and 63% at $L=30$. If the first honest hop is the fourth, the figures are 58% and 90%. None of them counts the wait for a label to expire.

Finally, a note that is too small to be worth spending stays on the list forever.

### Why the list must be rewritten

Could a cleverer scheme delete spent notes while leaving most of the others untouched? The obstacle is that anyone can try a spend on a private copy of the ledger and see what disappears. If that has not changed since the attacker last knew whose it was, the spend is identified. And while the owners are silent, nobody knows which note will be spent next, so every note needs a good probability of being rewritten. We make this precise for schemes in which each note has a public string of its own.

**The entry-wise model.** The public state has a common part and a set of strings, and issuing a note adds one public string. Two algorithms change the state: File processes an owner's message, such as a spend, and Up does randomized upkeep, such as a hop. Both are public and use no earlier secrets.

Whoever knows the randomness of a run of either algorithm can compute what becomes of each old string: a new string, or *nil*. The new state has no other strings. This defines each note's current string, and a move to nil counts as a change. Strings of different notes never coincide, even at different times.

A state is *unpaused* if File accepts the honest message of every unspent note that has a string. Let $\mathsf{m}$ be the honest message for an unspent note that has a string. Run File$`(\mathsf{m})`$ and then $g_0$ calls of Up on a private copy of the state, with fresh randomness, and let $\mathrm{Del}(\mathsf{m})$ be the set of strings that reach nil. A note without a string gives no message, and Del is then empty. We assume that deletion works in every reachable unpaused state:

- $\mathrm{Del}(\mathsf{m})$ holds the note's own string with probability at least $\rho$.
- It holds the string of any given other unspent note with probability at most $\epsilon_0$.

An adversary picks notes 0 and 1, gets a message for note $\mathsf{b}$, and outputs a bit. Its advantage is $\Pr[0\mid\mathsf{b}=0]-\Pr[0\mid\mathsf{b}=1]$. A window of $L_w$ epochs is *idle* if the adversary drops all messages in it, so that only Up runs. Messages are requested, and windows start and end, only in unpaused states. Let $\mathcal{G}$ be a set of $M_u\ge 2$ notes, fixed in advance, that are unspent and have strings at the window's start in every run. Let $W$ be the expected number of strings that Up changes per epoch of the window.

**Theorem 10 (rewriting is necessary).** In the entry-wise model:

- (a) If all randomness is public and both notes have strings, some adversary has advantage at least $\rho-\epsilon_0$.
- (b) Let the randomness be known to the adversary before an idle window, and secret during it. If, for every pair of notes in $\mathcal{G}$, every adversary that asks for its message at the window's end has advantage at most $\delta_P$, then $W\ge(\rho-\epsilon_0-\delta_P)M_u/L_w$.
- (c) Let all randomness be secret. Let there be at most $M$ strings at the start of an idle window, each belonging to an unspent note. Suppose that the same bound $\delta_P$ holds even if the adversary also gets a message for note 0 at the start, which it drops. Then $W\ge(2\rho-1-M\epsilon_0-\delta_P)M_u/L_w$.

*Proof.* Anyone can compute $\mathrm{Del}(\mathsf{m})$ with randomness of their own. Write $`\mathsf{m}_{\mathsf{b}}`$ for the message that the adversary is challenged with.

(a) Track note 0 from its issue, and answer 0 if its string is in $`\mathrm{Del}(\mathsf{m}_{\mathsf{b}})`$.

(b) Let the earlier calls run as specified, and track note 0 to its string $`\mathsf{s}_0`$ at the window's start. Answer 0 if $`\mathsf{s}_0\in\mathrm{Del}(\mathsf{m}_{\mathsf{b}})`$. Let $p_0$ be the probability that note 0's string changes at some point in the window. It depends neither on $\mathsf{b}$ nor on the choice of the pair, since the run up to the window's end does not.

For $\mathsf{b}=0$, the answer is 0 with probability at least $\rho(1-p_0)\ge\rho-p_0$. For $\mathsf{b}=1$, the string $`\mathsf{s}_0`$ can belong only to the unspent note 0, so the probability is at most $\epsilon_0$. Hence $p_0\ge\rho-\epsilon_0-\delta_P$. Any note of $\mathcal{G}$ can be note 0, so sum over them and divide by $L_w$.

(c) Compute $\mathrm{Del}(\mathsf{m})$ for the dropped message at the start, and $`\mathrm{Del}(\mathsf{m}_{\mathsf{b}})`$ at the end. Answer 0 if the two sets meet. For $\mathsf{b}=0$, they meet unless one of them misses the note's string or the string has changed, so with probability at least $1-2(1-\rho)-p_0$. For $\mathsf{b}=1$, a common string belongs to one note. If that is note 0, it was wrongly deleted on the second copy, and otherwise on the first. A union bound gives probability at most $M\epsilon_0$. Sum as in (b). ∎

Part (b) is the price of restoring privacy after malicious mixers, and part (c) is the price of healing a dropped spend. When $\rho-\epsilon_0-\delta_P$ is a positive constant, part (b) gives $W=\Omega(M_u/L_w)$.

Our paused ledger fits the model, up to collisions, with $g_0=0$, $\rho=1$ and $\epsilon_0=0$. One call of Up takes the snapshot and pauses the state, and a later one makes and activates the hop, or discards it. For $\mathcal{G}$, take notes that Corollary 5 covers in pairs: their addresses are unrevealed, they enter the snapshot, and they can be spent on the same $\mathsf{st}$. The ledger rewrites its list once every $L$ epochs. So its rate of rewriting is optimal in this model up to a constant, provided that such notes are a constant fraction of the list, and that each window of $O(L)$ epochs holds an honest, uncensored hop.

The bound counts strings, not bytes: it does not say that they must be as long as our entries. The model also shows where to look for something cheaper. It leaves out strings that combine many owners' notes, upkeep that cannot be tracked, parties who hold long-term secrets, and second messages from owners.

## J. Parameters and costs

### How large the modulus must be

The modulus has two jobs. It must keep most values away from the boundaries, and it must leave $A$ with no short kernel vector. For the first, choose a target $Q_0$ for the number of hints per row.

**Lemma 7 (growth of the modulus).** Let $Q_0\ge 8\Lambda$, and take $B$ at $Q=Q_0$. If

```math
q\ge\max(4(6B+1)M/Q_0,\;8B+1),
```

then a hop on $M$ entries is valid, its $Q$ is at most $Q_0$, and its table is sized for $O(dQ_0)$ triples. So if $Q_0\le M$, and $\sigma_x$, $\tau$ and $\alpha$ are polynomial in $\lambda$, it suffices to take

```math
\log_2 q=\log_2 M+\log_2 E-\tfrac{1}{2}\log_2 Q_0+O(\log_2(\lambda m)).
```

Binding is a separate condition. For the least $\gamma$ and any $n_b\le n$, we have $\delta_A\le 2^{-256}$ if

```math
\log_2 q\ge(1+n'/n_b)\log_2(6\beta)+(256+\log_2\gamma)/n_b.
```

*Proof.* The first bound on $q$ gives $\eta M\le Q_0/2$. With $u=\sqrt{Q_0/\Lambda}\ge\sqrt{8}$ we have $u^2/2-u-1>0$, so $\mathrm{bn}(Q_0/2)=Q_0/2+\sqrt{\Lambda Q_0}+\Lambda\le Q_0$. Thus $Q_0$ meets the condition of Section B, and the least $Q$ is no larger. As $B$ increases with $Q$, the second bound gives $`4B<\Delta`$ for that $Q$. The table is sized for a mean of $dM(4B+1)/\Delta\le dQ_0/2$. The formula for $\log_2 q$ follows from $B\le\sigma_x\beta\sqrt{m}(\tau\sqrt{Q_0+1}+\alpha\sqrt{m})+2$.

For the least $\gamma$, every $`i<\gamma`$ has $2^i\le 2\beta$. So term $i$ of $\delta_A$ is $((4\beta+2^i)/q)^{n_b}(4\beta/2^i+1)^{n'}\le(6\beta)^{n_b+n'}q^{-n_b}$, and there are $\gamma$ terms. ∎

With $n_b=n$ and $n'\approx 1.1n$, this condition asks for a modulus of about 22 bits at $E=256$, and 35 bits at $E=2^{14}$. So in every set below, the boundaries decide the modulus.

### Six parameter sets

[A script](../../code/delivery/broadcast-key-shift/sizes.py) chooses the parameters from $M$, $E$ and $\lambda$, by these rules.

- The modulus is the least for which $\mathsf{cap}$ is at most $2^{24}$, or $2^{23}$ when $M=2^{20}$.
- The table is a standard Ribbon, after [Dillinger and Walzer](https://arxiv.org/abs/2103.02515). Each triple gives one linear equation over 128 neighboring bits of the table, and $\mathsf{len}$ is 1.06 bits per triple. At that length, [one build in 200 failed](../../code/delivery/broadcast-key-shift/table.out), against 16% at 1.05 bits.
- The dimensions $n$ and $n'$ are the least multiples of 16 with which both LWE problems match ML-DSA-65. By the core-SVP estimate of [Alkim, Ducas, Pöppelmann and Schwabe](https://eprint.iacr.org/2015/1092), the primal attack then needs block size 624 to 628, against 624 for ML-DSA-65. ([The dual hybrid attack](../../code/shared/lattice_prices.out) puts the first ternary instance up to 3 bits lower than ML-DSA-65.) We make no allowance for the losses in Theorem 4, such as the factor $2hd$ on $\varepsilon_s$. Charged against the $0.292\cdot 624=182$ bits of the classical estimate, that factor would leave 153 bits for $2^{20}$ honest addresses, and 141 for $2^{32}$. A hop chosen afterward among $q_J=2^{14}$ leaves 139 and 127, and late reveals (Corollary 5) cost a further factor $h+1$, which leaves 119 and 95.
- The width $\sigma_x$ is 6.7 at $\lambda=128$ and 8.9 at $\lambda=256$, and $\alpha$ is the least value with $dp_r\le 2^{-\lambda}$. It comes to 1.12–1.19, and $\tau$ to 14.5 or 19.7.
- A payload has 96 bytes, or 32 when $M=2^{20}$, and 16 more at $\lambda=256$.
- The number $n_b$ is the least multiple of 8 with $\delta_A\le 2^{-256}$.

An entry takes a name and $(n+l)\kappa$ bits, and a header takes $dn'\kappa$ bits.

| $M$ | $E$ | $\lambda$ | $\kappa=\log_2 q$ | $n$, $n'$ | $n_b$ | $\log_2 Q$ | Entry, kB | Header + table, MB |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| $2^{20}$ | $2^{14}$ | 128 | 43 | 2432, 2672 | 1600 | 15.0 | 13.2 | 3.68 + 0.69 |
| $2^{20}$ | $2^{14}$ | 256 | 44 | 2448, 2736 | 1576 | 14.8 | 13.6 | 3.85 + 0.59 |
| $2^{32}$ | 256 | 128 | 49 | 2800, 3040 | 792 | 15.2 | 17.3 | 4.77 + 0.80 |
| $2^{32}$ | 256 | 256 | 50 | 2816, 3088 | 784 | 15.0 | 17.8 | 4.94 + 0.68 |
| $2^{32}$ | $2^{14}$ | 128 | 55 | 3152, 3392 | 1400 | 15.3 | 21.8 | 5.97 + 0.88 |
| $2^{32}$ | $2^{14}$ | 256 | 56 | 3168, 3456 | 1392 | 15.1 | 22.4 | 6.19 + 0.75 |

At $\lambda=128$, the term $2d(m+1)\epsilon_1$ is at most $2^{-137}$, while $dp_e$ and $`4dQ_{max}\epsilon_2`$ are below $2^{-500}$ for $`Q_{max}\le 2^{64}`$. So $`\varepsilon_{st}\le 2^{-126}`$. Theorem 4 multiplies this by $2h$, which gives $2^{-105}$ for $2^{20}$ honest addresses and $2^{-93}$ for $2^{32}$. A factor $q_J=2^{14}$ from Corollary 5 makes these $2^{-91}$ and $2^{-79}$, and late reveals make them $2^{-71}$ and $2^{-47}$.

These figures are for exact sampling. Suppose instead that the mixer's sampler keeps to the bounds $b_r$ and $B_y$, and is within statistical distance $\varepsilon_G$ of the stated distribution for each header row and each $y_i$. Theorems 1 to 3 are unchanged, and Lemma 5, which does not use the distribution of the $y_i$, gains $d\varepsilon_G$. Theorem 4 gains $`d(Q_{max}+1)\varepsilon_G+\varepsilon_F+2^{-\lambda}`$ once, with exact draws for Chal in Ideal. The rows of Chal are made exact first, in $G_1$. In $G_2$ the game knows a key for every entry, so as in steps 2 and 3 only the $y_i$ of Chal on at most $dQ$ asked pairs still need replacing. On lists of $M$ entries the factor is about $2^{23}$, so $\varepsilon_G=2^{-128}$ adds about $2^{-105}$.

The figures also take uniform ternary keys, while a circuit for $X$ reads a fixed number of bytes, keeps those that give ternary digits, and returns a default ternary key if they run out. [Our count of hash calls](../../code/delivery/broadcast-key-shift/costs.py) reads enough bytes that this has probability at most $2^{-\lambda}$. Then read $\varepsilon_X$ and $`\varepsilon_{tcr}`$ for the raw bytes, and let the games of Section F decode uniform bytes where they draw a uniform key. A key must be exactly uniform only where $\varepsilon_t$ is used, so each use costs $2^{-\lambda}$ more. This adds $(2h+\nu)2^{-\lambda}$ to Theorem 4, which is below $2^{-94}$ for $h=\nu=2^{32}$ and $\lambda=128$.

For about 0.5 kB more per entry, the sets at $\lambda=256$ have $`\varepsilon_{st}\le 2^{-254}`$ and longer digests. Their LWE problems are no harder. The header still has 256 rows and $k'$ still has 256 bits, so the terms $q_H2^{-256}$ are unchanged too.

### What the short table costs

A short table is bought with larger entries. To see the price, take the least modulus that makes a hop valid. Every key then leaks, so that $Q=M$, and the table holds most of each key's 256 hint bits. At $E=2^{14}$ and $\lambda=128$, the same script compares the two choices as follows.

| $M$ | Entry and table, as above | Entry and table, with $Q=M$ |
| --- | --- | --- |
| $2^{20}$ | 13.2 kB and 0.69 MB | 11.4 kB and 30 MB |
| $2^{32}$ | 21.8 kB and 0.88 MB | 15.3 kB and 135 GB |

With the short table, every owner reads far less, while a hop publishes 15% or 43% more. Below about $2^{16}$ keys there is little to gain, since even 32 bytes of hint bits per key come to less than the header.

The table stays short only while the list does. At a fixed modulus, $Q\approx 6BM/\Delta$ and $B\approx\tau\sigma_xB_w\sqrt{Q}$, so $Q$ grows as $M^2$ until it reaches $M$. In the set for $M=2^{32}$, $E=2^{14}$ and $\lambda=128$, padding the list eightfold takes the table from 0.88 MB to 52 MB. Hops remain valid on lists of up to $2^{49}$ entries.

### Time

[A program](../../code/delivery/broadcast-key-shift/hop.c) runs the construction without its proofs, with BLAKE3 for every hash. Its Gaussians are rounded samples in double precision, so the mixer's times leave out the cost of an exact sampler, which draws 256 values per entry. For each of the six sets the program issues 1,024 entries, half of them with keys as large as the horizon allows, and shuffles them three times under the bounds for $M$ entries. One of the hops is by a mixer who knows the owners' keys. It sets all the masking noise to its bound, and aims each row of the header at one owner's key. All the owners [find their entries](../../code/delivery/broadcast-key-shift/hop.out). If that mixer need only post hint bits within $B$ of a boundary, a fifth to a quarter of them are lost in the sets for $2^{20}$ entries.

We [timed](../../code/delivery/broadcast-key-shift/hop_time.out) the steps on one core of a Xeon 8488C.

| Step | Time, ms |
| --- | --- |
| Hashing an item | 0.9–1.5 |
| One step of Fol, for one candidate | 0.3–0.5 |
| The same in a batch of 160 candidates, for each | 0.08–0.10 |
| A mixer's work per entry, in batches of 1,024 | 0.3–0.4 |
| Of that, hashing the entry in both lists, as validators also do | 0.02 |

The mixer's proof costs far more. We estimate it by [counting the hash calls](../../code/delivery/broadcast-key-shift/costs.py) in $`\mathcal{R}_{hop}`$ at $\lambda=128$. A call takes in 64 bytes, and each entry is hashed twice, once in each list. About 50 more calls derive its offsets, its name and shift, and its lookups in the table. [Our hiding proof for BLAKE3](../short-proofs/blake3-leaf-proof.md) [takes](../../code/delivery/broadcast-key-shift/rate.out) 81 µs per call in a proof of 25,535 calls, and we assume that rate at any length.

| $M$ | $E$ | Calls per entry | Proving a hop |
| --- | --- | --- | --- |
| $2^{20}$ | $2^{14}$ | 492 | 12 core-hours |
| $2^{32}$ | 256 | 624 | 7 core-years |
| $2^{32}$ | $2^{14}$ | 781 | 9 core-years |

These are low estimates, since the relation must also check the matrix products and the sorting. The products have $(n+l)n'+dn$ terms modulo $q$ per entry, or 7 to 12 million. That is over 40 times the number of 32-bit additions in the entry's hash calls, at 336 per call. So the table comes near the true cost only if the products can be checked far more cheaply than term by term, say on random combinations. The mixer's proof is also a single one, without recursion, whose witness holds both lists and the trace of every call.

The tables of this section leave out the length and checking time of that proof. They also leave out the proofs of owners and payers, which check such products too: $(n+l)n'$ terms for a registration or an issue, or 6.5 to 10.8 million, and $(n_b+l)n'$ for an opening, or 2.5 to 4.8 million. For scale, the hiding proof [takes](../../code/delivery/broadcast-key-shift/rate.out) 89 kB for 1,983 calls, four to seven times an entry.

### The election

Take $2^{20}$ parties and a horizon of $2^{14}$ hops. Each hop publishes $2^{20}$ entries of 13.2 kB, or 14 GB, and a validator hashes both lists in 16 s. A party who restores from their seed at the end reads $2^{14}$ items of 4.4 MB, or 72 GB, and computes for about 20 s.

### The ledger

At 100 transactions per second with two inputs each, an epoch has $6.1\cdot 10^7$ spends, and a year has 103 epochs. If a note lives for 30 epochs on average, as in Section I, there are $1.8\cdot 10^9$ unspent notes. [Applying the rules above](../../code/delivery/broadcast-key-shift/costs.py) to a list of that length, with a horizon of 50 years, gives [these estimates](../../code/delivery/broadcast-key-shift/costs.out).

| | A hop every 2 epochs | A hop every 30 epochs |
| --- | --- | --- |
| One entry | 18.7 kB | 15.9 kB |
| The two lists that a validator holds | 69 TB | 58 TB |
| Sending one list at 10 Gbit per second | 7.7 hours | 6.5 hours |
| Published by hops, per year | 1.8 PB | 0.10 PB |
| Published as new entries, per year | 0.12 PB | 0.10 PB |

From hash calls alone, we estimate 3 core-years to prove a hop, all within the pause. Hashing the two lists would take a validator about 10 core-hours. One proof of 89 kB per transaction would add 0.28 PB a year, more than twice the new entries.

A rule that allowed spends during a hop would need room for $L$ more epochs of traffic, and the two lists would take 74 TB or 122 TB. By comparison, a validator who keeps two epochs of nullifiers and note commitments holds [an estimated 18 GB](../sets/healing-exposed-nullifiers.md), at 0.3 kB per transaction.

Our lists hold only unspent notes, so in time they undercut an archive that never prunes. But two copies of an entry weigh as much as about 500 to 600 archived notes, at 64 bytes for one commitment and one nullifier, and the unspent set turns over only 3.4 times a year. Counting the trail, and with a horizon that lasts long enough, the archive stays smaller for 186 years at $L=2$, or 158 at $L=30$. An archive of 32 bytes per note stays smaller for 385 or 328 years.

Wallets pay as well. SimplePIR, the private lookup scheme of [Henzinger et al.](https://eprint.iacr.org/2022/949), scans its database at 10 GB per second. The 32-byte names alone fill 59 GB, so each spend costs a server about 6 core-seconds, or five times that if it also fetches $b$. The wallet first downloads a hint for each list, which is 121 MB for a database of 1 GB and grows as the square root, to 0.9 GB. These costs assume an honest server.

A wallet that restores after ten years, with $I=10$ addresses and $`C_{\ell}=16`$ labels per epoch, has about 164,000 candidates. At the batched times of the nearest larger sets, following them takes 70 minutes at $L=2$, or 4 minutes at $L=30$. Looking them up one at a time would take a server 11 core-days. The wallet could download all 59 GB of names instead.

### Other ways to shift keys and elect leaders

Updatable encryption shifts keys for forward secrecy, where we shift them for unlinkability. The lattice scheme of [Dodis, Karthikeyan and Wichs](https://eprint.iacr.org/2022/068) adds a shift to the key and sends it to the owner. [Abou Haidar, Passelègue and Stehlé](https://eprint.iacr.org/2023/1400) give an efficient scheme of this kind, whose module version has $q\approx 2^{31}$ and ciphertexts of 5.8 kB for $2^{15}$ updates. [Alwen, Fuchsbauer, Mularczyk and Riepel](https://eprint.iacr.org/2025/365) allow $2^{20}$ updates with keys of 6.9 kB, and an update with its proof takes 86 kB. [Albrecht, Benčina and Lai](https://eprint.iacr.org/2025/340) rotate the key instead of shifting it, and so need no horizon, with update tokens of 0.7 MB or more.

Sending each owner a ciphertext has a real advantage: the modulus needs no factor of $M$, so keys are smaller. The cost is in the trail. Even one ciphertext of 5.8 kB for each of $2^{20}$ keys makes 6 GB per hop, against our 4.4 MB. [Quisquis](https://eprint.iacr.org/2018/990) works at the other end of the scale, rerandomizing other owners' keys in small sets.

The shared header comes from encryption to many recipients. [Wang et al.](https://eprint.iacr.org/2025/1000) prove their scheme secure by reproducing ciphertexts with the help of hints and estimating what the hints cost, much as steps 2 and 5 of Theorem 4 do. [Liu, Sotiraki, Tromer and Wang](https://eprint.iacr.org/2025/1655) show that crafted public keys break earlier lattice schemes of this kind, and give one that resists them under a new variant of Module-LWE. Our entries carry proofs instead (Section H).

Single secret leader election is due to [Boneh, Eskandarian, Hanzlik and Greco](https://eprint.iacr.org/2020/025), and our election follows the outline of their Diffie–Hellman protocol: commit, shuffle, and let a beacon pick a position. [Boneh, Partap and Rotem](https://eprint.iacr.org/2023/1241) build such an election from their LWE and Ring-LWE commitments, and [Abdolmaleki et al.](https://eprint.iacr.org/2026/1540) apply their shuffle of shifted keys to the same task. Qelect, by [Wang and Zhang](https://eprint.iacr.org/2025/122), and Relect, by [Liang et al.](https://eprint.iacr.org/2026/1619), use threshold homomorphic encryption. Sassafras, by [Burdges et al.](https://eprint.iacr.org/2023/031), is a related election built on anonymous tickets.

## K. Lean and code

The [Lean proofs](../../lean/delivery/broadcast-key-shift) cover the safety arguments along a single chain of hops.

- Lemma 4 is `far`, `near` and `top_xor`, and Theorem 2 for one header row is `follow_row`.
- For Theorem 1, `few_bad` proves the count behind $\delta_A$. For a matrix with no bad pair, `unique` and `bind_chain` show that the followed key opens the last entry of a chain of at most $E$ hops from an issue of norm at most 2, and that every partial opening of norm at most $\beta$ has its $s$ and the issued payload.
- `sets_bind` establishes $\delta_A\le 2^{-256}$ for the six parameter sets, and `sets_follow` specializes `follow_row` to their bounds.
- The induction of Theorem 3 is `hit`, without the claim on an entry's type, given that no two inputs that occur have the same name, that new names are never birth names, and that the birth name fixes the key.
- The bookkeeping of Proposition 9 is `ledger`, in a model with ideal names and no payloads, spend authority or chain reorganizations. A note is spent twice if a snapshot can outlast its pause (`late_activation_fails`), or if names are forgotten an epoch early (`early_forgetting_fails`).

The general histories of Section C, the other probabilities, the reductions of Sections D, F and G, and Theorem 10 are proved on paper.

The [code](../../code/delivery/broadcast-key-shift) chooses the parameter sets, runs and times the construction without its proofs, and computes the estimates of Sections I and J.
