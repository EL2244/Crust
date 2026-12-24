# A lattice value commitment that adds

In Tachyon, the proposed next protocol for Zcash, each *action* (one spend or one output) carries a Pedersen commitment to its value. Validators add up the commitments of a *bundle*, the actions of one transaction, and a *binding signature* shows that the sum opens to the bundle's public balance. So actions can be proved separately, as [Chapter 2](../../02-commitments.md) explains. The commitments also hide perfectly, which keeps their values [private from later readers of the chain](../../goals.md#r19).

How much of this can a lattice commitment keep? We build one that adds in public, binds under Module-SIS and, given true randomness, hides statistically. It takes 594 bytes, against Pedersen's 32, and allows sums of seven terms. A zero-knowledge proof replaces the binding signature, and whoever makes that proof learns the net value of each party to the bundle. Addition then buys little. We give a second scheme whose commitments do not add, and prove the same guarantees for it, except that all the provers whom a party hires count as corrupt together. Sized to the same BKZ block size, it takes fewer witness bits in total for bundles of up to 256 commitments.

## The idea

We commit to a value $v$ as

```math
cv=Kr+(0,x)\bmod q.
```

Here $K$ is a wide public matrix, $r$ is a long vector of random bits, and $x$ holds four *limbs*: small integers with $x_0+2^{16}x_1+2^{32}x_2+2^{48}x_3=v$. The value touches only four rows, so two different openings give a short vector in the kernel of all the other rows, which solves SIS. And $r$ has many more bits than $cv$, so $Kr$ is nearly uniform by the leftover hash lemma. Each commitment belongs to a *leaf*, an action or a fixed number of actions with a proof of its own. That proof shows that the commitment opens in this way to the leaf's value.

Suppose that Alice and Bob share a bundle whose public balance is zero. Alice spends 10 and creates a note of 7, so her two leaves have values $10$ and $-7$. Bob's two have values $2$ and $-5$. The four commitments add up to $KS+(0,\bar{X})$, where $S$ has entries from 0 to 4 and the limbs $\bar{X}$ represent zero. To finish the bundle, someone proves in zero knowledge that the sum has such a short opening. The statement includes the *sighash*, the digest of the transaction's signed data. We call this proof the *close*, and its maker the *closer*.

The more terms we allow, the larger the entries of $S$ can be, and the easier SIS becomes. So a close takes at most $N$ terms, its *arity*. A larger bundle is cut into groups, and the total of each group gets a fresh commitment, with a proof. These commitments are added in turn, so that the closes form a tree.

Say that Bob is the closer. Alice's leaves form her *part*, and she sends Bob, in private, only the sum of their openings, $(r_1+r_2,x_1+x_2)$. From this *part sum* he learns that her *net* value is 3. He should not learn whether it is $10-7$ or $1000-997$. Pedersen commitments give that for free, because their randomness is uniform modulo the group order. Our sums are over the integers, and both halves of the part sum could leak.

First, the sum of two bit vectors gives away both bits wherever it is 0 or 2, which is in about half of the positions. The other half must still hide a whole commitment. So we give $r$ more than twice as many bits as $cv$ has: 11,072 against 4,749.

Second, a sum of ordinary digits gives away its carries. In base ten, the digits of 12 and 5 add up to $(1,7)$, while those of 9 and 8 add up to $(0,17)$. So we randomize the limbs, adding a Gaussian multiple of the base to each of the lower three and compensating in the next one up. The distribution of their sum then depends only on the net, up to a tiny statistical error.

## What we prove

Our theorems assume a uniform matrix $K$, private and authenticated channels, and a zero-knowledge proof system whose extractor returns exact witnesses, with no slack in the ranges. For atomicity the extractor must be black-box, and must work beside simulated proofs of other statements. Section E states the bounds.

- **Balance (Theorem 1).** The values that the leaves of an accepted bundle prove add up to its public balance, unless extraction fails or the extracted witnesses solve SIS with entries of size at most $N$.
- **Hiding (Theorem 2).** Beyond the public data, an attacker learns at most how the leaves are grouped into parts, the witnesses of leaves that it is given to prove, the nets of parts whose sums it is shown, the totals of groups that it closes higher in a tree, and whether the proofs that it asks for are refused, as a close is when the values do not balance. This hiding is statistical if the proofs are statistically zero knowledge, all randomness is true and the channels stay private. True randomness can mean drawing megabytes for each proof.
- **Atomicity (Theorem 3).** Like a binding signature, the close keeps an observer from moving an action's commitment, and with it the action's proof, into another transaction. Under a sighash that no honest closer has used, an attacker cannot use an honest commitment unless it holds the opening or the part sum. With the part sum, it still cannot separate those commitments of the part whose openings it lacks. It can move the whole part, so every leaf also needs an authorization over the sighash.
- **Bad randomness (Theorem 4).** Each party mixes the output of its random generator with a PRF under a secret key, for commitments, proofs and the encryption of what it sends. Hiding and atomicity then survive an attacker who controls the generator, as long as that key and the long-term keys of the channels do not come from it. They now rest on the PRF too, and the attacker also sees which requests are exact repeats.

Whenever extraction and zero knowledge hold against quantum attackers, balance does as well, and so does hiding if the attacker's requests to honest parties are classical. With such requests, atomicity holds too if the extractor is straight-line. With an extractor that rewinds, we have it against classical attackers only. Theorem 4 holds wherever Theorems 2 and 3 do, if the PRF resists quantum attackers who query it classically.

Lean proves the lemmas, the algebraic, statistical and counting steps of Theorems 1 to 3, and the statistical bounds at our parameters. The games and the steps that use the proof system or the PRF are on paper (Section I).

## What it costs

We [compute](../../code/commitments/lattice-value-commitment/params.py) these figures for two parameter sets of our own.

| | Smaller set | Larger set |
|-|-|-|
| Arity $N$ | 7 | 15 |
| Random bits $m$ in $r$ | 11,072 | 16,704 |
| Commitment | 594 bytes | 882 bytes |
| Part sum for 1 to $N$ leaves, before encryption | 1.4–4.2 kB | 2.1–8.4 kB |
| Witness added to a leaf | 11.2 kbit | 16.8 kbit |
| Witness of a close with $N$ inputs | 33.3 kbit | 66.9 kbit |
| The same inside a tree, with its fresh commitment | 44.4 kbit | 83.7 kbit |
| Hiding error $\delta$ per honest commitment | $2^{-133}$ | $2^{-260}$ |
| BKZ block size, by the Euclidean estimate of Section G | 822 | 947 |

The bound on $\delta$ holds for all but a fraction $2^{-63}$ of matrices $K$, and the errors of the Gaussian sampler and the proofs come on top. It adds up over honest commitments: $2^{20}$ of them give $2^{-113}$ and $2^{-240}$. The fraction is not a term of the bound. On average over $K$, $\delta$ is at most $2^{-134.2}$ and $2^{-260.7}$, and Theorem 2 holds with that average if $K$ is drawn in the game. But we know no test for the one key in use, and for all but a fraction $2^{-127}$ of keys Lemma 3 gives only $2^{-111}$ and $2^{-235}$.

The Dilithium specification estimates SIS differently, in the maximum norm. By its method our block sizes are 891 and 1,056, against 638 for ML-DSA-65 and 909 for ML-DSA-87. These figures describe the SIS problem itself. With an extractor that rewinds, our bounds on balance and atomicity guarantee at most about half as many bits of security as SIS has (Section A). By the classical [core-SVP estimate](../../conventions.md#lattices) at the block sizes of the table, that is 120 bits in the smaller set and 138 in the larger. Extracting from 4,096 leaves and their closes takes off about 6 more. If the shown parts are also chosen adaptively, such an extractor multiplies the extraction and SIS terms for atomicity by about the number of honest commitments, which is a further 20 bits for $2^{20}$ of them.

[Our program](../../code/commitments/lattice-value-commitment/commit.c) commits in [0.14 ms](../../code/commitments/lattice-value-commitment/commit_times.out) in the smaller set and 0.30 ms in the larger, though its double-precision sampler is too coarse to reach the hiding errors in the table. The large object is the close. In the smaller set, with [a lattice proof](../../code/commitments/lattice-value-commitment/proofs.cpp), it takes 38 kB at the root and 42 kB inside a tree, against 64 bytes for a binding signature, and about 20 ms to prove. These sizes leave out the extra rows that extraction from quantum provers needs. The proof has a Module-SIS assumption of its own, sized for block size 638. The extractors that we have for it rewind, which leaves at most about 93 of that instance's 186 bits. The zero knowledge and simulation extraction that Section A assumes are hypotheses for it, and its hiding is at best computational (Section G).

## What addition buys

Since the close is a zero-knowledge proof anyway, it could open the commitments one by one, and then they need not add. That is enough for a closer who may see every value. For one who may not, each party can blind its values with pads that cancel around a loop through its part. These *looped pads* (Section H) need no tree and show the closer only the same nets. Proposition 1 proves balance, hiding, atomicity and safety under bad randomness for them. With commitments sized to the same block size, leaves and close together take fewer witness bits at every size up to 256 leaves: 61 kbit for four leaves, against 78 kbit in the smaller set.

What addition keeps is a simple close, a linear equation on one summed input, where our check for the pads grows with the square of the number of leaves. It also does better when a party hires several provers and only some of them collude with the closer. Each of these cuts the loop of pads, and the nets of the arcs between them show.

In both schemes the closer learns the nets, even if the payment is then abandoned. With addition, a part shown to the closer must also fit under one close, and a closer higher in a tree learns the net of each group, which may be a single value. The openings need no memory, though: a wallet that has lost them commits and proves afresh (Section F).

[Masked sums](masked-sum-balance.md) make a different trade. They are built from hashes and have variants that hide the nets, but their proofs must wait until the bundle has been put together. Theorem 1 of the [barriers for value commitments](value-commitment-barriers.md) explains our private channel. If parties with no shared secret can balance hidden values over a public channel that identifies its senders, then they can also agree on a key. So any such scheme must pay for key agreement somewhere, and ours pays with the KEM that protects the channel to the closer.

## Related work

Value commitments with a binding signature come from Zcash's Sapling and Orchard protocols. Our commitment is close to those of [Baum et al.](https://eprint.iacr.org/2016/997) and of [Alupotha and Boyen](https://eprint.iacr.org/2022/670), who also let several parties prove that their hidden values are equal. The commitment of Section H that does not add is of the earlier kind that Baum et al. credit to Kawachi, Tanaka and Xagawa (ASIACRYPT 2008), which binds short messages under SIS. The tree is from the voting scheme of [del Pino, Lyubashevsky, Neven and Seiler](https://eprint.iacr.org/2017/1235), whose authorities keep randomness small by committing afresh to the sum of each batch of votes. The randomized limbs follow the encoding of [Hwang, Seo and Song](https://eprint.iacr.org/2024/306). Our proof of atomicity uses the argument behind the one-time signature of [Lyubashevsky and Micciancio](https://eprint.iacr.org/2013/746), in which a forger must either guess the secret or find a collision.

Lattice payment systems have met the problem of balance before. [Alberto Torres et al.](https://eprint.iacr.org/2019/569) prove a zero sum inside the ring signature. [Esgin et al.](https://eprint.iacr.org/2019/1287), [Esgin, Steinfeld and Zhao](https://eprint.iacr.org/2021/545) and [Gao et al.](https://eprint.iacr.org/2021/1674) give ways to deal with the carries. [Lyubashevsky, Nguyen and Seiler](https://eprint.iacr.org/2020/1183) prove integer addition by committing to the carries, with a matrix that is our $\Lambda$ in base two. Among confidential transactions that can be aggregated, Alupotha and Boyen list two lattice schemes beside Mimblewimble, by Zhang, Zhang, Wei and Du (IET Information Security, 2019) and by Alupotha, Boyen and McKague (IEEE Access, 2022).

On curves, summed randomness balances joint transactions in the mixing protocol of [Ruffing and Moreno-Sanchez](https://eprint.iacr.org/2017/238), and in Mimblewimble, which [Fuchsbauer, Orrù and Seurin](https://eprint.iacr.org/2018/1039) analyze.

[Bellare et al.](https://eprint.iacr.org/2012/220) hedge encryption against bad randomness. They credit Kamara and Katz (FSE 2008) with symmetric encryption that stays private on good randomness while the attacker chooses the randomness of other calls. [Yilek](https://eprint.iacr.org/2009/474) makes encryption survive resets by applying a PRF, keyed by the randomness, to the public key and the message. [Abdolmaleki et al.](https://eprint.iacr.org/2026/1036) protect non-interactive proofs against resets of part of their randomness.

## A. Notation, parameters and assumptions

**Ring and key.** Let $q$ be a prime with $q\equiv 5\pmod 8$, and let $`R_q=\mathbb{Z}_q[Y]/(Y^{64}+1)`$. Let the rank be $\kappa\ge 1$, and let $m$ be a multiple of 64. We read a vector in $`\mathbb{Z}_q^m`$ as the coefficients of $m/64$ ring elements. The commitment key is a matrix $\hat{K}\in R_q^{(\kappa+1)\times m/64}$. It is a constant of consensus, which we model as uniform.

The key defines a $`\mathbb{Z}_q`$-linear map $`K:\mathbb{Z}_q^m\to\mathbb{Z}_q^{\ell}`$, with $\ell=64\kappa+4$. This map keeps all coefficients of the first $\kappa$ rows of $\hat{K}r$, and the first four coefficients of the last row. We write $Kr=(Ar,Br)$ for these two blocks: $Ar$ binds $r$, and $Br$ masks the limbs. For $`c\in\mathbb{Z}_q^{\ell}`$, $\mathrm{top}(c)$ is the first $64\kappa$ entries. A commitment has $L=\ell\log_2q$ bits. Each entry has one encoding, as an integer below $q$, and parties and verifiers refuse any other. Otherwise a verifier that reduced entries before hashing them would accept a simulated proof under a second string, on which the simulator was never called. In the 36 bits of Section G, 1.5% of the residues have a second string, and so do 87% of the commitments in the smaller set.

**Where the key comes from.** Nobody may choose $\hat{K}$ freely. Whoever did could plant a binary $y$ with $Ay=0$ and $By=(1,0,0,0)$, so that $Ky$ opens both to 0 and to 1. They could also make the last row a combination of the others, which reveals the limbs. In practice the key, of 149 kB or 301 kB at our parameters, is expanded from a label. [Our prover](../../code/commitments/lattice-value-commitment/relations.h) does this with SHAKE256 and AES-256 in counter mode, and draws residues by rejection.

We take the whole expansion to be a random oracle on a domain of its own, and the label to be fixed independently of it. A reduction to SIS plants $A$ by overwriting the accepted draws at this label, so the domain must be programmable. It answers the other inputs by lazy sampling, or for $Q$ quantum queries by a $2Q$-wise independent function, which [Zhandry](https://eprint.iacr.org/2012/076) shows to be exact. That adds [about $4Q^2$ field multiplications](../quantum-proofs/quantum-oracle-kit.md#k6-reductions) to each run of the attacker. Without an oracle, the SIS and extraction terms, and the bound on $\delta(K)$, are assumptions about the one key. If the label may be picked after $Q$ classical queries, the SIS and extraction terms and the fraction of keys that Lemma 3 leaves out grow by a factor of about $Q$.

**Limbs.** Put $\beta=2^{16}$. Limbs $x\in\mathbb{Z}^4$ represent the value $`\mathrm{val}(x)=\sum_{j=0}^3\beta^jx_j`$. A value has many representations, which differ by *carries*. For carries $k\in\mathbb{Z}^3$, let

```math
\Lambda k=(-\beta k_0,\;k_0-\beta k_1,\;k_1-\beta k_2,\;k_2),
```

so that $\mathrm{val}(\Lambda k)=0$. A public balance $b$, with $`|b|<2^{63}`$, has the fixed representation $\mathrm{lim}(b)$: the base-$`\beta`$ digits of $|b|$, times the sign of $b$. It has $\mathrm{val}(\mathrm{lim}(b))=b$, and its entries are below $\beta$ in size.

**Constants.** The arity $N$ satisfies $2\le N\le\beta-2$. We bound limbs by $X=128\beta=2^{23}$ and carries by $k_b=128(N+2)$. An equation between limbs and carries will be proved modulo $q$, and must then hold over the integers. So we require that nothing wraps:

```math
(N+1)X+(\beta+1)k_b<q.\qquad\text{(W)}
```

With a Gaussian width $\sigma>0$ and a salt length $\lambda$, the tuple $(q,\kappa,m,N,\sigma,\lambda,\hat{K})$ is a parameter set. Consensus fixes one.

**Random limbs.** Each of the three lower limbs is a discrete Gaussian in the residue class modulo $\beta$ that the value forces, and the top limb takes what remains. Let $\rho_s(z)=\exp(-\pi z^2/s^2)$. For an integer $w$, let $D_w$ be the distribution on $w+\beta\mathbb{Z}$ with weights $`\rho_{\sigma}(z/\beta)`$. For an integer $v$, start from $w_0=v$. For $j=0,1,2$, draw $`x_j\gets D_{w_j}`$ and put $`w_{j+1}=(w_j-x_j)/\beta`$. Finally put $x_3=w_3$. The distribution of $x$ is $P_v$, and its support is $`\{x:\mathrm{val}(x)=v\}`$.

A program can only approximate $P_v$. A *sampler* $\mathsf{Samp}(v;\omega)$ is a deterministic function that, for $|v|\le 2^{67}$, always returns $x$ with $\mathrm{val}(x)=v$ and $`\Vert x\Vert_{\infty}\le X`$, and whose output on uniform $\omega$ is within statistical distance $\tau$ of $P_v$.

**Statistical errors.** Write $\mathrm{SD}$ for statistical distance, and let $U$ be uniform on $`\mathbb{Z}_q^{\ell}`$. Let $r,r'$ be independent and uniform in $`\{0,1\}^m`$. The number $W$ of positions at which $r+r'$ leaves $r$ undetermined is binomial with parameters $(m,1/2)$. Define

```math
\varepsilon_1(K)=\mathrm{SD}(Kr,U),\qquad\varepsilon_2(K)=\mathrm{SD}\big((r+r',Kr),(r+r',U)\big),\qquad g=\mathbb{E}\min(1,2^{L-W}).
```

So $\varepsilon_1$ measures how well $Kr$ hides from an outsider, and $\varepsilon_2$ how well it hides from a closer who has seen $r+r'$. That closer guesses $r$ with probability at most $g$. For the limbs, and for the total error per commitment, define

```math
\eta(s)=2\sum_{t\ge 1}e^{-\pi s^2t^2},\qquad\gamma=6\eta(\sigma/\sqrt{2})+12\eta(\sigma),\qquad\delta(K)=\varepsilon_1(K)+2\varepsilon_2(K)+\gamma.
```

**SIS.** We mean Module-SIS for the block $A$. Let $`\mathrm{SIS}_{\infty}(N;t)`$ be the best probability with which an algorithm of expected time $t$, given uniform $A$, outputs $y\in\mathbb{Z}^m$ with $y\ne 0$, $Ay=0\bmod q$ and $`\Vert y\Vert_{\infty}\le N`$.

We allow expected time for the sake of extractors that rewind, and it has a price. Suppose that every solver of strict time $s$ wins with probability at most $s/\Omega$. If the attacker and the extractor run in strict time, so do our reductions, and the term is $t/\Omega$. Otherwise, stop a solver of expected time $t$ at $s=\sqrt{t\Omega}$. This loses at most $t/s$ by Markov's inequality, so $`\mathrm{SIS}_{\infty}(N;t)\le t/s+s/\Omega=2\sqrt{t/\Omega}`$. The square root halves the exponent of the probability that we can guarantee. Moreover, $t$ is the extractor's time. With rewinding, that is the attacker's time multiplied by roughly the number of statements, the size of the tree of transcripts and the number of oracle queries, as in the extractor of [Attema, Fehr and Klooß](https://eprint.iacr.org/2021/1377). An attacker of time $T$ can make about $T$ queries, so $t$ is about $T^2$ or more, and the bound is vacuous by the time $T$ nears $\sqrt{\Omega}$. Rewinding thus leaves at most about half of the $\log_2\Omega$ bits of SIS.

**Proof system.** We assume a non-interactive proof system for the three relations of Section B, possibly with an oracle of its own. The prover uses a number of random bits that the relation fixes, and returns either an accepted proof or, when its tries run out, a failure symbol. The errors are multi-instance errors at the resources of the game, with $K$ as a common input.

- *Zero knowledge*, with error $`\varepsilon_{zk}`$ for each $K$. An oracle that runs the prover on adaptively chosen true statements with their witnesses is indistinguishable from a simulator $\mathsf{Sim}$, failures included. The simulator is efficient, receives only the statements, is defined on all of them, and may program the oracle. It is *statistical* if the error holds for attackers of any running time that make a given number of queries to the oracle.
- *Extraction*, with error $\varepsilon_x$ and expected time $t_x$. Let $M(K)$ be a machine that outputs a list of statements with proofs. The extractor runs $M$ once as in a real execution, outputs the list of this *main run* unaltered, and adds witnesses. The error is the probability that all the proofs are accepted and some statement lacks a witness of the exact relation. The error and the time are averages over $K$, and the time includes that of $M$ and of any setup.
- *Simulation extraction*, with error $`\varepsilon_{se}`$ and expected time $`t_{se}`$. The same holds when $M$ may call $\mathsf{Sim}$ on true statements, for lists of statements on which $\mathsf{Sim}$ was never called in the main run. A call carries the statement alone, and the extractor answers it. The extractor is black-box: it sees the calls and the output of $M$ but not its random tape, and after the main run it may rerun $M$ on the same tape with other oracle answers. It is *straight-line* if it never does.

**PRF.** To hedge against bad randomness, each party has a secret uniform PRF key $k$ with two domain-separated uses: $F_k$, whose output is as long as needed, and $U_k$, with $\lambda$ bits. The advantage against one key, at the time and queries of the game, is $`\varepsilon_{prf}`$. The key is used for nothing else. It appears in no witness and no input to the PRF, and it is not drawn from the generator whose failure it is meant to cover.

A closer, or a computer that only proves, holds a long-term key. A wallet derives its key from its seed, under a label of its own. The seed also yields keys that appear inside witnesses, so we let the attacker see the outputs under every other label. For a derived key, $`\varepsilon_{prf}`$ then includes one term per seed for the labeled derivation being a PRF. The seed is used only through that derivation, and the conditions on $k$ apply to it too.

## B. The construction

**Commitment.** For $`r\in\{0,1\}^m`$, the algorithm $\mathsf{Com}(v;r,\omega)$ computes $x=\mathsf{Samp}(v;\omega)$ and $cv=Kr+(0,x)\bmod q$. Two predicates say what it means to open one commitment, and to open a sum $C$ to the value of given limbs $u$.

- $\mathsf{Open}(cv;r,x)$ holds if $`r\in\{0,1\}^m`$, $x\in\mathbb{Z}^4$, $`\Vert x\Vert_{\infty}\le X`$ and $cv=Kr+(0,x)\bmod q$.
- $\mathsf{Cl}(C,u;S,k)$ holds if $`S\in\{0,\ldots,N\}^m`$, $k\in\mathbb{Z}^3$, $`\Vert k\Vert_{\infty}\le k_b`$ and $C=KS+(0,u+\Lambda k)\bmod q$.

All ranges are exact. Those of $x$ and $k$ in these two predicates may be widened to suit a circuit, as long as (W) holds with the wider bounds. The sampler and check (G) below keep the bound $X$.

**Relations.** A leaf has more to prove than its commitment. Let $\mathsf{Act}(d,a;w)$ be the rest of its relation, where the *descriptor* $d$ is the leaf's signed public data, $a$ is its other public data, and $w$ is the witness. Let $v(w)$ be the leaf's net value, which may be negative. $\mathsf{Act}$ enforces $`|v(w)|<2^{55}`$, which admits 16 notes below $2^{51}$. There are three relations.

- *Leaf.* The statement is $(\mathsf{leaf},d,a,cv)$ and the witness is $(w,r,x)$. The relation requires $\mathsf{Act}(d,a;w)$, $\mathsf{Open}(cv;r,x)$, and $\mathrm{val}(x)=v(w)$ over the integers, in base $\beta$.
- *Root close*, which opens a sum to the public balance. The statement is $(\mathsf{root},sh,b,C)$ with $`|b|<2^{63}`$, and the witness is $(S,k)$. The relation requires $\mathsf{Cl}(C,\mathrm{lim}(b);S,k)$.
- *Transfer close*, which moves the value of a sum into a fresh commitment $`cv^{*}`$. The statement is $`(\mathsf{tr},sh,pos,C,cv^{*})`$ and the witness is $`(S,k,r^{*},x^{*})`$. The relation requires $`\mathsf{Cl}(C,x^{*};S,k)`$ and $`\mathsf{Open}(cv^{*};r^{*},x^{*})`$.

The sighash $sh$ and the position $pos$ in the tree enter no equation. They are in the statement to tie the proof to its place.

**Bundle and verifier.** A bundle has $1\le n\le 4096$ leaves with descriptors $`d_1<\cdots<d_n`$, and a public balance $b$. Its sighash $sh$ is computed from the descriptors, $b$ and the other signed data. We take it to be a collision-resistant digest, so that different transactions have different sighashes. No value commitment enters $sh$, an identifier, a note or a note's ciphertext, so a $cv$ can be replaced without new signatures. The surrounding protocol gives every leaf an authorization over $sh$, even a leaf that only creates outputs.

The verifier builds a tree that depends on $n$ alone, starting from the list $(cv_1,\ldots,cv_n)$. While the list has more than $N$ entries, the verifier divides it into consecutive groups of $N$, of which the last may be shorter. Each group has a transfer close at its position, whose $C$ is the sum of the group, and the outputs $`cv^{*}`$ form the next list. The last list has the root close, whose $C$ is its sum. With $N=7$, for example, ten leaves need transfer closes on seven and on three, and a root close on their two outputs.

Every close is a proof of its own. The verifier computes every $C$ and checks every proof. So each close has between 1 and $N$ *inputs*, and each leaf commitment and each $`cv^{*}`$ is an input exactly once. The *weight* of an input is the number of leaves below it.

**Parts.** A part is a list $P=((d_1,v_1),\ldots,(d_p,v_p))$ of $1\le p\le N$ leaves, sorted by distinct descriptors, to which one party commits together. The party may hire other provers for a set $`O\subseteq\{1,\ldots,p\}`$ of these leaves, and gives them those openings. To a closer that it does not trust, it gives only the part sum $`(\sum_{i\le p}r_i,\sum_{i\le p}x_i)`$.

The party never reveals a sum over another subset, since each further sum exposes more bits of the $r_i$. To regroup its leaves or to change $O$, it commits to the new part afresh and proves the leaves again. The descriptors and the sighash stay as they were, so nothing is signed again.

**Closer.** The closer receives from each other party a group of $p'$ inputs $`cv'_1,\ldots,cv'_{p'}`$, of total weight $\theta'$, with a sum $(R',X')$. It refuses unless the inputs, its own included, number at most $N$ and have total weight at most 4096. Before adding anything of its own, it also checks for each group that

```math
R'\in\{0,\ldots,p'\}^m,\quad\Vert X'\Vert_{\infty}\le p'X,\quad|\mathrm{val}(X')|\le\theta'2^{55},\quad\sum_jcv'_j=KR'+(0,X').\qquad\text{(G)}
```

It then adds all the sums, its own included, to get $(S,\bar{X})$. At the root it refuses unless $\mathrm{val}(\bar{X})=b$. At a transfer it commits to $`v^{*}=\mathrm{val}(\bar{X})`$. It computes the carries $k$ by Lemma 1, and proves.

To see why check (G) is needed, suppose that our closer checked only the total, and had one leaf of its own with randomness $r$. A malicious party could send the vector $R'$ that is $N$ at position $c$ and zero elsewhere. The total is in range exactly when $r_c=0$, so the closer's acceptance would reveal that bit.

**The hedging rule.** A random generator may repeat itself, for instance after a machine is restored from a snapshot. So every request (to commit to a part, to prove a leaf, to close, or to encrypt an opening, a part sum or a witness for its recipient) first draws all that it will need from the generator, a *tape* $(t,\varrho)$ with a *salt* $`\varrho\in\{0,1\}^{\lambda}`$. It then runs deterministically, on the randomness

```math
\mathrm{rand}=t\oplus F_k\big(\mathrm{view},\varrho\oplus U_k(t)\big),
```

where the *view* lists everything on which the request depends. If the tape is truly random, the result is exactly uniform, whatever the PRF. If it is not, a change to the view or to any part of the tape still gives a fresh pseudorandom string (Lemma 7).

The view and $t$ are encoded injectively, with lengths and with sets in sorted order. The view holds:

- the kind of request, the parameter set, and an identifier of the implementation, which fixes its samplers bit for bit;
- all inputs: $(P,O)$ for a part; the statement and witness for a leaf; for a close $sh$, $b$ or $pos$, and the input groups with their commitments, weights, sums and origin; and for an encryption the recipient's key, the message and every other input of the encryption and of what authenticates it, such as the sender's key and any associated data;
- for a request that creates commitments, whether they may be shown to a distrusted closer, if the party keeps such a record (the flag of Section C);
- the setting of the proofs: the identifiers of the network and the consensus rules, a digest of the relation as compiled (with $\mathsf{Act}$, the widths of entries and the ranges), all parameters and keys of the proof system, and every other input of its oracle.

The setting matters because one tape, repeated under two settings, would otherwise give equal masks and different challenges. That reveals the witness of a proof built on masked responses. When the prover fails, the restart is a new request, with a new tape and a restart counter in the view, so that a stuck generator cannot stall it forever. $\mathsf{Com}$ itself always succeeds.

**Fees.** A protocol can choose between two rules. The simpler puts the *fee in the balance* $b$. A new fee then alters a value, so the whole part that holds the change is committed and proved afresh, and all closes and signatures are redone. For $n>N$ the new descriptor can also move the groups, and other parts may have to follow (Section F).

The other puts the *fee in a leaf*, and allows [raising the fee after signing](../../goals.md#r8). The verifier requires exactly one leaf whose descriptor has a fee flag, and that leaf's $a$ must hold the bundle's public fee. For this leaf, $v(w)$ counts the change at its value $v_0$ before the fee, while $\mathsf{Act}$ forces the new note to hold $v_0-\mathrm{fee}\ge 0$. For other leaves, $v(w)$ is the actual net. The actual nets then add up to $\sum_iv(w_i)+\mathrm{fee}$, which is $b+\mathrm{fee}$ by Theorem 1. To change the fee, we prove that one leaf again, with the same $d$ and $cv$, and touch no close.

Under this rule, the fee and the commitment to the change note are not signed. So the descriptor must fix everything else about that note. It holds a cap and a hiding and binding commitment to the recipient, to $v_0$ and to a secret from which $\mathsf{Act}$ derives the note's randomness at each fee. $\mathsf{Act}$ checks these and $0\le\mathrm{fee}\le\mathrm{cap}$, and the ciphertext that tells the owner $v_0$ and the secret is signed. If $v_0$ were free, a closer who also proves this leaf could lower it and take the difference in an output of its own. If the randomness were free, a hired prover could make the change unspendable.

Whoever holds the leaf's witness can still set the fee anywhere up to the cap. A version of the bundle that was already proved with a higher fee stays valid, and the flag shows everyone which leaf carries the change.

A wallet's choices stay invisible only if consensus makes them for it: one parameter set, one way to split actions into leaves and one fee rule.

## C. The games

**Balance.** An attacker $\mathcal{A}(K)$ outputs an accepted bundle, and the extractor runs on all its statements. The attacker wins if extraction fails, or if the extracted leaf witnesses have $\sum_iv(w_i)\ne b$. It is the job of $\mathsf{Act}$ to make $d$ bind $v(w)$ and the notes. Only $d$ is signed, so a note that $d$ left open could be changed by whoever holds $w$. The one exception is the change note when the fee is in a leaf. There $d$ fixes the note as a function of the fee in $a$, which can be anything up to the cap.

**The real game.** For hiding and atomicity, we let the attacker direct the honest parties. In the game $\mathsf{Real}$, $\mathcal{A}(K)$ chooses all values and witnesses, and calls four oracles adaptively. Their randomness is uniform and independent. The game creates at most $h$ honest commitments, numbered in order of creation, and refuses requests for more. Each has a value $v_i$ and a weight $\theta_i$, with $|v_i|\le\theta_i2^{55}$. Each part has a flag $`f\in\{0,1\}`$, which says whether it may later be *shown* to the attacker.

- $\mathsf{Part}(P,O,f)$, for values $`|v_i|<2^{55}`$, commits to each $v_i$ with weight 1. It returns all the $cv_i$, and $(r_i,x_i)$ for $i\in O$. The indices outside $O$ are *unopened*.
- $\mathsf{Prove}(i,a,w)$, for an index $i$ created by $\mathsf{Part}$, returns a proof of $(\mathsf{leaf},d_i,a,cv_i)$ if $\mathsf{Act}(d_i,a;w)$ holds and $v(w)=v_i$. Otherwise it refuses.
- $\mathsf{Show}(t)$ returns the part sum of part number $t$, if that part has $f=1$.
- $\mathsf{Close}(sh,out,J,G,f)$ runs an honest closer on a set $J$ of honest indices and a foreign group $`G=(cv'_1,\ldots,cv'_{p'},\theta',R',X')`$, with $p'\ge 0$, $1\le|J|+p'\le N$ and total weight $\theta\le 4096$.

The honest closer refuses unless check (G) passes. It then puts

```math
C=\sum_{i\in J}cv_i+\sum_jcv'_j,\qquad S=\sum_{i\in J}r_i+R',\qquad V=\sum_{i\in J}v_i+\mathrm{val}(X').
```

If $out$ is a balance $b$ with $`|b|<2^{63}`$, it returns a proof of $(\mathsf{root},sh,b,C)$ when $V=b$, and otherwise refuses. If $out$ is a position $pos$, it creates a part of one unopened commitment $`cv^{*}`$, with value $V$, weight $\theta$ and flag $f$. It returns $`cv^{*}`$ with a proof of $`(\mathsf{tr},sh,pos,C,cv^{*})`$.

A proof here is the prover's output, which may be its failure symbol. $\mathsf{Show}$ models a corrupt closer, and $O$ models corrupt hired provers. The set $O$ is fixed when the part is created, so it must hold every leaf whose own opening may ever reach the attacker. Honest parties exchange openings and sums over an ideal private and authenticated channel. One foreign group suffices, because several groups that each pass (G) add up to one that passes (G), and the checks read only the attacker's data.

**The ideal game.** Here the unopened commitments are random strings, and a part sum is made up from the net alone, as if one leaf had held the whole net. For $u\ge 1$ and an integer $V$, let $`J_{u,V}`$ be the distribution of $(cv_1,\ldots,cv_u,\sum r_i,\sum x_i)$ for independent uniform $r_i$, with $x_1\gets P_V$ and $x_i\gets P_0$ for $i>1$. The game $\mathsf{Ideal}$ is $\mathsf{Real}$ with three changes.

1. Proofs come from $\mathsf{Sim}$.
2. Unopened commitments are uniform in $`\mathbb{Z}_q^{\ell}`$.
3. At the first $\mathsf{Show}(t)$ that is answered, if the part has $u\ge 1$ unopened indices of net $V$, their sum is drawn from $`J_{u,V}`$ conditioned on their commitments (or arbitrarily, if these have probability zero). It is stored, and added to the openings of the other indices.

$\mathsf{Ideal}$ is not efficient. What matters is that its answers depend on values and witnesses only through the *leakage*: the descriptors, the data $a$, the sizes of parts, the values at opened indices, the nets of shown parts, and whether $\mathsf{Prove}$ and root closes refuse. The output of a transfer close is a part too, and showing it reveals the total $V$ of its inputs. A hired prover also sees the witness $w$ of its leaf, so we count that as leaked.

Setting every flag to 1 makes the choice of shown parts fully adaptive. A *stateless wallet*, whose files are only a cache, keeps no flags and needs this form. Hiding is unaffected, but with a rewinding extractor two terms of the bound on atomicity grow by a factor $h+1$ (Theorem 3).

**Atomicity.** After playing $\mathsf{Real}$, the attacker outputs an accepted bundle. For each close $c$ in it, we ask how its use of honest commitments differs from what an honest closer set out to prove. An input is *honest* if it equals some $cv_i$. We assign it to the least such $i$, and let $\mu_i$ count the inputs assigned to $i$. The close is *reused* if $\mathsf{Close}$ ran the prover on its statement, and then $J$ is the set in the first such call. Otherwise it is *fresh*, and $J=\emptyset$. The difference is $\nu_i=\mu_i-1$ for $i\in J$, and $\nu_i=\mu_i$ otherwise. The attacker wins if, for some close,

- (a) $\nu_i\ne 0$ for an unopened $i$ in a part with $f=0$, or
- (b) $\nu_i\ne\nu_j$ for unopened $i,j$ in one part.

Under a sighash that no call to $\mathsf{Close}$ named, every close is fresh and $\nu=\mu$. Then (a) says that an unopened commitment from a part that cannot be shown is used at all, and (b) that the unopened commitments of a part are split between closes, dropped or unevenly repeated.

## D. Lemmas

### Carries

Two representations of one value differ by carries, which schoolbook subtraction finds. This gives the closer its witness.

**Lemma 1 (carries and completeness).** If $D\in\mathbb{Z}^4$, $\mathrm{val}(D)=0$ and $`\Vert D\Vert_{\infty}\le(N+1)X`$, then $D=\Lambda k$ for some $k\in\mathbb{Z}^3$ with $`\Vert k\Vert_{\infty}\le k_b`$. Every statement proved in $\mathsf{Real}$ is true with the witness used, whatever the prover returns. The sum of honest openings passes check (G).

*Proof.* Since $\mathrm{val}(D)=0$, $\beta$ divides $D_0$. Put $k_0=-D_0/\beta$. Dividing the equation by $\beta$ gives $D_1-k_0+\beta D_2+\beta^2D_3=0$, so $k_1=(k_0-D_1)/\beta$ is an integer. Dividing again gives $D_2-k_1+\beta D_3=0$, and we put $k_2=D_3=(k_1-D_2)/\beta$. Then $D=\Lambda k$. For the sizes, $|k_0|\le 128(N+1)$, and $`|k_j|\le 128(N+1)+|k_{j-1}|/\beta\le 128(N+1)+128=k_b`$, because $k_b\le 128\beta$.

In a close, $`S\in\{0,\ldots,|J|+p'\}^m`$ and $C=KS+(0,\bar{X})$, where $\bar{X}=\sum_Jx_i+X'$ has $`\Vert\bar{X}\Vert_{\infty}\le NX`$ and $\mathrm{val}(\bar{X})=V$. So $D=\bar{X}-u$ meets the hypothesis, for $u=\mathrm{lim}(b)$ or $`u=x^{*}`$. At a transfer, $|V|\le\theta 2^{55}\le 2^{67}$, so the sampler applies. Leaf statements are true by the check in $\mathsf{Prove}$. The last claim follows by adding the ranges and equations of $\mathsf{Open}$ and the bounds $|v_i|\le\theta_i2^{55}$. ∎

So a bundle of honest parties whose values add up to $b$ is accepted, unless a prover fails.

### The random bits

The leftover hash lemma asks that $r\mapsto Kr$ be a universal hash. Our ring is not a field, but for our choice of $q$ its short nonzero elements are invertible, as in the work of [Lyubashevsky and Seiler](https://eprint.iacr.org/2017/523), and that is enough.

**Lemma 2 (universality).** For distinct $`r,r'\in\{0,1\}^m`$ and uniform $\hat{K}$, we have $\Pr[Kr=Kr']=2^{-L}$.

*Proof.* First we factor $Y^{64}+1$. We have $q=1+4o$ with $o$ odd. For $j\ge 2$, squaring takes 1 plus an odd multiple of $2^j$ to 1 plus an odd multiple of $2^{j+1}$. So $q^{16}\not\equiv 1$ and $q^{32}\equiv 1\pmod{128}$, and the order of $q$ modulo 128 is 32. The roots of $Y^{64}+1$ are the primitive 128th roots of unity, so each has degree 32 over $`\mathbb{Z}_q`$. With $\iota^2=-1$ in $`\mathbb{Z}_q`$, both factors in $Y^{64}+1=(Y^{32}-\iota)(Y^{32}+\iota)$ are therefore irreducible.

Now let $e=e_0+Y^{32}e_1$ have coefficients in $`\{-1,0,1\}`$, with $e_0$ and $e_1$ of degree below 32. If $e$ vanishes modulo a factor, then $a\pm\iota a'=0$ for each pair $(a,a')$ of matching coefficients, so $a^2+(a')^2\equiv 0\pmod q$. But $`a^2+(a')^2\le 2<q`$, so $e=0$. Hence every such nonzero $e$ is a unit.

The vector $r-r'$ has a nonzero ring entry $e$ in some column. That column of $\hat{K}$, times $e$, is uniform in $R_q^{\kappa+1}$ and independent of the others. So $\hat{K}(r-r')$ is uniform, and so is its projection to $\ell$ coordinates. ∎

The lemma also holds for a uniform matrix over $`\mathbb{Z}_q`$, as in the non-adding commitments of Section H. There a coordinate $\pm 1$ plays the role of $e$.

**Lemma 3 (leftover hashing).** Let $E(a)=\mathbb{E}\min(1,2^{(a+L-W)/2-1})$. On average over keys, $`\mathbb{E}_K\varepsilon_1\le 2^{(L-m)/2-1}`$ and $`\mathbb{E}_K\varepsilon_2\le E(0)`$. For every $a>0$, all but a fraction $2^{1-a}$ of keys have

```math
\varepsilon_1(K)\le 2^{(a+L-m)/2-1}\qquad\text{and}\qquad\varepsilon_2(K)\le E(a+\log_2(m+1)).
```

*Proof.* For $`Z\subseteq\{0,1\}^m`$, let $p$ be the distribution of $Kr$ for $r$ uniform in $Z$, and let

```math
\chi(K,Z)=2^L\sum_zp(z)^2-1=2^L\sum_z(p(z)-2^{-L})^2\ge 0.
```

By Cauchy–Schwarz, $\mathrm{SD}(p,U)\le\frac{1}{2}\sqrt{\chi}$. By Lemma 2, $`\mathbb{E}_K\chi\le 2^L(1/|Z|+2^{-L})-1=2^L/|Z|`$. For $\varepsilon_1$, take $`Z=\{0,1\}^m`$. Jensen's inequality gives the average, and Markov's inequality on $\chi$ gives the bound for most keys.

For $\varepsilon_2$, let $\varsigma=r+r'$. Given $\varsigma$, the vector $r$ is uniform on the cube $`Z_{\varsigma}=\{r:r_c=\varsigma_c/2\text{ whenever }\varsigma_c\ne 1\}`$. This has size $2^W$, where $`W=\#\{c:\varsigma_c=1\}`$. Put $`\chi_w(K)=\mathbb{E}[\chi(K,Z_{\varsigma})\mid W=w]`$, so that $`\mathbb{E}_K\chi_w\le 2^{L-w}`$. By Jensen's inequality,

```math
\varepsilon_2(K)\le\sum_w\Pr[W=w]\min\big(1,\tfrac{1}{2}\sqrt{\chi_w(K)}\big).
```

The function $\min(1,\frac{1}{2}\sqrt{\cdot})$ is concave and nondecreasing, which gives the average. By Markov's inequality and a union bound over the $m+1$ values of $w$, we have $\chi_w(K)\le(m+1)2^{a+L-w}$ for all $w$, except with probability $2^{-a}$. ∎

### The random limbs

A wide Gaussian gives nearly the same total weight to every coset of the integers. So when we add two vectors of limbs, the cosets from which they came leave almost no trace.

**Lemma 4 (limbs).** Assume that $`\eta(\sigma/\sqrt{2})<1`$. (Otherwise $\gamma\ge 6$, and every bound that contains $\gamma$ is trivial.)

(a) Let $`v_1+v_2=v'_1+v'_2`$. The sum of independent samples from $`P_{v_1}`$ and $`P_{v_2}`$ is within statistical distance $\gamma$ of the sum of independent samples from $`P_{v'_1}`$ and $`P_{v'_2}`$.

(b) For $|v|\le 2^{67}$, a sample $x$ from $P_v$ has $`\Vert x\Vert_{\infty}>X`$ with probability at most

```math
\tau_0=\frac{6\rho_{\sigma}(128)}{\sigma(1-\eta(\sigma))(1-e^{-256\pi/\sigma^2})}.
```

*Proof.* For all real $c$, Poisson summation gives

```math
\sum_{t\in\mathbb{Z}}\rho_s(c+t)=s\sum_{t\in\mathbb{Z}}e^{-\pi s^2t^2}e^{2\pi ict}\in s[1-\eta(s),1+\eta(s)].
```

Write $\eta=\eta(\sigma)$ and $\eta'=\eta(\sigma/\sqrt{2})$. On its support, $`P_v(x)=\prod_{j<3}\rho_{\sigma}(x_j/\beta)/Z_j`$, where each normalizing sum $Z_j$ lies in $\sigma[1-\eta,1+\eta]$.

(a) Both sums are supported on $`\{y:\mathrm{val}(y)=v_1+v_2\}`$. For such a $y$ and any $x$ with $\mathrm{val}(x)=v_1$, the difference $y-x$ is in the support of $`P_{v_2}`$, and $`\Pr[y]=\sum_xP_{v_1}(x)P_{v_2}(y-x)`$. From $a^2+(b-a)^2=b^2/2+2(a-b/2)^2$ we get

```math
\rho_{\sigma}(a)\rho_{\sigma}(b-a)=\rho_{\sigma\sqrt{2}}(b)\,\rho_{\sigma/\sqrt{2}}(a-b/2).
```

Apply this to each of the three lower limbs. The first factor depends only on $y$, and the second leaves $`\sum_x\prod_{j<3}\rho_{\sigma/\sqrt{2}}((x_j-y_j/2)/\beta)`$. Sum over $x_2$ in its coset of $\beta\mathbb{Z}$ for fixed $(x_0,x_1)$, then over $x_1$, and then over $x_0$. Each sum lies in $(\sigma/\sqrt{2})[1-\eta',1+\eta']$. So

```math
\phi(y)\frac{(1-\eta')^3}{(1+\eta)^6}\le\Pr[y]\le\phi(y)\frac{(1+\eta')^3}{(1-\eta)^6},
```

where $`\phi(y)=(\sigma/\sqrt{2})^3\sigma^{-6}\prod_{j<3}\rho_{\sigma\sqrt{2}}(y_j/\beta)`$ does not depend on how the net is split. One distribution is thus at least $\xi$ times the other at every point, with $\xi=\big(\frac{1-\eta'}{1+\eta'}\big)^3\big(\frac{1-\eta}{1+\eta}\big)^6$, and their distance is at most $1-\xi$. Each factor $\frac{1-z}{1+z}$ lies in $[0,1]$ and is at least $1-2z$, so $1-\xi\le 6\eta'+12\eta$.

(b) On each side of zero, number the points of the coset with $|x_j|/\beta>128$ from $i=0$. Point $i$ has $|x_j|/\beta\ge 128+i$, and so has weight at most $`\rho_{\sigma}(128)e^{-256\pi i/\sigma^2}`$. Sum this series, divide by $Z_j$, and add over two sides and three limbs. If $|x_j|\le X$ for $`j<3`$, then $|x_3|\le|v|/\beta^3+X(\beta^{-1}+\beta^{-2}+\beta^{-3})\le 2^{19}+129\le X$. ∎

So a sampler's error $\tau$ is $\tau_0$ plus the error from its finite precision, which longer tables can make as small as we like.

### What the closer sees

We can now show that Bob learns only Alice's net. The proof pours the value of each of her leaves in turn into the first, and finds that he can hardly notice any one step.

**Lemma 5 (one part).** Let $u\ge 1$, $|v_i|\le 2^{67}$ and $`V=\sum_{i\le u}v_i`$. Let $\mathcal{R}$ be the distribution of $(cv_1,\ldots,cv_u,\sum r_i,\sum x_i)$ under $\mathsf{Com}$. Let $\mathcal{I}$ be the distribution in which the commitments are uniform, and the sum is drawn from $`J_{u,V}`$ conditioned on them (or arbitrarily, if they have probability zero). For every $K$,

```math
\mathrm{SD}(\mathcal{R},\mathcal{I})\le u\tau+(u-1)(2\varepsilon_2+\gamma)+u\varepsilon_1.
```

The commitments alone are within $u\varepsilon_1$ of uniform, for any distribution of the $x_i$ that is independent of the $r_i$.

*Proof.* For the last claim, fix all the $x_i$. Each $cv_i$ is then a shift of $Kr_i$, and these are independent.

For the first, replace each output of the sampler by a sample from $`P_{v_i}`$, at a total cost of $u\tau$. Then make $u-1$ moves, where move $j$ replaces the values $(z,v_j)$ at positions 1 and $j$ by $(z+v_j,0)$. To bound one move, fix all other openings, and put $\varsigma=r_1+r_j$ and $y=x_1+x_j$. The whole tuple is a function of the fixed data and $(\varsigma,cv_1,y)$, because $cv_j=K\varsigma+(0,y)-cv_1$.

The pair $(\varsigma,Kr_1)$ is independent of $(x_1,x_j)$. Replace it by $(\varsigma,U)$, at cost $\varepsilon_2$. Now $cv_1$ is uniform and independent of $(\varsigma,y)$, so the values enter only through the distribution of $y$. Change them at cost $\gamma$ by Lemma 4(a), which needs no bound on the values, and undo the replacement at cost $\varepsilon_2$.

After all the moves, the distribution is $`J_{u,V}`$. Finally, $`J_{u,V}`$ and $\mathcal{I}$ draw the sum in the same way given the commitments. Their distance is therefore the distance between their commitments, at most $u\varepsilon_1$. ∎

Atomicity rests on a simpler fact: $Kr$ is too short to determine $r$.

**Lemma 6 (guessing).** Fix $K$. Given a random variable $\omega$, let $r$ be uniform on a set $`Z_{\omega}`$. For every function $\psi$, we have $`\Pr[\psi(\omega,Kr)=r]\le\mathbb{E}\min(1,2^L/|Z_{\omega}|)`$.

*Proof.* For fixed $\omega$, each of the $2^L$ values $z$ names at most one $r$ with $Kr=z$ and $\psi(\omega,z)=r$. ∎

### The hedged tape

**Lemma 7 (hedged tape).** (a) If $(t,\varrho)$ is uniform given $k$, the view and the past, then $\mathrm{rand}$ is exactly uniform given these, for any functions $F$ and $U$.

(b) Let each key have independent random functions $F$ and $U$ of its own, and let $n_r$ tuples of key, view, $t$ and $\varrho$ be chosen adaptively, from earlier values of $\mathrm{rand}$ and independent randomness. Equal tuples give equal values of $\mathrm{rand}$, and the values for distinct tuples are jointly within $`n_r^2\,2^{-\lambda-1}`$ of fresh independent uniform strings.

*Proof.* (a) Put $\varrho'=\varrho\oplus U_k(t)$. The map $(t,\varrho)\mapsto(t,\varrho')$ is a bijection, so $t$ is uniform given $\varrho'$. And $\mathrm{rand}$ is $t$ shifted by a function of $\varrho'$.

(b) Compare with the process that answers each new tuple with a fresh uniform string. A new input to $F$ gives a fresh uniform mask, so the two are identical until two distinct tuples give the same $F$ the same input $(\mathrm{view},\varrho')$. In the second process, the tuples are independent of the functions $U$. Two tuples with different keys or views, or with $t=\tilde{t}$ and $\varrho\ne\tilde{\varrho}$, do not collide. Otherwise $t\ne\tilde{t}$, and they collide if $U(t)\oplus U(\tilde{t})=\varrho\oplus\tilde{\varrho}$, which has probability $2^{-\lambda}$. Add over all pairs. ∎

## E. Theorems

### Balance

The leaves give one opening of a sum, and its close gives another. If the two use different randomness, their difference solves SIS. If they use the same randomness, they hold the same value.

**Theorem 1 (balance).** Assume (W), and let $K$ be uniform. An attacker $\mathcal{A}$ wins the balance game with probability at most $`\varepsilon_x+\mathrm{SIS}_{\infty}(N;t_x+O(nm))`$.

*Proof.* The reduction receives $A$, samples the last row of $\hat{K}$, and runs the extractor on $\mathcal{A}$. Suppose that extraction succeeds. Each input of each close occurs in the statement of one leaf or one lower transfer close, whose witness gives a pair $(r,x)$ that satisfies $\mathsf{Open}$.

Fix a close whose $n'\le N$ inputs have the openings $(r_i,x_i)$. Let its witness be $(S,k)$, and let $u$ be $\mathrm{lim}(b)$ at the root and $`x^{*}`$ at a transfer. Put $y=\sum_ir_i-S$. Then $Ay=\mathrm{top}(C)-\mathrm{top}(C)=0$, and $`\Vert y\Vert_{\infty}\le N`$ because both terms of $y$ lie in $`\{0,\ldots,N\}^m`$. If $y\ne 0$ at some close, the reduction outputs it.

Otherwise, at every close the last four rows give $\sum_ix_i-u-\Lambda k\equiv 0\pmod q$. The entries on the left are at most $`(N+1)X+(\beta+1)k_b<q`$ in size, so they vanish over the integers, and $\sum_i\mathrm{val}(x_i)=\mathrm{val}(u)$. Add these equations over all closes. Each $`\mathrm{val}(x^{*})`$ appears once on each side, with the same extracted $`x^{*}`$, and cancels. What remains is $\sum_iv(w_i)=b$. ∎

The reduction uses no oracle of its own, which is why it works for quantum attackers whenever the extractor does. It also needs no tighter range for $S$ than $`\{0,\ldots,N\}`$. So when $N+1$ is a power of two, a close with $n'$ inputs may simply give each entry $\lceil\log_2(n'+1)\rceil$ bits. The number $n'$ is public, and then joins the statement.

### Hiding

Once the proofs are simulated, the secret openings of a part reach the attacker only through its commitments and its part sum. Lemma 5 covers exactly these, so we apply it to one part after another.

**Theorem 2 (hiding).** For every $K$, an attacker $\mathcal{A}$ distinguishes $\mathsf{Real}$ from $\mathsf{Ideal}$ with advantage at most $`\varepsilon_{zk}+h(\delta(K)+\tau)`$. If it never calls $\mathsf{Show}$, the bound is $`\varepsilon_{zk}+h\varepsilon_1(K)`$. Given $h$, the number of calls to $\mathsf{Prove}$, $\mathsf{Show}$ and $\mathsf{Close}$ enters only $`\varepsilon_{zk}`$.

*Proof.* Let $\mathsf{H}$ be $\mathsf{Real}$ with simulated proofs. All statements are true by Lemma 1, so this step costs $`\varepsilon_{zk}`$. In $\mathsf{H}$, refusals depend only on values and the attacker's data, statements are functions of commitments and requests, and the value of each $`cv^{*}`$ is a function of values and $X'$. So the game uses the $(r_i,x_i)$ at the unopened indices of a part only through the tuple of Lemma 5. That tuple is drawn when the part is created, independently of the past given the request.

Let $`\mathsf{H}_t`$ draw the tuple from $\mathcal{R}$ for the first $t$ parts, and from $\mathcal{I}$ for later ones. There are at most $h$ parts, so $`\mathsf{H}_h=\mathsf{H}`$. The games $`\mathsf{H}_t`$ and $`\mathsf{H}_{t-1}`$ both equal $\mathsf{H}$ until part $t$ is requested, and afterwards apply the same random process to its tuple. So their distance is at most $`\mathbb{E}_{\mathsf{H}}[u_t]\cdot(\delta+\tau)`$, where $u_t$ counts the unopened indices of part $t$. Since $\sum_tu_t\le h$ in every run of $\mathsf{H}$, the total is at most $h(\delta+\tau)$.

In $`\mathsf{H}_0`$, only $\mathsf{Show}$ reads the sum of a part. So the sum can be drawn at that moment, and this is $\mathsf{Ideal}$. Without $\mathsf{Show}$, use the last claim of Lemma 5 instead. ∎

The guarantee is relative to the leakage. The descriptors bind the values, and hiding them is the job of the surrounding protocol. The theorem says that commitments, part sums and proofs add nothing more, since $\mathsf{Ideal}$ makes them from the leakage alone. If zero knowledge is statistical, this holds however long the attacker computes, for a bounded number of queries to the oracle of the proofs.

To combine the theorem with descriptors that hide only computationally, we need an efficient ideal game. Give each part with $f=0$ uniform commitments, and draw the tuple of each part with $f=1$ from $`J_{u,V}`$ when it is created, with $\mathsf{Samp}$ in place of the exact distributions. The sampler needs nets of size at most $2^{67}$, which holds if $N\le 4096$. The proof of Lemma 5 passes through $`J_{u,V}`$, so the bound becomes $`\varepsilon_{zk}+h(\delta(K)+2\tau)`$. The leakage then holds the net of every part with $f=1$, shown or not.

Apart from the one step from $\mathsf{Real}$ to $\mathsf{H}$, the proof only compares distributions of classical strings. So the theorem holds for a quantum attacker who calls the four oracles classically, whenever zero knowledge does.

### Atomicity

To close a sum that includes an honest commitment, an attacker must in effect supply randomness for that commitment. Very many vectors would fit, and $Kr$ is too short to say which one the honest party chose. So the attacker either supplies a different one, which solves SIS, or has guessed $r$.

**Theorem 3 (atomicity).** For uniform $K$, an attacker $\mathcal{A}$ wins the atomicity game with probability at most

```math
\varepsilon_{zk}+\varepsilon_{se}+\mathrm{SIS}_{\infty}(N;t_{se}+O(nm))+h(2^{L-m}+g).
```

For an adaptive choice of the shown parts, set all flags to 1. Let (a′) be event (a) for a part on which $\mathsf{Show}$ was never called, in place of a part with $f=0$. The probability of "(a′) or (b)" is at most the same bound if the extractor is straight-line. Otherwise it is at most that bound with $`\varepsilon_{se}`$ and the SIS term multiplied by $h+1$.

*Proof.* The challenger can decide efficiently whether $\mathcal{A}$ has won, so we pass to the game $\mathsf{H}$ with simulated proofs, at cost $`\varepsilon_{zk}`$. Let the machine $M$ run $\mathcal{A}$ and the challenger of $\mathsf{H}$. It outputs, with their proofs, all statements of an accepted bundle on which $\mathsf{Sim}$ was not called, and we apply the extractor to it.

A rerun must not expose an opening that the main run kept secret. So $M$ takes the randomness of each new part from a private random function of the whole history of messages, this request included. The function is part of the tape of $M$, and the reduction samples it lazily. Within one run the histories are distinct, so this is still $\mathsf{H}$. In a rerun, a part created after the same history is the same part, with the same values, set $O$, flag and randomness. After any other history, its randomness is independent.

*A short vector.* Suppose that $\mathcal{A}$ wins and extraction succeeds, and let $c$ be the first close at which it wins. A simulated leaf statement holds an honest $cv$, and a simulated transfer statement holds an honest $`cv^{*}`$. So each input of $c$ that is not honest comes from a statement that was never simulated, and we have extracted a binary $r'$ for which $Ar'$ is its top block.

We also have an $`S\in\{0,\ldots,N\}^m`$ with $AS=\mathrm{top}(C)$. If $c$ is fresh, $S$ is extracted, and we put $S_0=S$. If $c$ is reused, we take $S=\sum_Jr_i+R'$ from the first call that ran the prover on that statement, which qualifies by Lemma 1, and put $S_0=R'$. Now let

```math
y=\sum_i\mu_ir_i+\sum r'-S.
```

The two sums hold at most $N$ binary vectors between them, so $`\Vert y\Vert_{\infty}\le N`$. And $Ay=0$, because the verifier computed $C$ as the sum of the inputs. A reduction that embeds $A$ and runs the whole experiment knows every $r_i$, so it solves SIS if $y\ne 0$.

If $y=0$, then $\sum_i\nu_ir_i=\Gamma$, where $\Gamma=S_0-\sum r'$ is computed from the extractor's output and the requests of $\mathcal{A}$. We turn this equation into a guess of some $r_i$. Fix $K$ and an index $i\le h$ of the main run.

*Case (a).* Let $\omega$ be all the randomness of the experiment except $r_i$. Whether $i$ is unopened with flag 0 is decided before $r_i$ is drawn. If it is, every run uses $r_i$ only through $cv_i=Kr_i+(0,x_i)$. When $\nu_i\ne 0$, the vector $`(\Gamma-\sum_{j\ne i}\nu_jr_j)/\nu_i`$ is then a function of $(\omega,Kr_i)$ that equals $r_i$. By Lemma 6, this has probability at most $2^{L-m}$.

*Case (b).* If $\nu$ is not constant on the unopened indices of a part, then $\nu_i\ne\nu_j$ for some unopened $i$ and the next unopened index $j$ of that part. So $i$ determines $j$ when the part is created. Let $\omega$ be all the randomness except $(r_i,r_j)$, together with $\varsigma=r_i+r_j$. Given $\omega$, the vector $r_i$ is uniform on the cube $`Z_{\varsigma}`$ from the proof of Lemma 3, of size $2^W$. Every run uses the pair only through $cv_i$, $cv_j=K\varsigma-Kr_i+(0,x_j)$ and the part sum, which are all functions of $(\omega,Kr_i)$. Solving

```math
\nu_ir_i+\nu_j(\varsigma-r_i)=\Gamma-\sum_{l\ne i,j}\nu_lr_l
```

gives $r_i$ as such a function too. By Lemma 6, this has probability at most $g$. Adding both cases over $i\le h$ gives the bound.

*Adaptive showing.* A straight-line extractor has only one run. For (a′), let the guessing function give up if $\mathsf{Show}$ is called on the part of $i$, which does not happen in that event. For any other extractor, pass to $\mathsf{H}$ once. Let $`\mathcal{A}_t`$ run $\mathcal{A}$, set the flag of part $t$ to 0, and halt without output if $\mathcal{A}$ calls $\mathsf{Show}(t)$. Event (a′) for part $t$ has the same probability as event (a) for $`\mathcal{A}_t`$. We apply the argument to $`\mathcal{A}_t`$ for each of at most $h$ parts, and once more to $\mathcal{A}$ for (b). Each time costs $`\varepsilon_{se}`$ and the SIS term. The guesses for $`\mathcal{A}_t`$ concern only the $u_t$ unopened indices of part $t$, and cost $`\mathbb{E}[u_t]\,2^{L-m}`$. Until that part is created, $`\mathcal{A}_t`$ runs as $\mathcal{A}$ does, so these costs add up to at most $h2^{L-m}$. ∎

With a straight-line extractor, the theorem, adaptive showing included, also holds for a quantum attacker who calls the four oracles classically, if zero knowledge, simulation extraction and SIS hold against quantum algorithms, and the extractor leaves the distribution of the run unchanged. There is one run, so $M$ needs no private random function. The attacker, the oracle of the proofs, $\mathsf{Sim}$ and the extractor exchange only classical strings with the challenger. By [the one-run lift](../../12-quantum-proofs.md#the-one-run-lift), together they act as a random deterministic strategy that is independent of the $r_i$, and we put that strategy in $\omega$. Lemma 6 does not limit the time of $\psi$, so the guessing steps go through. We have no such extractor for the proof of Section G.

The theorem protects commitments, and through them the proofs of honest leaves. Whoever holds a part sum can close the whole part under another sighash without winning this game, and whoever knows a leaf's witness $w$ can commit and prove afresh under the same descriptor. The authorizations on the leaves prevent both, and indeed they keep any honest leaf out of a foreign transaction. Theorem 3 says what the close achieves without their help.

### Bad randomness

Now let the attacker be the random generator. The game $\mathsf{Real}'$ is $\mathsf{Real}$, except that each call to $\mathsf{Part}$, $\mathsf{Prove}$ or $\mathsf{Close}$ names one of $n_k$ independent secret keys and supplies the tape $(t,\varrho)$, of the length that the view fixes. The call runs on the randomness that the hedging rule gives, with the flag $f$ in the view. A restart counter is one more argument, held in the view. If a call that creates commitments is repeated, with the same key, arguments and tape, it refers to the same part and indices. The game covers clones of a machine, which share a key, and rollbacks, which repeat all or part of a tape. The game $\mathsf{Ideal}'$ is $\mathsf{Ideal}$, except that it answers repeated calls from a cache and makes no other use of keys and tapes.

**Theorem 4 (bad randomness).** For $n_r$ calls, Theorems 2 and 3 hold for $\mathsf{Real}'$ and $\mathsf{Ideal}'$ with the term

```math
n_k\varepsilon_{prf}+n_r^2\,2^{-\lambda-1}+h^2(2^{-L}+\varepsilon_1(K))
```

added once to each bound, and averaged over $K$ for Theorem 3. The leakage now also includes which calls are exact repeats. The bounds still hold if there are further keys, known to the attacker, under which every call draws a secret uniform tape and counts as new. If all keys are of this kind, the game equals $\mathsf{Real}$ for any functions $F$ and $U$.

*Proof.* Calls under a known key have exactly uniform randomness by Lemma 7(a), applied call by call. This gives the last sentence. For the secret keys, replace $(F_k,U_k)$ by random functions, key by key. We may do so because the keys occur nowhere else, once their derivation from a seed is idealized (Section A). Views and tapes are functions of earlier values of $\mathrm{rand}$ and of the randomness of $\mathcal{A}$, the oracle and the other calls. So Lemma 7(b) lets us give fresh uniform randomness to each distinct tuple of key, view and tape.

A repeated call has the same tuple. It returns the same answer, because the algorithms are deterministic given their randomness and the oracle. Conversely, take two calls with the same tuple. For $\mathsf{Part}$, the view holds all the arguments. For $\mathsf{Prove}$, it holds $a$, $w$ and $cv_i$. For $\mathsf{Close}$, it holds $sh$, $out$, $f$, $G$ and the commitments $`(cv_i)_{i\in J}`$, marked as honest in origin. So the calls are equal unless $`cv_i=cv_{i'}`$ for some $i\ne i'$.

Until such a collision, every new index has a fresh uniform $r$, and so hits a given commitment with probability at most $2^{-L}+\varepsilon_1(K)$. If there is no collision, the game is $\mathsf{Real}$, played by a wrapper of $\mathcal{A}$ that drops the tapes and answers repeats from a cache. Apply Theorems 2 and 3 to the wrapper. ∎

The calls reach $F$ and $U$ only on classical inputs. A quantum attacker, the oracle of the proofs and the honest algorithms form one process that sends tuples and receives values of $\mathrm{rand}$, and an unbounded classical process with random coins gives these strings the same distribution. Lemma 7(b) does not limit time, so it still applies. The theorem therefore holds for a quantum attacker whose calls are classical wherever Theorems 2 and 3 do, with $`\varepsilon_{prf}`$ taken over quantum distinguishers that query classically. If $F$ and $U$ are domains of a random oracle under a 256-bit key, $`\varepsilon_{prf}`$ is about $T2^{-256}$ for $T$ classical queries to that oracle, and of order $T^22^{-256}$ for quantum ones.

The theorem is stated for one setting of the proofs. With several, the setting becomes one more argument in the view, and the errors of the proofs are taken over all the systems used. A setting that is represented by a digest adds a term for collisions. A party that keeps no flags is covered with all flags set to 1.

The games keep the channel ideal. A real channel encrypts under the recipient's authenticated key, and an attacker who chose the coins of that encryption could read every opening and part sum. This is why encryption, with whatever authenticates the message, is a request under the rule. The long-term keys of the channel, like $k$, must not come from the failing generator, and a wallet derives them from its seed. The view of an encryption holds all its arguments, so with these requests counted in $n_r$, the same step of the proof gives each distinct one fresh uniform coins. What remains is the usual computational error of the channel with good keys and coins, for up to $n_r$ messages, which is added to each bound. An eavesdropper also sees exact repeats. The coins behind descriptors, notes and authorizations are outside the rule. If they are weak, the public data may reveal the values by itself.

Hedging needs either a good tape or a secret key, and promises nothing against an attacker who both controls the generator and knows $k$. A seeded generator, such as an operating system's, gives only computational hiding. Statistical hiding needs $m$ true random bits per commitment (1.4 kB in the smaller set), the sampler's bits, the salt, and the whole tape of each proof. The root close of Section G masks 134 ring elements, or 8,576 coefficients, in each try. That is 137 kB if we allow 128 bits for each, and a proof takes eight tries on average. The tape is drawn in advance and must cover every try that the prover is allowed, so it runs to megabytes.

## F. The scheme in use

### Nothing needs to be remembered

Notes never depend on $(r,x)$, so openings and tapes are only a cache. A party that loses them commits to its part afresh, and the leaves and closes are proved again under the same descriptors and sighash. This needs the witnesses $w$, which the commitment scheme does not hold. If the wallet cannot recompute them from its seed and the descriptors, it starts over with new descriptors and signatures.

One might expect a wallet to need memory for the rule that each commitment appears in only one shown sum. But the view holds the whole of $(P,O)$, and the part sum is a function of the key, the view and the tape. So regrouping the leaves changes the commitments, even on a repeated tape. The wallet need only store each cached opening with its $(P,O)$ and its flag, if it keeps one, and drop the opening if those are missing.

### Who sees what

A reader of the chain sees the leaves' public data, their number $n$, the balance $b$, a tree that depends only on $n$ and, if the fee is in a leaf, which leaf that is. The grouping into parts enters no statement, and in $\mathsf{Real}$ the commitments of a part of $p$ leaves have the same distribution as those of $p$ parts of one leaf. The grouping stays hidden, though, only if every leaf has its own authorization and there is one prescribed way to split actions into leaves. For example, a payer who acts alone could put everything in one large leaf and prove $v(w)=b$, with no commitment at all. If wallets were free to do so, several small leaves would mark a bundle as joint.

Someone who sees several versions of a bundle off chain learns the balance of each, and can link the proofs of one leaf by their descriptor. When a part is committed afresh, all its commitments change together, so this observer also learns which leaves form the part. Someone who records the private channels is kept out only by their encryption. The nets sent to a closer, and the single openings sent to a trusted closer or a hired prover, rest on the KEM.

The closer learns the net of every part that it is shown, even in abandoned attempts, and it can subtract. If Alice shows a part of three leaves and later regroups to show two of them, Bob knows the value of the third. In a tree, a closer at an upper level learns the net of each group below it, whether or not the parts in that group are shown. When $n\equiv 1\pmod N$, the last group is a single leaf. Even an honest closer reveals something: a party who chooses $X'$ and $b$ can test a guess at the honest net, by seeing whether the root close is refused.

### Bundles of more than one group

A part that is shown to a distrusted closer must lie in one group of the tree, but the sorted descriptors decide the groups. With $N=7$ and uniform positions, [we compute](../../code/commitments/lattice-value-commitment/params.py) that a part of two leaves is split with probability $1/4$ at $n=8$, $7/13$ at $n=14$ and $7/8$ at $n=49$. Its owner must then commit afresh, group by group, once the positions are known, and reveals the net of each piece.

A larger arity postpones the problem, and looped pads avoid it by giving up addition. We leave open whether commitments that add can hide the grouping for $n>N$ and still let parties prove their leaves before the bundle is put together.

### What goes wrong without the rules

Several rules of Section B look fussy until we drop one and attack our own scheme.

- Without the range on the carries $k$, the values need balance only modulo $q$, so a close can create $q$ units. Without the range on $S$, linear algebra opens a sum to any value.
- Suppose that a party shows the overlapping sums $`r_1+r_2,\ldots,r_1+r_{j+1}`$. A bit of $r_1$ stays unknown only where all $j$ sums are 1, which leaves about $m/2^j$ bits. In the smaller set, seven sums leave about 87. Elimination on the 128 rows of $A$ finds those, and so opens the commitment.
- If the randomness were derived from the note alone, an output and its later spend would share $r$, and their commitments would link them. Under the hedging rule they have different descriptors, and so different views.
- With the simpler rule $\mathrm{rand}=t\oplus F_k(\mathrm{view})$, restoring a snapshot taken halfway through drawing the bits for $r$ gives two commitments that share half of $r$. Our proofs need the two to be equal or independent.

### Keeping the commitments off chain

We sketch a variant. A *block proof*, which replaces all the proofs in a block, could hide the commitments, but it must then do the validators' work. Its relation makes every check of the verifier of Section B: it builds the tree from $n$, uses each $cv$ and $`cv^{*}`$ once, adds at most $N$ inputs for each close, and takes $b$, $sh$, the descriptors, the data $a$ and the fee from the public data. A prover who could choose the list of inputs would create value by omitting an output or repeating a spend. If the extractor returns exact witnesses for the leaves and closes on the same commitments, the proof of Theorem 1 applies bundle by bundle, with the error and time of extraction from the whole block, and a term for collisions if commitments are matched through digests. The atomicity game reads the commitments of the bundle, so a version of Theorem 3 for hidden commitments is an open problem.

## G. Parameters

Both sets use the prime $q=67{,}694{,}954{,}581$, which is 5 modulo 8. It has $\log_2q=35.978$, so an entry is sent in 36 bits. This is the modulus of the lattice proof that we use below. We [compute](../../code/commitments/lattice-value-commitment/params.py) the following bounds with exact binomial sums, taking $a=64$ in Lemma 3 and rounding the exponents up.

| | Smaller set | Larger set |
|-|-|-|
| Rank $\kappa$; arity $N$ | 2; 7 | 3; 15 |
| Random bits $m$ | 11,072 | 16,704 |
| Gaussian width $\sigma$ | 7.8 | 10.8 |
| Commitment: bits $L$; bytes | 4,749; 594 | 7,052; 882 |
| Hiding from the closer, $\varepsilon_2$, on average over keys | $2^{-165}$ | $2^{-296}$ |
| The same for all but a fraction $2^{-63}$ of keys | $2^{-135}$ | $2^{-262}$ |
| Error from the limbs, $\gamma$ | $2^{-134.2}$ | $2^{-260.7}$ |
| Probability $\tau_0$ of an oversized limb | $2^{-1220}$ | $2^{-637}$ |
| Probability $g$ that the closer guesses $r$ | $2^{-166}$ | $2^{-298}$ |

Against an outsider, the errors are far smaller: both sets have $`\varepsilon_1<2^{-3000}`$ and $`2^{L-m}<2^{-6000}`$. So with salts of $\lambda=256$ bits, Theorem 4 adds at most $`n_k\varepsilon_{prf}+n_r^2\,2^{-257}+h^2\,2^{-3000}`$. Condition (W) holds with room to spare, since its left side is below $2^{27.1}$ in the smaller set and $2^{28.1}$ in the larger, and one bit more with limbs and carries widened to whole bits.

### Lattice sizes

We measure an SIS instance by the BKZ block size that lattice reduction needs. Let the matrix have $n_A$ rows modulo $q$, which is $64\kappa$ for $A$. On $d'$ of its columns, BKZ with block size $\mathsf{b}$ is expected to find a kernel vector of length $\mathrm{rhf}(\mathsf{b})^{d'}q^{n_A/d'}$, where the root Hermite factor is

```math
\mathrm{rhf}(\mathsf{b})=\Big(\frac{\mathsf{b}}{2\pi e}(\pi\mathsf{b})^{1/\mathsf{b}}\Big)^{1/(2\mathsf{b}-2)}.
```

Our *Euclidean estimate* for the bound $N$ is the least $\mathsf{b}$ at which this length is at most $N\sqrt{d'}$ for some $d'$. That is the greatest length that a solution on $d'$ columns can have, so we count such a vector as a success even if some of its entries exceed $N$.

The estimate is 822 for the smaller set and 947 for the larger, somewhat below the 891 and 1,056 that the Dilithium specification's method gives in the maximum norm. By the [core-SVP estimate](../../conventions.md#lattices), 822 and 947 cost $2^{240}$ and $2^{277}$ classically.

Wide matrices like ours also admit [Wagner](https://doi.org/10.1007/3-540-45708-9_19)'s algorithm, which [Ducas, Engelberts and Loyer](https://eprint.iacr.org/2025/575) analyze for SIS in the maximum norm. [We estimate](../../code/commitments/lattice-value-commitment/wagner.py) its lists by the count of the [barriers for value commitments](value-commitment-barriers.md#sizes), with a limit on the number of levels from the length of the merged vector. If every entry of that vector may have size $N$, the lists have $2^{274}$ entries in the smaller set and $2^{351}$ in the larger. If the entries are Gaussian, they have $2^{343}$ and $2^{398}$. With quantum merging the first pair becomes $2^{257}$ and $2^{314}$, against a quantum cost of $2^{218}$ and $2^{251}$ for lattice reduction.

The rank decides how many terms we can afford. By the Euclidean estimate, rank 1 gives only 580 at arity 3. Rank 2 falls from 822 at arity 7 to 651 at arity 12 and 593 at arity 15, while rank 3 still gives 924 at arity 16.

### Witness bits

A leaf adds $m+100$ bits to its witness, not counting about 30 for the carries in $\mathrm{val}(x)=v(w)$. A root close with $N$ inputs has $m\log_2(N+1)+3\lceil\log_2(2k_b+1)\rceil$ bits, and a transfer close has the sum of the two. A tree has about $n/(N-1)$ closes. Four leaves and their close take 77.9 kbit in the smaller set. In the larger they take 134.1 kbit, or 117.4 with three-bit entries for $S$. These counts assume that the proof system works modulo our $q$. Otherwise each of the $\ell$ rows also needs a quotient in the witness.

A part sum for $p$ leaves takes $m\lceil\log_2(p+1)\rceil/8+14$ bytes. Its channel needs an authenticated key and a KEM ciphertext, which is 768 to 1,568 bytes with ML-KEM. In [our program](../../code/commitments/lattice-value-commitment/commit.c), check (G) on $N$ inputs takes [0.23 ms](../../code/commitments/lattice-value-commitment/commit_times.out) in the smaller set and 0.52 ms in the larger.

### Proof sizes and times

We [prove](../../code/commitments/lattice-value-commitment/proofs.cpp) the three relations of the smaller set with [our prover](../../code/quantum-proofs/quantum-lattice-fold-extraction/proof) for the four-round lattice proof of [quantum extraction for one lattice fold](../quantum-proofs/quantum-lattice-fold-extraction.md), in its form with commitments that are only binding, without the extra rows that its extraction from quantum provers needs. The proof holds its witness in three-bit entries. An entry of $S$ fills one, and so do three bits of $r$. Limbs and carries are widened to whole entries in the closes, which keeps the left side of (W) below $2^{30}$. For $\mathsf{Act}$ we take that page's payment of two inputs and two outputs, and replace its public fee by a commitment to the net value. The table gives [mean sizes](../../code/commitments/lattice-value-commitment/proofs.out) and [times on one core](../../code/commitments/lattice-value-commitment/proofs_times.out). The proving times are for the mean number of tries, and leave out computing the witness, which takes at most 0.1 ms for a close and 0.9 to 2.2 ms for the others. They also leave out expanding the keys, which is done once and takes 12 ms for a close.

| Proof | Entries | Size | Proving | Verifying |
|-|-|-|-|-|
| Root close | 11,084 | 38.2 kB | 21 ms | 3.1 ms |
| Transfer close | 14,811 | 42.0 kB | 19 ms | 3.5 ms |
| Payment; the same as a leaf | 147,173; 150,918 | 105.7; 105.7 kB | 47; 50 ms | 6.6; 7.8 ms |
| With that page's filler for encryption | 171,868; 175,622 | 111.4; 114.6 kB | 66; 68 ms | 10.8; 11.3 ms |

The commitment adds about 3,750 entries to a leaf. In the first pair they fit in the unused part of the witness table and cost no bytes. In the second they need one more row of the table, which costs 3.1 kB. The [shape of a close](../../code/commitments/lattice-value-commitment/close_shape.py) is chosen for the fewest bytes at eight tries. A closer's inputs come from parties that it does not trust, so its rejection step is sized for every witness in range. That of a leaf is sized only for a witness whose entries look uniform. A close must wait for the sighash, but can be proved while the parties sign.

The figures above measure the relations in one particular proof system. In that system, the assumptions of Section A are still hypotheses, simulation extraction and zero knowledge among them. Its extraction error has a separate Module-SIS term, sized for a block size of 638. With commitments that collapse, the payment of [the page on one fold](../quantum-proofs/quantum-lattice-fold-extraction.md) takes 44 rows in place of 24, and grows from 111 to 147 kB. The root close spends 12,096 bytes on its 24 rows, so twenty more would add about 10 kB to its commitments alone. That page's theorem then extracts from one proof, for $2^{31}$ to $2^{44}$ quantum queries at error parameters $2^{-20}$ to $1/2$, while Theorem 1 needs witnesses for all the proofs of a bundle.

The amount of blinding comes from an entropy count, which is an estimate, not a proof of zero knowledge. That count and the rejection step each aim at an error of about $2^{-128}$ per proof, which is above the $\delta$ of the smaller set. The $2^{-260}$ of the larger set would need a proof with other parameters, and entries of $S$ up to 15 do not fit in three bits. The prover expands a hash of a 32-byte tape, the statement and the witness, in place of the hedging rule of Section B, so its hiding is at best computational.

Four leaves put 2,376 bytes of commitments on chain, and the close comes on top, unless a block proof absorbs them as in Section F.

## H. Variants, baselines and barriers

### A trusted closer

More than half of $r$ is there to guard against the closer. If we trust the closer, we can shorten $r$ and drop the Gaussian limbs. The *narrow set* is the smaller set with $m=5{,}056$ and $x=\mathrm{lim}(v)$, for values and nets below $2^{63}$ in size, so that a closer refuses a larger total. Theorem 1, Theorem 2 without $\mathsf{Show}$ and case (a) of Theorem 3 never use the distribution of $x$, so they still hold, the last without the term $hg$. The refusal of a large total at a transfer joins the leakage. A party that sends a group of weight 256 or more can choose $X'$ so that this refusal compares the honest net with a threshold, and repeated requests then reveal that net. Now $2^{L-m}\le 2^{-306}$, and $\varepsilon_1$ is at most $2^{-154}$ on average and $2^{-122}$ for all but a fraction $2^{-63}$ of keys. But $g$ is close to 1, so we must count the closer as knowing every value, and as able to split a part.

Such a closer has no need of addition, since it can open the commitments one by one. For a commitment that does not add, multiply the bits of the message and of the randomness by a uniform matrix modulo $q$. Two different openings then solve SIS with bound 1, so far fewer rows suffice. With 37, 47 and 54 rows, the Euclidean estimate gives block sizes of 654, 831 and 953. We use 47 rows to match the block size of the smaller set, and 54 to match that of the larger. The comparisons below match the two kinds of commitment by this estimate alone.

With 47 rows, the commitment has 1,691 bits. An opening with 256 more random bits than that, and a 64-bit value, takes 2.01 kbit, once in the leaf and once in the close. So $n\le 7$ leaves and a close with room for seven take $2.01n+14.1$ kbit, against $5.16n+15.2$ for the narrow set ([computed](../../code/commitments/lattice-value-commitment/params.py) with the other figures of this section). These openings hide less well, with error $2^{-129}$ on average, but matching the narrow set takes only 51 more bits in each. This simple scheme also suffices whenever each party has just one leaf, since its net is then its only value.

### Looped pads

Even a distrusted closer can do without addition. Return to Alice, whose leaves hold $10$ and $-7$. She draws two random pads $s_1$ and $s_2$, and commits to the padded values $10+s_2-s_1$ and $-7+s_1-s_2$. Bob may open both, since each is uniform and together they give only her net of 3. It remains to force the pads to cancel, without showing them to Bob. So Alice also commits to each pad, and we call that commitment a *link*. A leaf has an incoming link, for the pad that it adds, and an outgoing link, for the pad that it subtracts. The close checks that the links match up.

In general, let $\mathsf{Cm}$ map a message and $m_c$ random bits to one of $2^{L_c}$ values, under a key $K$, and let its output on any message be within statistical distance $\varepsilon_c(K)$ of uniform. Let $\mathrm{CR}(t)$ be the best probability with which an algorithm of expected time $t$, given a uniform key, finds two different pairs of message and randomness with the same output. For the commitment above, this is SIS with bound 1. There a message is a string of bits, which the proofs check to be bits: 72 for a pad or a padded value, and 36 for each entry of a link. A short message is filled with zeros. Parties and proofs open and match links modulo $q$. Put $M_0=2^{72}$.

Number the leaves of a part $1,\ldots,p$, with $p\le 4096$, those of $O$ first and each kind sorted by descriptor, and read the indices cyclically. The party draws uniform pads $`s_i\in\mathbb{Z}_{M_0}`$ and randomness $\zeta_i$ and $r_i$, and puts

```math
l_i=\mathsf{Cm}(s_i;\zeta_i),\qquad z_i=v_i+s_{i-1}-s_i\bmod M_0,\qquad cv_i=\mathsf{Cm}(z_i,l_{i-1},l_i;r_i).
```

Leaf $i$ proves $\mathsf{Act}$, the openings of $`l_{i-1}`$, $l_i$ and $cv_i$, and the equation for $z_i$ with $v_i=v(w)$. A hired prover gets these three openings. The closer receives the opening $`(z_i,l_{i-1},l_i;r_i)`$ of every $cv_i$ of a part. As with check (G), it first checks each received group by itself: the openings must be valid, and the incoming links must be a permutation of the outgoing ones. The verifier lists the commitments of all the bundle's leaves, each once, and requires $n\le 4096$ and $`|b|<2^{63}`$. A single close then has the statement $(sh,b,cv_1,\ldots,cv_n)$. It opens all the commitments, and proves that $\sum_iz_i\equiv b\pmod{M_0}$ and that the incoming links are a permutation of the outgoing ones.

The games of Section C carry over, with $h$ counting the $cv_i$. $\mathsf{Part}$ returns the commitments and the three openings for each $i\in O$, and $\mathsf{Show}$ returns the openings of all the commitments of a part. $\mathsf{Close}$ takes a balance $b$, a union $J$ of whole parts and a foreign group $G$ of commitments with openings, at most 4,096 in all. It refuses unless $G$ passes the check and $`\sum_Jv_i+\sum_Gz'\equiv b\pmod{M_0}`$.

A link is *inner* if the leaves at both of its ends are unopened. Since $O$ is consecutive, the $u$ unopened leaves of a part lie on one arc or fill the loop, joined by at most $u$ inner links. The pads of the other links are known to the attacker, so the sum of the $z_i$ over the unopened leaves is a function of these pads and the net of those leaves. In $\mathsf{Ideal}$, proofs are simulated and unopened commitments are uniform. Their openings are drawn at the first $\mathsf{Show}$, conditioned on the commitments, from the distribution $\mathcal{U}$ in which the $z_i$ are uniform with that sum, and the inner links and the $r_i$ are uniform.

**Proposition 1 (looped pads).** The key $K$ is a constant of consensus, uniform in (a) and (c).

(a) An attacker wins the balance game with probability at most $\varepsilon_x+\mathrm{CR}(t')$, where $t'$ is $t_x$ plus the time to compare the openings.

(b) For every $K$, it distinguishes $\mathsf{Real}$ from $\mathsf{Ideal}$ with advantage at most $`\varepsilon_{zk}+2h\varepsilon_c(K)`$.

(c) It wins the atomicity game with probability at most $`\varepsilon_{zk}+\varepsilon_{se}+\mathrm{CR}(t'')+2h2^{L_c-m_c}+h^22^{-m_c}`$, where $t''$ is $`t_{se}`$ plus that time. The statement of Theorem 3 on adaptive showing holds with $\mathrm{CR}$ for the SIS term.

(d) Under the hedging rule, (b) and (c) hold as in Theorem 4, with $L_c$ and $\varepsilon_c$ for $L$ and $\varepsilon_1$.

*Proof.* (a) Each $cv_i$ has one extracted message from its leaf and one from the close, and each matched link has one from the leaf at either end. If any of these pairs differs, we have a collision. Otherwise the pads cancel, and $\sum_iv_i\equiv b\pmod{M_0}$. Since $`|\sum_iv_i-b|<2^{68}`$, the two are equal.

(b) The pads and links of whole parts cancel, so every statement proved is true, and refusals depend only on values and the attacker's data. Simulate the proofs. Fix a part, and fix what is returned for $O$. The game now uses its other secrets only through the unopened commitments and their openings. The randomness $\zeta_i$ of an inner link enters only $l_i$, so we replace $l_i$ by a uniform value at cost $\varepsilon_c$. The inner pads then enter only the $z_i$, which are uniform given their sum. This is $\mathcal{U}$. Under $\mathcal{U}$ the commitments are within $u\varepsilon_c$ of uniform, since the $r_i$ are independent of the messages. So each part costs at most $2u\varepsilon_c$, and the hybrid over parts is that of Theorem 2.

(c) Pass to simulated proofs, and build $M$ as in the proof of Theorem 3. The reduction runs the whole experiment, knows every honest opening, and outputs any collision that it meets. Two honest commitments or two honest links of the main run have equal randomness with probability at most $h^22^{-m_c}$. Suppose that $\mathcal{A}$ wins, extraction succeeds, no collision is met, and no randomness is equal. Then the honest commitments are distinct, and so are the honest links.

Let $T$ be the list of all inputs if the close is fresh, with the extracted openings. If it is reused, let $T$ be the group $G$ of the first call, with the openings that $\mathcal{A}$ supplied. Either way, $\nu_i$ counts the copies of $cv_i$ in $T$, each such copy has the honest opening, and the incoming links of $T$ are a permutation of the outgoing ones.

In case (a), $T$ holds $r_i$ for an unopened $i$ with flag 0, and every run uses $r_i$ only through $cv_i$. The proof of Lemma 6 uses only the number of outputs, so this has probability at most $2^{L_c-m_c}$ for each $i$. In case (b), some inner link $l_i$ joins two leaves with $`\nu_i\ne\nu_{i+1}`$. Honest inputs put it in $T$ $\nu_i$ times as outgoing and $`\nu_{i+1}`$ times as incoming, so an input that is not honest has it in its message. The leaf statement of that input was never simulated. Its extracted witness has the same message, and opens $l_i$ to $(s_i,\zeta_i)$. Every run uses $\zeta_i$ only through $l_i$, so this too has probability at most $2^{L_c-m_c}$ for each $i$. Adaptive showing is handled as in Theorem 3.

(d) The order of the loop is a function of $(P,O)$, and the proof of Theorem 4 uses the commitments only through the probability that a fresh one hits a given value. ∎

The proposition counts all hired provers of a part as one coalition with the closer. If only some of them collude, each cuts the loop at its leaf. With the provers of leaves 1 and 3, the closer learns the value of leaf 2. The distribution of commitments that add does not depend on $O$, so Theorem 2 applies with $O$ the set of corrupt provers, and such a coalition learns only the net of all the other leaves.

For the costs, let $\mathsf{Cm}$ be the commitment with 47 rows, now with 2,076 random bits, so that $2^{L_c-m_c}\le 2^{-385}$, and $\varepsilon_c\le 2^{-161}$ for all but a fraction $2^{-63}$ of keys. A leaf adds 9.8 kbit to its witness and sends the closer 692 bytes. The close takes 5.5 kbit per leaf, and $n^2$ selector bits for the permutation. As with the carries in Section G, we leave out the few quotient bits of the equations modulo $M_0$. With 54 rows and 2,560 random bits, the two witness figures are 11.8 and 6.5 kbit. We [compute](../../code/commitments/lattice-value-commitment/params.py) these totals for $n$ leaves and all their closes, giving each adding close entries just wide enough for its inputs.

| Total witness in kbit | $n=2$ | $n=4$ | $n=7$ | $n=49$ |
|-|-|-|-|-|
| Addition, smaller set (594-byte commitments) | 45 | 78 | 111 | 892 |
| Pads, 47 rows (212 bytes) | 31 | 61 | 108 | 755 |
| Addition, larger set (882 bytes) | 67 | 117 | 168 | 1,191 |
| Pads, 54 rows (243 bytes) | 37 | 73 | 128 | 899 |

In both pairs, the pads stay ahead for every $n\le 256$. But witness bits are not the whole cost. With 47 rows, checking the permutation takes about $47n^2$ products, which is 3.1 million at $n=256$, and the single close does not split into smaller proofs. The adding close is linear and has one summed input. At full arity its witness is also smaller than that of the pads' close: 33.3 kbit against 38.8 for seven inputs in the first pair, and 66.9 against 98.0 for fifteen in the second. And addition lets a trusted closer use any subset of a part's leaves without proving them again. The lead is narrow in the first pair, 3% at seven leaves, so a few more rows for the pads would reverse it there. Whether correlated openings, or entries wider than a bit, could lower $m$ is open.

The rows are counted for a matrix over $`\mathbb{Z}_q`$ with no ring structure, which takes 1.2 or 1.6 MB, against 0.15 or 0.30 MB for $\hat{K}$. One whole row over $R_q$ would give 64 rows and block size 1,126, far more than the match needs. With the same surplus of random bits, the pads would then take 81 kbit for four leaves and 142 for seven, more than the smaller set. A smaller ring fits better, and the proof of Lemma 2 also works for $Y^{16}+1$ and $Y^8+1$. Rank 3 in degree 16 gives 48 rows, block size 848 and a key of 76 kB. Rank 7 in degree 8 gives 56 rows, 988 and 212 kB. With these the pads stay ahead in both pairs for every $n\le 256$, by at least 1.6% and 11%.

### Several assets (a sketch)

Each further asset could have four more rows for its limbs. That adds 144 bits to $L$, with more columns to match, and all leaves must agree on one list of assets before they are proved. It is tempting to multiply each value by a hashed asset tag modulo one prime $\varpi$ instead, but this does not keep the assets apart. By the pigeonhole principle, any $j$ tags admit a nonzero vector of integer values, each at most $\varpi^{1/j}$ in size, whose tagged sum vanishes modulo $\varpi$.

### Masked sums

[Masked sums](masked-sum-balance.md) check balance with hashes and need no close. They are far smaller. Suppose that the transaction already signs a salted digest for each part, which can hold its mask. With one mask and an error of about $2^{-128}$ per challenge, they then add 16 to 24 bytes for each part after the first, and 1.1 to 3.4 hash calls per part. With a second mask, or the lock described there, a coalition fixed in advance learns only the honest parties' total. In return, their proofs must wait for the bundle, the grouping into parts is public, and parties who distrust each other need two rounds, state and pairwise keys. Our leaves can be proved before the bundle exists and reused without limit, and each part sends one message.

### Lower bounds

Could a commitment that adds be much shorter? Theorem 2a of the [barriers for value commitments](value-commitment-barriers.md) bounds the size of a group with known coordinates, such as our $`\mathbb{Z}_q^{\ell}`$, when the verifier reads only the commitments' sum and a close can sign any message. At 128 bits of security, an element needs more than 44 bytes for sums of four terms and 59 for eight. At 256 bits these become 92 and 123, still several times below our 594 and 882. The theorem's attacker looks for two short lists of honest commitments with the same sum. In our scheme, such lists of at most $N$ terms give a vector $y$ with $Ay=0$ and $`\Vert y\Vert_{\infty}\le N`$, so the SIS assumption already covers that search.

Theorem 3 there and the [barriers for mergeable digests](../sets/mergeable-digest-barriers.md) concern schemes built from a random oracle alone, so they do not apply to one that rests on SIS.

## I. Lean

[The Lean files](../../lean/commitments/lattice-value-commitment/README.md) use the ring, the key, the limbs and the relations of Sections A and B. They prove Lemmas 1 to 7 for these objects (`carries`, `close_complete`, `universal`, `leftover`, `limbs_sum`, `limbs_tail`, `one_part`, `guessing`, `hedge_uniform`, `hedge_fresh`). Of Lemma 1 they leave out only the relation $\mathsf{Act}$ and the bound on values in check (G).

For the theorems, they prove the steps that involve no proof system.

- *Theorem 1.* If each leaf and each close of a tree has a witness, then either the values sum to $b$ or one of the vectors $\sum_ir_i-S$ is a solution to SIS (`balance`, under (W)). Honest leaves whose values sum to $b$ have such witnesses on the verifier's tree (`tree_complete`).
- *Theorem 2.* For parts that are requested adaptively, with $h$ commitments in all, the real and ideal tuples lead to outcomes within $h(\delta(K)+\tau)$ of each other (`hiding_parts`), or $h(\delta(K)+2\tau)$ when the ideal tuples are drawn efficiently (`hiding_simulated`).
- *Theorem 3.* In one run, with parts created and shown adaptively, the probability that an attacker wins without $y$ solving SIS is at most $h(2^{L-m}+g)$ (`atomicity`). In the narrow set, an unbounded closer does split a part (`narrow_splits`).
- *Proposition 1.* Part (a) holds assuming witnesses (`pads_balance`). In (b), a part with $u$ unopened leaves, on a loop or an arc, costs at most $2u\varepsilon_c$ (`pads_one_part`, `loop_cancels`, `arc_cancels`).

At the parameters of Section G, Lean proves that $q$ is prime, that (W) holds, and every bound in the table of statistical errors, with the sharper $5\cdot 2^{-265}$ in place of $2^{-262}$. These give $\delta\le 2^{-133}$ and $2^{-260}$ for all but a fraction $2^{-63}$ of keys (`δ_smaller`, `δ_larger`). The games, the use of zero knowledge, extraction and the PRF, the reruns of the extractor in Theorem 3, the rest of Theorem 4, the forms for quantum attackers and Proposition 1(c) and (d) are on paper.
