# Witnesses of absence that add across epochs, from SIS

In Tachyon a note's *nullifier*, the value that marks it as spent, changes with every *epoch*, a fixed run of blocks. Validators forget old epochs, so a spender must show that each of them since the note's birth lacks that epoch's nullifier ([Chapter 5](../../05-sets.md)). With Merkle trees that takes one opening per epoch. Could the openings simply be added together?

With lattices they can. A note has a key $s$, and its nullifier in epoch $e$ is $x_e=F(s,e)$, for a PRF that needs only logarithmic space to process its key. A *sync service*, a helper that holds the history but no key, returns one path per epoch. The owner transforms each path with $s$ and adds it to a running sum. This witness is checked from $s$ and the sum of the epochs' digests alone, and its size is polylogarithmic in the numbers of epochs and of nullifiers. If the digests are honestly computed, forging a witness solves SIS, even for a key chosen after the parameters (Theorem 2). The reduction never rewinds, so it covers quantum attackers. The owner must do the adding: with checks of our kind, a service without the key cannot, once the epochs far outnumber the bits that encode the key in those checks (Proposition 3).

This is a design on paper, and its sizes are impractical. For 8,192 epochs we estimate a witness of 26 GB, against about 16 MB of Merkle openings. The owner's download and work also remain linear in the note's age.

## The idea

In a Merkle tree built on SIS, a node's label is $Bv$, where $B$ is a public matrix and $v$ lists the digits of its children's labels. The equations along a path are linear, so paths to the *same position* in several trees add up to a path under the sum of their roots. If a note kept one nullifier for life, we would be done: give each epoch a tree with 1 at the published nullifiers and 0 elsewhere, and show that the summed path ends in 0.

But the nullifier moves. Suppose that it is a single bit, 0 in one epoch and 1 in the next. The first path goes left, the second goes right, and their sum follows neither.

What stays fixed is the key, so we make the key the position. A branching program computes the bit by a walk from its root to one of two sinks, steered by the bits of $s$, and its states can be labeled like the nodes of a Merkle tree. We label the sinks with the matrices that mean "take the left child" and "take the right child", and hash the epoch's tree with the program's root label in place of $B$. One step down the tree, steered by $F(s,e)$, then expands into a walk through the program, steered by $s$. That steering is the same in every epoch, so the walks add.

## 1. Definitions

Let $G\in\mathbb Z_q^{r\times m}$, with $r\ge2$, be the gadget matrix that recombines base-$`g`$ digits. Its inverse $G^{-1}$ splits each entry into digits of size at most $g/2$, and sends 0 to 0. We write $|\cdot|$ for the max norm, $v[0]$ and $v[1]$ for the halves of $v\in\mathbb Z^{2m}$, and $\iota_1,\iota_2$ for the first two unit vectors. The problem $\mathrm{SIS}(\beta)$ is to find $v$ with $Bv=0$ and $`0<|v|\le\beta`$, for uniform $B\in\mathbb Z_q^{r\times2m}$. [Micciancio and Peikert](https://eprint.iacr.org/2013/069) base it on worst-case lattice problems for $`q\ge\beta\sqrt{2m}\,r^{\Omega(1)}`$. We take $B$ as a uniform public string (0.8 GB in Section 3), since a trapdoor for half of its columns would let a chain jump to any label. If $B$ is hashed from a fixed seed, the hash is a random oracle, which the reductions program before the attacker runs, at no loss even against quantum queries.

There are $T=2^\tau$ epochs, numbered from 0. Epoch $e$ publishes a set $S_e$ of at most $N$ nullifiers, and $`NT<q`$. Each of the $D$ bits of $F(s,e)$ is computed by a branching program of polynomial width with $L$ levels. In all these programs, level $l$ reads the same key bit $`s_{i(l)}`$. The PRF of [Banerjee and Peikert](https://eprint.iacr.org/2014/074), which is in $\mathrm{NC}^1$ as a function of its key, qualifies without a random oracle.

**Definition 1 (additive exclusion).** A scheme has five deterministic algorithms. $\mathsf{Dig}(e,S)$ gives a digest $d\in\mathbb Z_q^r$. The service runs $\mathsf{Serve}(e,S,x)$ to get a path $w$, and the owner checks it with $\mathsf{Chk}(e,d,x,w)$. Then $\mathsf{Lift}(s,e,w)$, which is linear in $w$, turns the path into a summand, and $\mathsf{Rel}(s,P,W)$ checks a sum $W$ against a sum of digests $P$. All but $\mathsf{Dig}$ take time $\mathrm{poly}(\lambda,\tau,\log N)$, with $S$ preprocessed for $\mathsf{Serve}$. We ask for two properties.

- ADD. If $x\notin S$, the output of $\mathsf{Serve}$ passes $\mathsf{Chk}$. For any key $s$ and set of epochs $I$, if each $(d_e,w_e)$ passes $\mathsf{Chk}$ at $x_e$, then $\mathsf{Rel}$ accepts $P=\sum_Id_e$ and $W=\sum_I\mathsf{Lift}(s,e,w_e)$.
- EXCL. No efficient attacker, having seen the parameters, finds $s$, $I$, sets $S_e$ and $W$ such that $\mathsf{Rel}(s,\sum_I\mathsf{Dig}(e,S_e),W)$ accepts although $x_e\in S_e$ for some $e\in I$.

## 2. The witness

A *chain* for $s$ is a sequence $v^1,\dots,v^L\in\mathbb Z^{2m}$ in which each vector hashes to the child that the key selects from the one before:

```math
Bv^{l+1}=Gv^l[s_{i(l)}].
```

It runs *from* $Bv^1$ *to* $`Gv^L[s_{i(L)}]`$. Chains of other lengths are defined alike.

**Lemma 1 (chains).**

(a) Chains for the same $s$ add, and their endpoints add. Two chains join if one ends where the other starts.

(b) Two chains for the same $s$, of norm at most $\beta$, with the same start and different ends, solve $\mathrm{SIS}(2\beta)$.

(c) Label a program's sinks with matrices of $r$ rows. Give a state whose successors have labels $Y_0,Y_1$ the label $Y=BV$, where $V=(G^{-1}Y_0;G^{-1}Y_1)$ stacks their digits. For any integer vector $w$, the vectors $Vw$ along the walk of $s$ form a chain from $`Y_{\mathrm{root}}w`$ to $`Y_{\mathrm{sink}}w`$, of norm at most $`(g/2)|w|_1`$.

*Proof.* Part (a) is linearity. In (b), the chains' first differing vectors have the same image under $B$. Part (c) follows from $`GV[\alpha]=Y_\alpha`$. ∎

### Absence

Label the program for bit $j$ of epoch $e$ as in Lemma 1(c), with $[G\mid0]$ at the sink for output 0 and $[0\mid G]$ at the sink for output 1. Call its root label $`A_{e,j}`$.

$\mathsf{Dig}$ builds a binary tree of depth $D$, with $\iota_1$ at the leaves in $S$ and 0 at the others. The node at a prefix $p$ of length $j-1$ has the label $`c_p=A_{e,j}w_p`$, where $`w_p=(G^{-1}c_{p0};G^{-1}c_{p1})`$. Empty subtrees have label 0, and the digest is the root's label. $\mathsf{Serve}$ returns the vectors $w_1,\dots,w_D$ on the way to $x$. With $x^{(j)}$ for bit $j$ of $x$, $\mathsf{Chk}$ tests

```math
A_{e,1}w_1=d,\qquad A_{e,j+1}w_{j+1}=Gw_j[x^{(j)}],\qquad Gw_D[x^{(D)}]=0,\qquad |w_j|\le g/2.
```

At $x=x_e$, Lemma 1(c) turns each $w_j$ into a chain for $s$ from $`A_{e,j}w_j`$ to $Gw_j[x^{(j)}]$. The tests say exactly that these $D$ chains join into one from $d$ to 0, and that chain is the output of $\mathsf{Lift}$. $\mathsf{Rel}$ accepts a chain of $DL$ levels from $P$ to 0 whose norm is at most $\beta=(T+1)mg^2/2$.

### Birth and absence in one chain

A spender must also show that the note's commitment $cm$ is in $`S'_a`$, the set of commitments created in its birth epoch $a$. The sum of digests from $a$ onward would give $a$ away. So we let the chain read $a$ first ($\tau$ levels), then $cm$ ($D'$ levels), then $s$, and start it from an *anchor* $P_b$ that covers all epochs up to $b$ and is the same for everyone.

To skip a level, we *pull* a label $z$ up to $B(G^{-1}z;G^{-1}z)$, a node with $z$ as both children. Let $d_e=\mathsf{Dig}(e,S_e)$. Let $`d'_e`$ be the root of the tree of $`S'_e`$, hashed with $B$, whose occupied leaves hold $\iota_2$ pulled $DL$ times. Put $`P_{-1}=0`$, and get $P_e$ by adding to $`P_{e-1}`$ the root labels of two programs that read $a$:

- one ends at $d_e$ pulled $D'$ times if $a\le e$, and at 0 otherwise;
- the other ends at $`d'_e`$ if $a=e$, and at 0 otherwise.

Follow an unspent note down from $P_b$, adding the chains of all these programs. After reading $a$, the sum stands at $`d'_a`$ plus the pulled digests of epochs $a$ to $b$. Reading $cm$ takes $`d'_a`$ to its leaf, the pulled $\iota_2$, and unwraps those digests. Reading $s$ then takes the digests to 0 and unwraps $\iota_2$, which is all that remains.

**Theorem 2 (additive witnesses).**

(i) The scheme for absence satisfies ADD. An attacker on EXCL yields a solver for $\mathrm{SIS}(2\beta)$ that succeeds at least as often.

(ii) $\mathsf{Dig}$ and $\mathsf{Serve}$ can also be made to add over unions of multisets, by summing the trees of single nullifiers. Part (i) then holds for multisets of size at most $N$, with paths checked at norm $Ng/2$ and with $\beta$ multiplied by $N$.

(iii) For an honestly computed $P_b$, a chain for $(a,cm,s)$ from $P_b$ to $\iota_2$ of norm at most $\beta$ shows that $a\le b$, $`cm\in S'_a`$ and $x_e\notin S_e$ for all $e\in[a,b]$, or else solves $\mathrm{SIS}(2\beta)$.

(iv) The owner can build such a chain from the ledger's $`d_e,d'_e`$ and passing paths $w_e$ for $e\in[a,b]$, the path to $cm$ checked at norm $g/2$, and a $\tau$-level chain for $a$ from the ledger's $`P_{a-1}`$ to 0 of norm at most $ag$.

*Proof.* Since $`|w_j|_1\le mg`$, a lifted path has norm at most $mg^2/2$, and Lemma 1(a) gives ADD. For EXCL, the reduction lifts the true path at $x_e$ in each of the attacker's sets and adds them. This gives a chain from $P$ to $y\iota_1$, where $y$ counts the occurrences of an $x_e$ in its $S_e$. As $`0<y\le NT<q`$, it ends away from 0, and Lemma 1(b) applies to it and the attacker's chain. The same argument gives (ii).

In (iii), the reduction follows the attacker's $(a,cm,s)$ through the true programs and trees, and gets a chain from $P_b$ to $y\iota_1+y'\iota_2$. Here $y$ counts occurrences in $[a,b]$, and $y'$ is 1 if $a\le b$ and $`cm\in S'_a`$, and 0 otherwise. Its norm is at most $Tg$ on the first $\tau+D'$ levels and $Tmg^2/2+g/2$ on the rest, so Lemma 1(b) applies unless $y=0$ and $y'=1$. For (iv), the chains of the epochs before $a$ reach 0 after $\tau$ levels, so the given chain, padded with zeros, can stand in for their sum. ∎

[A toy instance](../../code/sets/additive-exclusion-witnesses/toy.py) builds the honest chains of (iii) and (iv).

The witness reveals $s$, so the owner keeps it and uses it only inside a zero-knowledge proof. That proof must also show that $s$ is the one key that $a$ and the opening of $cm$ determine, since Theorem 2(iii) holds for any $s$. Requests can leak too. Fetching the path to $cm$ reveals $cm$. Fetching the chain from $`P_{a-1}`$ reveals $a$, though the owner can instead build it from all earlier $`d_e,d'_e`$. Fetching the label of a program state on the walk would leak information about $s$, so the owner labels every state itself.

### Why the owner transforms the paths

It would be better if $\mathsf{Lift}$ needed no key, since the service could then do the adding. For checks of our kind, which are a norm bound and equations affine in the key, that is impossible once the epochs far outnumber $\nu\log q$ for a key encoded in $\nu$ entries modulo $q$, or just $\nu$ if $q$ is prime.

**Proposition 3 (affine checks need a keyed Lift).** Let $q$ have $\Omega$ prime factors, counted with multiplicity. Suppose that a scheme satisfies ADD with a $\mathsf{Lift}$ that ignores $s$, and that $\mathsf{Rel}$ consists of a test on $W$ alone and the equations $\Phi(\theta(s))W=(P;0)$. Here $\theta(s)\in\mathbb Z_q^\nu$ is any encoding of the key, and $\Phi$ is a public affine map. Then for every polynomial $k\le T$, an efficient attacker wins EXCL with probability at least $1-\nu\Omega/k-2\varepsilon$, where $\varepsilon$ is the advantage against the PRF.

*Proof.* Let $\mathsf{Sum}(e,S,x)$ be the lift of $\mathsf{Serve}(e,S,x)$, which anyone can compute. The attacker draws $s$ and, for each of $k$ epochs, a uniform $\omega_e\ne x_e$. By ADD for one epoch, $`\mathsf{Sum}(e,\{\omega_e\},x_e)`$ passes the test and gives affine equations that $\theta(s)$ satisfies. Pick one of these epochs, $j$, uniformly, and let $\Theta$ be the solution set of the equations from the epochs before it. Call a pair $(x,\omega)$ *good* if $`\mathsf{Sum}(j,\{\omega\},x)`$ passes the test, and satisfies the equations for $`\mathsf{Dig}(j,\{\omega\})`$ at every point of $\Theta$.

The pair $(x_j,\omega_j)$ is good unless epoch $j$ shrinks $\Theta$. This set is a coset of a subgroup of $\mathbb Z_q^\nu$, so each time it shrinks, its size loses a prime factor, and at most $\nu\Omega$ epochs shrink it. Goodness is decided by linear algebra modulo $q$, without $s$, and for random nullifiers $(x_j,\omega_j)$ and $(\omega_j,x_j)$ have the same distribution. So $(\omega_j,x_j)$ is good with probability at least $1-\nu\Omega/k-2\varepsilon$. Then, as $\theta(s)\in\Theta$, $\mathsf{Rel}$ accepts $`\mathsf{Sum}(j,\{x_j\},\omega_j)`$ for $s$ and a set that contains $x_j$. ∎

## 3. Costs and context

**Sizes.** Take $T=2^{13}$, $N=10^8$, $D'=256$ and $D=272$. The length $D$ keeps a spender under another key from publishing one of a note's nullifiers, which would block the note. Suppose that every spend publishes only its own epoch's nullifier and proves its key to be the output of one fixed PRG on a $\kappa$-bit seed, so that only $2^\kappa$ keys exist. If the note's nullifiers are uniform, some other key hits one with probability at most $T2^{\kappa-D}$, which is below $2^{-128}$ for $\kappa=128$. A search for a note's own seed is separate, and among $M$ notes takes about $2^\kappa/M$ classical tries. For $NT$ notes at once, with seeds of 256 bits as [profile P1](../../conventions.md#profiles-p1-and-p2) asks of keys, the bound takes $D=437$, and the witness below becomes 41 GB.

For $F$ we use the random-oracle PRF of [Deo et al.](https://eprint.iacr.org/2024/665), at parameters that they estimate at 128 bits. Each output bit is a function of one inner product, modulo 4,096, with the 445-bit key, so $L=445$ and the width is 4,096. Their estimate treats rounding as uniform LWE noise, and 128 bits is below the level that we give SIS: with $g=2^9$, $q\approx2^{63}$ and $r=2688$, SIS at Euclidean norm $2\beta\sqrt{2m}$ has block size 638 by the [core-SVP estimate](../../conventions.md#lattices), the same as ML-DSA-65. These values do not serve Theorem 2(ii), whose norm $2\beta N$ exceeds $q$. At the same $g$ and level, $q\approx2^{90}$ and $r=4480$ serve it, and the witness below becomes 99 GB.

The witness is $2(\tau+D'+DL)$ vectors in $\mathbb Z^m$, which [comes to](../../code/sets/additive-exclusion-witnesses/) 26 GB. A path is zero once it enters an empty subtree, and for random nullifiers even the longest of $T$ paths does so after about $\log_2NT\approx 40$ of its $D$ levels. So we estimate that the owner stores only 3.8 GB. Each epoch costs the owner about 0.6 MB of download and $2\cdot10^{20}$ multiplications, and costs validators $1.9\cdot10^{21}$ multiplications to rebuild 217 GB of matrices $`A_{e,j}`$. An owner whom no service helps must compute its paths from the old sets, at about the validators' cost. These figures leave out the zero-knowledge proof, whose witness contains the whole chain.

Merkle openings, at about 2 kB per epoch, cost less download and work at any age, and would take over $10^6$ epochs to outgrow the stored witness. By Theorems 1 and 3 of [our lower bounds](absence-oracle-floors.md), such linear growth is asymptotically unavoidable, in the verifier's queries and in the witness and digest together. In that model a scheme has only a random oracle, validators carry little state and get no advice from a holder of the history, and attackers have bounded queries but unlimited computation.

**Related work.** Lemma 1(a,b) is the homomorphic Merkle tree of [Fleischhacker, Simkin and Zhang](https://eprint.iacr.org/2022/694), and Theorem 2(ii) follows [Papamanthou, Shi, Tamassia and Yi](https://doi.org/10.1007/978-3-642-38348-9_22) (*Streaming authenticated data structures*, EUROCRYPT 2013). [Waters, Wee and Wu](https://eprint.iacr.org/2024/1401) and [Kemmoe, Lysyanskaya and Nguyen](https://eprint.iacr.org/2025/1099) also add openings at one position. Our [ladder signature](../delivery/lattice-building-blocks.md) adds them at different positions without a key, but its verifier reads every position.

Labeling a program is akin to the lattice evaluation in the attribute-based encryption of [Tsabary](https://eprint.iacr.org/2019/365) and [Dong et al.](https://eprint.iacr.org/2024/897), and in the functional commitments of [de Castro and Peikert](https://eprint.iacr.org/2022/1368) and of [Wee](https://doi.org/10.1007/978-3-032-01887-8_20) (*Functional commitments and SNARGs for P/poly from SIS*, CRYPTO 2025). The incrementally verifiable computation of [Paneth and Pass](https://eprint.iacr.org/2023/1394), from LWE, already gives proofs of polylogarithmic length for deterministic computations. The witness here needs no recursion, reduces directly to SIS, and is checked by linear equations and a norm bound. [Soóki-Tóth, Glasz, Kavousi and Seres](https://eprint.iacr.org/2026/832) privately delegate updates of non-membership proofs and ask for a post-quantum version, a question that we leave open.
