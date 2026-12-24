# Proof-carrying data of any depth from LWE, without circular security

Can proofs be merged again and again without growing, under learning with errors (LWE) and with no random oracle? [The companion page](fault-extracting-pcd.md) gets there by asking an extractor for one faulty step and not for the whole history. A circuit, the *decider*, sorts messages into good and bad. When an adversary proves a bad message, a trapdoor finds in the proof a *fault*: a legal step from good messages to a bad one. That system needs circular security, since it publishes a secret key encrypted under itself, and its algorithms grow with the decider. Here we ask whether either is necessary.

**Part A: circular security is not needed.** For security parameter $\lambda$, we take turns among $\lambda$ keys in the pattern of a binary counter, and each key encrypts only earlier secrets. This gives proofs of fixed length at any depth, with fault extraction against polynomial-size adversaries (Theorem A1). If the counter ever runs out, after $2^{\lambda}-1$ steps, proofs still merge but the guarantee ends. For sets that are closed under merging, and decided by a trapdoor drawn independently of the parameters, proofs therefore merge at a fixed length under LWE alone, a bounded number at a time (Corollary A7). With LWE at two further choices of parameters, proofs can also hide their history (Theorem A2).

**Part B: extracting a fault can force growth with the decider.** If one-way functions exist, there is a computation for which, beyond logarithmic depth, no system combines short proofs, algorithms independent of the decider's size, and an extractor whose loss in success probability is a fixed polynomial, whatever the adversary's size (Corollary B3). A decider longer than the parameters can hide which leaf of a tree is faulty, and a short proof cannot remember every leaf. This limits extraction, and shows no scheme unsound.

**Part C: soundness sometimes avoids that growth.** Take a deterministic recursion whose subcalls follow from the caller and the values already returned, and which makes a polynomial number $N$ of distinct calls, as in dynamic programming. Under LWE, at a depth fixed at setup, its proofs merge soundly at a cost independent of $N$. The reduction loses $N^2$ times a polynomial (Corollary C4).

The constructions are feasibility results, and need honestly drawn public parameters. At $\lambda=128$, a dimension too small for our instance of LWE to be hard, a proof in Theorem A1 already has more than $2^{234}$ bits and the reduction loses a factor above $2^{234}$. The bound is still void at $\lambda=2{,}760$, where that instance matches ML-DSA-65, so it is only of asymptotic interest (Section 8). We argue against classical adversaries. Section 11 carries the results to quantum ones, provided that LWE and the tools we cite hold against them.

## 1. The idea of Part A

In Tachyon, Zcash's proposed next protocol, [proofs are merged](../../07-recursion.md) by strangers, who share no secret with the wallets that made them. The general form of that job is *proof-carrying data* (PCD). In each step, a party receives messages with their proofs, and sends on a new message with a proof.

To make a fault extractable, we let each proof carry evidence of it under homomorphic encryption. That evidence comes from earlier proofs, so testing it means decrypting their ciphertexts while still under encryption. The key that a step writes under must therefore come with an encryption of the secret that it reads with. One key for all steps is circular. A new key at each depth is not, but then the depth cannot exceed the number of keys.

The way out is that a step need not open what it receives. It can *nest* an older proof: encrypt the whole of it, ciphertexts included, as plaintext. That needs no secret. The layers of encryption pile up, so now and then a later key has to strip them, and a binary counter gives the schedule.

Give each proof a *height* $t$, and let the *rank* of $t$ be the position of its lowest set bit, counting from 1. A proof keeps its evidence under the key of its rank, and key $i$ comes with an encryption of the secrets of keys 1 to $i-1$. A step of rank $i$ opens the layers of lower rank and nests whatever lies beneath them. Here is a path of proofs whose messages turn bad at height 5, with $`[\,\cdot\,]_i`$ for a layer under key $i$.

| Height | In binary | Rank | What the step does | Evidence |
|-|-|-|-|-|
| 5 | 0101 | 1 | nests its own faulty step | $`[\text{fault}]_1`$ |
| 6 | 0110 | 2 | opens layer 1 and nests the fault anew | $`[\text{fault}]_2`$ |
| 7 | 0111 | 1 | nests proof 6 unopened | $`[[\text{fault}]_2]_1`$ |
| 8 | 1000 | 4 | opens both layers and nests the fault anew | $`[\text{fault}]_4`$ |

The layers always belong to set bits of the height. So $\lambda$ keys serve $2^{\lambda}-1$ heights, and the extractor, which holds all the secrets, reaches the fault by peeling at most $\lambda$ layers. Three difficulties remain.

*Layers must be thin.* If encryption doubled the length, $\lambda$ layers would multiply it by $2^{\lambda}$. Ours stretches it by a factor $1+1/\lambda$ and adds a fixed overhead, and $`(1+1/\lambda)^{\lambda}<3`$ (Section 3).

*A layer may be malformed.* Each proof includes a *batch argument*, a short proof of many small statements, to show that its ciphertexts were computed correctly. Suppose that a cheater forges one at height 6, for a malformed layer. Step 7 nests that proof unread. Step 8 opens it, finds the defect, and *records* the defect in place of a fault. Step 16 opens that record and *carries* it on. All of this happens under encryption, unseen by the provers. In the end the extractor finds either a fault or a forgery, and the reduction never has to guess where in the history the forgery was made (Sections 4 and 5).

*Heights run out.* A cheater could hand over a proof at the top height, which nobody could extend. So we allow merging to go on from there with no guarantee, and make the top hard to reach with a *clock*, a second proof that advances only one height at a time (Section 6).

## 2. Definitions

We use the definitions of [the companion page](fault-extracting-pcd.md), in shorter notation. Gates have two inputs, and a circuit's size counts its wires. Lengths and running times are polynomial in $\lambda$, and adversaries are polynomial-size circuits. When we call keys or parameters $\varepsilon$-close, $\varepsilon$ bounds an adversary's advantage in telling them apart.

### Proof-carrying data and faults

A *predicate* $\mathsf{C}$, of size $|\mathsf{C}|$, says which steps are legal. Given an *index* $\beta$, such as a public key, it decides which tuples $\nu=(z;z_1,\ldots,z_m;\mathsf{w})$ are *compliant*. The output $z$ and the inputs $z_j$ are messages of $n_z$ bits, the local data $\mathsf{w}$ has $n_w$ bits, and $m$ is at most the *arity* $r$. A *source* has $m=0$. A *transcript* is an acyclic graph of compliant tuples. Its *tree size* is the size of the tree into which it unrolls, which can be exponentially larger than the graph when steps share inputs. The predicate $\mathsf{C}^{\le D}$ bounds the depth: its messages are pairs $(h,z)$ with a height $h\le D$, and each input must be lower than the output.

A *PCD system* has a generator $\mathsf{Gen}$ of public parameters $\mathsf{pp}$, a deterministic prover $\mathsf{P}(\beta,\mathsf{pp},\nu,(\Pi_j))$ and a deterministic verifier $\mathsf{V}(\beta,\mathsf{pp},z,\Pi)$. It must be *complete*: for every $\beta$, every $\mathsf{pp}$ from $\mathsf{Gen}$, every compliant $\nu$ and all accepting proofs $\Pi_j$ for the $z_j$, whoever made them, $\mathsf{V}$ accepts the output of $\mathsf{P}$ for $z$. It has *fixed length* if all accepting proofs have $`n_{\Pi}`$ bits.

A *decider* $G$ is a circuit on messages, and $z$ is *good* if $G(z)=1$ and *bad* otherwise. A *fault* is a compliant tuple with good inputs and a bad output. *Fault extraction for size* $\bar{s}$ asks for a second generator $`\mathsf{Gen}^{*}(G)\to(\mathsf{pp},\mathsf{td})`$, whose trapdoor $\mathsf{td}$ contains $\mathsf{pp}$ and $G$, and for a deterministic extractor $\mathsf{E}$. For every $\beta$ and every $G$ of size at most $\bar{s}$, fixed before the setup, we require two things.

- **(Trapdoor hiding)** The parameters from $\mathsf{Gen}$ and from $`\mathsf{Gen}^{*}(G)`$ are indistinguishable.
- **(Extraction)** Even given $\mathsf{td}$, an adversary has negligible probability of finding a bad $z$ and an accepting $\Pi$ for which $\mathsf{E}(\beta,\mathsf{td},z,\Pi)$ is not a fault.

Soundness follows: if faults are hard to find given $(\beta,G)$, then so are proofs of bad messages under $\mathsf{Gen}$ (Lemma 6 of the companion page).

A weaker notion lets the extractor miss. Let $X$ be an efficiently decidable set, and $Q$ the event that the adversary, given $\mathsf{pp}$ alone, proves a bad $z\in X$. Fault extraction with *loss* $\rho$ on $X$ (Definition 7 there) asks only that

```math
\Pr_{\mathsf{Gen}}[Q]\le\rho\Big(\Pr_{\mathsf{Gen}^{*}}[Q\text{ and }\mathsf{E}\text{ finds a fault}]+\operatorname{negl}\Big).
```

### The two questions

Put $\mu=\log_2(\bar{s}+|\mathsf{C}|)$. Under a circular form of LWE, the companion page's *circular system* (its Theorem 18) has fault extraction at length $`(rn_z+n_w)\mathsf{p}_1(\lambda)+\mathsf{p}_2(\lambda,r,\mu)`$, for polynomials $`\mathsf{p}_1`$ and $`\mathsf{p}_2`$.

**Question A.** Under LWE without circular security, does every predicate have a system of fixed length with fault extraction as in that theorem, with no bound on the depth or the tree size of transcripts?

**Question B.** Let $\mathsf{C}$ be any predicate of arity 2, and $D$ a polynomial. Do standard assumptions give a system for $\mathsf{C}^{\le D}$ with proofs of length $\operatorname{poly}(\lambda,D)$ that, for every polynomial $\bar{s}$, has fault extraction for size $\bar{s}$ with loss $\operatorname{poly}(\lambda,D)$ on all messages, while $\mathsf{Gen}$, $\mathsf{P}$ and $\mathsf{V}$ do not depend on $\bar{s}$? For $D=O(\log\lambda)$, Corollary 39 of the companion page gives one, from a batch argument as in its Definition 36.

### Batch arguments and LWE

An *index batch argument* gives one proof $\pi$ that a circuit $I(g,\cdot)$ is satisfiable at every position $`g<T`$ (Definition 11 of the companion page). [Choudhuri, Jain and Jin](https://eprint.iacr.org/2021/808) build one from LWE in their Theorem 7. Completeness is perfect, and the reference string $\mathsf{crs}$, the proof and the verifier have size $\operatorname{poly}(\lambda,\log T,|I|)$. Soundness holds at one hidden position. For each $g$ there is a string $`\mathsf{crs}_g`$, $\varepsilon_I$-close to $\mathsf{crs}$, under which an adversary gets a circuit with $I(g,\cdot)$ unsatisfiable accepted with probability at most $`\varepsilon_{ss}`$, even if it chooses $I$ after seeing the string.

For encryption, let $w$ be least with $q=2^w>8n_s\kappa wB$. Here $\kappa=(\lambda+1)w$ is the length of a ciphertext, $n_s=\lambda w$ is the length of a secret, and the noise comes from a samplable distribution $\chi$ on $[-B,B]$, with $B=2\lambda$. An *LWE matrix* for $`s\in\mathbb{Z}_q^{\lambda}`$ has uniform rows $\bar{\mathbf{A}}$ and a last row $-s^{\top}\bar{\mathbf{A}}+\text{noise}$. *Base LWE* says that such a matrix with $3\kappa+n_s\kappa w$ columns is $\varepsilon_A$-close to uniform (Assumption 41 of the companion page). In our statements, *under LWE* means under base LWE and the LWE that the batch argument needs, with no circular security.

Every $\kappa$-bit string is a ciphertext. Read as a vector $c$, it has *phase* $\langle(s,1),c\rangle$, and its plaintext $\operatorname{pt}(c)$ is 1 exactly when the phase lies in $[q/4,3q/4)$. The *trivial encryption* of a bit is $`[\![b]\!]=(0,bq/2)`$, and $`\mathsf{Enc}(\mathbf{A},b;\xi)=\mathbf{A}\xi+[\![b]\!]`$ for $`\xi\in\{0,1\}^{3\kappa}`$. Since an adversary supplies ciphertexts, evaluation has to be right on all strings, however noisy. We take three facts from the companion page, with $\mathbf{G}$ the binary gadget matrix.

- **Bootstrapping** (Definition 43 and Lemma 45 there). $\mathsf{Boot}(c;v_0,v_1)$ selects one of two vectors by the plaintext of $c$. It runs decryption as a branching program, using a matrix $`\mathbf{C}_{\iota}`$ for each of the $n_s$ bits $s[\iota]$. Let each $`\mathbf{C}_{\iota}-s[\iota]\mathbf{G}`$ be an LWE matrix for a new secret, of any dimension and modulus, with $\kappa_1$ columns and noise at most $B_1$. Then the result is $`v_{\operatorname{pt}(c)}`$ plus a vector whose phase under the new secret is bounded by $n_s\kappa_1B_1$.
- **Chains** (Lemma 50). In a *chain* of secrets $s_0,\ldots,s_d$, a gate bootstraps its operands from level $i$ to level $i+1$. The evaluation $\hat{F}$ of a circuit $F$ is deterministic and defined for any keys. For properly generated keys it commutes with $\operatorname{pt}$ on all strings. The public and evaluation keys are $(d+1)\varepsilon_A$-close to uniform.
- **Leftover hash lemma** (Lemma 47). Let $\mathbf{M}$ have $3\kappa_1$ uniform columns in an abelian group of order $2^{\kappa_1}$, and let $\xi$ be uniform and binary. Then $(\mathbf{M},\mathbf{M}\xi)$ is within statistical distance $2^{-\kappa_1}$ of uniform.

## 3. Part A: results and tools

**Theorem A1 (any depth from LWE).** Under LWE, every predicate $\mathsf{C}$ has, for every polynomial $\bar{s}$, a PCD system with fault extraction for size $\bar{s}$ and fixed length at most

```math
(rn_z+n_w)\,\mathsf{p}(\lambda,\mu)+\mathsf{p}(\lambda,r,\mu),
```

where $\mathsf{p}$ is a fixed polynomial. The parameters are uniform if $\mathsf{crs}$ is, and $\beta$ may be chosen after them. For the finitely many $`\lambda<\mu`$, $\mathsf{V}$ accepts exactly the empty proof.

So at fixed arity a proof is linear in the data of one step, and polylogarithmic in the decider and the predicate. The circular system's bound has the same form, with smaller polynomials. The parameters and running times still grow with $\bar{s}$, and Corollary B3(ii) shows that for one predicate the parameters must.

The parameters can be a common random string, since Choudhuri, Jain and Jin state their batch argument in that model, and Section 3 of the companion page names a second one with a uniform $\mathsf{crs}$. The string must be truly uniform, since whoever draws it can plant real keys unnoticed. Our proofs plant such keys too, so they cover expanding the string from a public seed only if a programmable random oracle does the expansion.

**Theorem A2 (hiding the history).** Assume also the LWE of Corollary 5.2 of [Peikert and Shiehian](https://eprint.iacr.org/2019/158), and base LWE with the same $\chi$ but with the modulus $\mathsf{q}=\tilde{O}(\lambda^4)$ of Section 7 in place of $q$. The latter is a separate assumption. Then Theorem A1 holds with a prover that, unlike that of Section 2, is randomized, and is complete for all its randomness. Its output hides the history. There are distributions fixed by $(\mathsf{pp},\beta,z)$ such that the largest statistical distance of the output from its distribution, over all $\beta$, all compliant $\nu$ with output $z$ and all accepting input proofs, has negligible mean over $\mathsf{pp}$ from $\mathsf{Gen}$.

The two proofs share six tools. Each key below comes in two indistinguishable forms. A *real* key has secrets, and a *uniform* key is a random string of the same length, on which the public algorithms still run. $\mathsf{Gen}$ outputs uniform keys, while $`\mathsf{Gen}^{*}`$ and the reductions swap in real ones. Throughout Part A, heights are written $t$, and $h$ is a hash root.

### (K) Evaluation on a hidden string

$\mathsf{Key}(k)$ draws a chain of depth $d$, and outputs its evaluation keys together with $\hat{k}$, an encryption of $k$ at level 0. Anyone can then compute on $k$, a public $x$ and a ciphertext $c$, since $`\hat{F}(\hat{k},[\![x]\!],c)`$ decrypts to $F(k,x,\operatorname{pt}(c))$. Even given $k$, the key is $\varepsilon_K$-close to uniform, with $\varepsilon_K=(d+1)\varepsilon_A+|k|2^{-\kappa}$.

### (E) Cells

Evaluation spends $\kappa$ bits on each bit of plaintext, far too many for nesting. So we compress $l$ ciphertexts into one *cell* of little more than $l$ bits plus a fixed overhead, following the rate-1 encryption of [Brakerski, Döttling, Garg and Malavolta](https://eprint.iacr.org/2019/720). Their work builds on the multi-bit scheme of [Peikert, Vaikuntanathan and Waters](https://eprint.iacr.org/2007/348), and is concurrent with the compressible encryption of [Gentry and Halevi](https://eprint.iacr.org/2019/733). First we combine the ciphertexts into one vector $(\mathbf{a};\mathbf{b})$, in which $\mathbf{a}$ is shared and $\mathbf{b}$ has an entry for each plaintext bit. Then we round each entry of $\mathbf{b}$ to one bit.

Rounding needs the noise to be small beside the modulus, so we pass through two larger instances of the scheme. Subscripts $a$ and $b$ mark the parameters at $\lambda_a=L\delta\kappa$ and $\lambda_b=25L^2\lambda_a$, where $L$ will be the number of ranks and $\delta$ the depth of a Merkle tree. Since $\lambda_b\le 25\lambda_a^3$, we have $w_a\le w_b\le 4w_a\le w_a^2$.

For $l\le 5L\kappa_b$, the secret is an $l\times\lambda_b$ matrix $S$ modulo $q_b$, and the phase is $\operatorname{ph}(\mathbf{a};\mathbf{b})=\mathbf{b}+S\mathbf{a}$. An *$`S`$-matrix* is a uniform $\bar{\mathbf{A}}$ above $-S\bar{\mathbf{A}}$ plus noise from $\chi_b$. To the key of (K) we add:

- matrices $`\mathbf{C}_{\iota}`$ for bootstrapping from $s_d$ to a secret $s_a$, with noise $\chi_a$;
- for each $j\le l$, an $S$-matrix $`\mathbf{W}_j`$ of $\kappa_a$ columns, with $(q_b/q_a)(s_a,1)\mathbf{G}$ added to row $\lambda_b+j$;
- an $S$-matrix $\mathbf{M}$ of $3(\lambda_b+l)w_b$ columns.

For ciphertexts $c_1,\ldots,c_l$ of level $d$ and binary randomness $\xi$, put

```math
(\mathbf{a};\mathbf{b})=\sum_j\mathbf{W}_j\mathbf{G}^{-1}(\mathsf{Boot}(c_j;0,[\![1]\!]_a))+\mathbf{M}\xi.
```

Entry $j$ of its phase is within $B_0=(q_b/q_a)n_s\kappa_aB_a+\mathsf{c}B_b$ of $\operatorname{pt}(c_j)q_b/2$, where $\mathsf{c}$ counts the columns of $\mathbf{M}$ and all the $`\mathbf{W}_j`$. The definition of the moduli gives $q_b>4Lw_bB_0$, because $Lw_bn_s\le\lambda_aw_a^2$ and $L\mathsf{c}\le\lambda_bw_b\kappa_b$.

Let $\operatorname{rd}(x)$ be 1 if $`1/4\le x/q_b<3/4`$, and 0 otherwise. An entry near a boundary could round the wrong way, so we shift the entries clear of the boundaries, a block of $Lw_b$ at a time. For each block take the least $\varrho$ that makes $\operatorname{rd}$ constant on every interval $`\mathbf{b}_j+\varrho+[-B_0,B_0]`$. Each $j$ excludes $4B_0$ values, so such a shift always exists. The cell $\mathsf{Pack}(c;\xi)$ lists $\mathbf{a}$, the shifts and the bits $`\operatorname{rd}(\mathbf{b}_j+\varrho)`$, in at most $(1+1/L)l+\kappa_b$ bits. Decryption $`\mathsf{Dec}_S`$ adds $`\operatorname{rd}(\varrho-(S\mathbf{a})_j)`$ to bit $j$ modulo 2, and is defined on all strings.

- **E1.** For real keys and all $c$ and $\xi$, $`\mathsf{Dec}_S(\mathsf{Pack}(c;\xi))=\operatorname{pt}(c)`$. Indeed $`\varrho-(S\mathbf{a})_j=\mathbf{b}_j+\varrho-\operatorname{ph}_j`$, and a shift by $q_b/2$ flips $\operatorname{rd}$.
- **E2.** Under a uniform key, a cell with uniform $\xi$ forgets $c$. The largest statistical distance of $\mathsf{Pack}(c;\xi)$ from the cell of a uniform vector has mean at most $2^{-\kappa}$ over the key, by the leftover hash lemma.
- **E3.** Even given $k$, the key is $\varepsilon_F$-close to uniform, with $\varepsilon_F=(l+1)\varepsilon_A+\varepsilon_K$. To see this, apply base LWE to the rows of $S$ one by one, then to $s_a$, and then use (K). The instances at $\lambda_a$ and $\lambda_b$ have enough columns, and $\varepsilon_A$ is the largest error over all instances used.

### (X) The extracting tree

This is the tree of [Hubáček and Wichs](https://eprint.iacr.org/2014/669), a Merkle tree whose root encrypts one secretly chosen leaf. It has depth $\delta$ and uses a key of (K) with $d=2\delta$. Leaf $g$ has the label $`[\![x_g]\!]`$, a node of height $j$ selects its right or left child's label by the encrypted bit $\hat{k}[j]$, and an opening lists the siblings along a path. We say that $\mathsf{Key}(g)$ *binds* the tree at $g$. Under it, a root that opens at $g$ to $x$ decrypts to $x$ whatever the siblings are, because evaluation is right on all strings. Binding costs $\varepsilon_X$, which is $\varepsilon_K$ at the tree's depth.

### (H) The hash

$H$ maps $n_H$ bits, with $n_H$ a power of 2, to the $\kappa$-bit root of their tree (X) under a uniform key. Two colliding inputs differ at some $g$, which is impossible under $\mathsf{Key}(g)$. So an adversary finds a collision with probability $\varepsilon_H\le n_H\varepsilon_X$.

$\mathsf{HT}(A)$ is the root of the ordinary Merkle tree over $H$ of an array $A$, with zero-padded leaves. Two openings of a root at one position give a collision if they differ, in the value or in a sibling. So does opening a root $h\ne\mathsf{HT}(A)$ to $A[p]$ at every position $p$.

### (P) Delegation

The predicate and the decider may be much larger than a proof, so a step proves its work on them succinctly. We build this from the batch argument, as Choudhuri, Jain and Jin do in their Theorem 11. The two independent keys in the proof below, bound at different positions, follow the no-signaling compiler of [González and Zacharakis](https://eprint.iacr.org/2021/353), as Choudhuri, Jain and Jin state it (their Theorem 5). [Kalai, Vaikuntanathan and Zhang](https://eprint.iacr.org/2021/788) give another route from batch arguments to delegation.

Let $F$ be a table of $n_F$ gates that read a bit array $A$, a short string $x$ and a memory. Step $j$ writes the value of gate $j$ at position $j$ of the memory, and $F(A,x)$ is the last value.

There is a verifier $\mathsf{VP}(\mathsf{HT}(F),\mathsf{HT}(A),x,\pi)$ of size $\operatorname{poly}(n_H,|x|,\log(n_F|A|))$ that is complete with a deterministic prover. It accepts an adversary's $(F,A,x,\pi)$ with $F(A,x)=0$ with probability at most $\varepsilon_P=n_F\varepsilon'+\varepsilon_X$, where $`\varepsilon'=2\varepsilon_X+2\varepsilon_I+\varepsilon_{ss}+\varepsilon_H`$.

*Proof.* The witness for step $j$ holds the memory roots $`h_{j-1}`$ and $h_j$, the gate's entry and operands with their paths, and one path at $j$ that opens $`h_{j-1}`$ to 0 and $h_j$ to the gate's value. The proof $\pi$ has two roots of (X) over the list of witnesses, under independent keys, and a batch proof. Its statement $j$ is that both roots open at $j$ to one valid witness, and at $j-1$ to one string ending in $`h_{j-1}`$. It also requires that $h_0=\mathsf{HT}(0)$ and that the last value is 1.

The two keys now leapfrog along the computation. Let $\varepsilon_j^b$ be the probability that the adversary wins and root $`b\in\{0,1\}`$, bound at $j$, decrypts to a wrong $h_j$. Bind the other root at $j-1$, and take $`\mathsf{crs}_j`$. Except with probability $`\varepsilon_{ss}`$, root $b$ holds a valid step from the $`h_{j-1}`$ in the other root. If that $`h_{j-1}`$ is the true one, the step writes the true value or collides with the true trees. Undoing the binding at $j$ and the change of $\mathsf{crs}$ gives $`\varepsilon_j^b\le\varepsilon_{j-1}^{1-b}+\varepsilon'`$, with $\varepsilon_0^b=0$. At $j=n_F$ the value written is untrue in every win, so the same argument bounds all wins. ∎

### (G) A pseudorandom generator

The clock needs a pseudorandom generator $`f:\{0,1\}^{\lambda}\to\{0,1\}^{2\lambda}`$, whose error we call $\varepsilon_f$. One follows generically from base LWE at a smaller parameter, a fixed root of $\lambda$. We use it only through a uniform target $\eta$ and its preimages. Alternatively, let $\eta$ be a uniform matrix of $3\kappa$ columns, and call $s$ a preimage if $(s,1)\eta$ is bounded by $B$. Then $\varepsilon_f=\varepsilon_A$, and in Sections 6 and 7 one reads $n_s$ for $\lambda$ in $L$ and as the length of $t$, $u$ and $n$.

## 4. The compiler

We need the construction of Section 1 twice for Theorem A1, and twice more for Theorem A2, where heights are secret. So we build it once, as a compiler for abstract *ranked systems*.

### Ranked systems

For $`0<t<2^L`$, the rank $\operatorname{rk}(t)\in[L]$ is the position of the lowest set bit, and $t^{-}$ is $t$ without that bit. We put $\operatorname{rk}(0)=L+1$ and $0^{-}=0$. Write $t'\sqsubseteq t$ if every set bit of $t'$ is set in $t$. Write $t'\prec t$ if every set bit of $t'$ at a position $\ge\operatorname{rk}(t)$ is set in $t^{-}$. This says that a step to height $t$ can absorb a proof of height $t'$. For instance $5\prec 6$, but $3\not\prec 6$, since a proof of height 3 may have a layer of rank 2, which key 2 can neither open nor find room for.

A *ranked system* has messages $y$, and describes a step with output $y$ and $m$ inputs by a *frame* $\varphi=(m,y,y_1,\ldots,y_r)$. A public circuit $\mathsf{Link}(\varphi,\xi)$ says which frames are allowed, given a witness $\xi$. Four more circuits may read a secret $k_1$, drawn before $\mathsf{pp}$: $\mathsf{Bad}(y)$ marks bad messages, $\mathsf{Flt}(\varphi)$ marks faults, $J(\varphi)$ picks the input to blame, and $`\operatorname{ht}(y)<2^L`$ is the height. All five have size at most $\varsigma_0$. Security needs a *descent condition*, that a bad output comes from a fault or from a bad input that the step can absorb.

**(D)** If $\mathsf{Bad}(y)$, then $\operatorname{ht}(y)\ge 1$. If also $m\le r$ and $\mathsf{Link}(\varphi,\xi)$, then either $J=0$ and $\mathsf{Flt}(\varphi)$, or $1\le J\le m$ with $\mathsf{Bad}(y_J)$ and $\operatorname{ht}(y_J)\prec\operatorname{ht}(y)$.

The compiler's $\mathsf{pp}$ holds $\mathsf{crs}$, uniform cell keys $`\mathsf{ek}_1,\ldots,\mathsf{ek}_L`$, and uniform keys for (H) and (X). In *trapdoor mode*, $`\mathsf{ek}_i`$ is a real $\mathsf{Key}(k_i)$ with secret $S_i$, and $`k_{i+1}=(k_i,S_i)`$. All the $k_i$ are zero-padded to one length.

### Objects

The compiler's proofs are called *objects*. An object has a short part, and arrays of $T=2^{\delta}$ cells that can be checked piece by piece. Nesting works cell by cell: cell $p$ of the new array holds cell $p$ of the old one, with its Merkle path and one extra bit. So a cell of rank $i\le L$, whose length we call $n_i$, packs a triple $(a,\psi,c)$ of a bit, a path of $\delta\kappa$ bits and a string of $`n_{i+1}`$ bits. A cell of rank $L+1$ is one plain bit, and $`n_{L+1}=1`$. We write $A^i$ for an array of rank $i$.

The short part is $\tau=(\alpha,\pi)$, where $\pi$ is a proof and the *header* $\alpha=(o,\varphi,h^1,\ldots,h^{L+1})$ holds a bit, a frame and Merkle roots. There are two kinds of object.

- A *step object* $(\tau,A^{L+1})$ has $o=0$, and holds the data of one step in the clear. It is checked by $\mathsf{Cmp}(\varphi,h^{L+1},\pi)$, which may be any circuit of size at most $\varsigma_1$.
- An *object for* $y$ is $(\tau,A^1,\ldots,A^L)$ with $o=1$, and is checked by the circuit $\mathsf{Ver}(\Delta;y,h^1,\ldots,h^L,\pi)$ defined below. Only the array at the rank of $\operatorname{ht}(y)$ matters, but the height may be secret, so the prover fills all $L$ *slots*.

$\mathsf{Acc}(\Delta;\tau)$ runs whichever check applies. An object is *accepted* if $h^i=\mathsf{HT}(A^i)$ for each of its arrays and $`\mathsf{Acc}(\Delta^{*};\tau)=1`$, for a digest $`\Delta^{*}`$ that we come to next.

A header with message $y=y(\alpha)$ has height $t(\alpha)=o\cdot\operatorname{ht}(y)$ and rank $\operatorname{rk}(\alpha)=\operatorname{rk}(t(\alpha))$, so any key can nest a step object. $`\mathsf{Bad}^{*}(\alpha)`$ means $\mathsf{Bad}(y)$ if $o=1$, and $\mathsf{Flt}(\varphi)$ if $o=0$. Unused fields are zero, and $\mathsf{Acc}$, $`\mathsf{Bad}^{*}`$ and $t$ ignore them. With $i=\operatorname{rk}(\alpha)$, a pair $(\psi,c)$ *opens $\alpha$ at* $p$ if $\psi$ leads to $h^i$ from a leaf $p$ that holds $c$, cut or zero-padded to $n_i$ bits. $`\mathsf{Dec}_{S_i}`$ reads these same bits.

### What an array should hold

The $T$ extra bits spell out, wire by wire, a run of two circuits on the short part $\tau'=(\alpha',\pi')$ of an older object. One is $\mathsf{Acc}$, which shows that $\tau'$ passes verification. The other is a test $\mathsf{Sec}$, which reads secrets and shows that $\tau'$ is evidence worth keeping. The positions fall into three regions, in which a *free* wire may take any value.

- $U_0$ holds $\alpha'$ (free) and $\Delta$.
- $U_2$ holds a type $`\mathsf{ty}\in\{\mathsf{N},\mathsf{R}\}`$, for nest or record, and a string $\omega$ in which a record exhibits its defect (both free). Then come the secrets $k$ that the array's key encrypts, the new object's message $y$, and the gates of $\mathsf{Sec}$, which read $U_0$ and $U_2$.
- $U_1$ holds $\pi'$ (free), the gates of $\mathsf{Acc}(\Delta;\alpha',\pi')$, which read $U_0$ and $U_1$, and free padding.

A table describes this layout. Its entry $e_g$ gives the rule of wire $g$ and its operands $g_1,g_2$ (both $g$, if the wire is not a gate), and flags the two output gates. $`\Delta^{*}`$ is $\mathsf{HT}$ of the table. The table contains $\mathsf{Ver}$, which is why $\mathsf{Ver}$ takes the digest as an argument and not as a constant.

Checking wire $g$ takes only the positions $`\Gamma_g=\{g,g_1,g_2,\mathsf{ty}\}\cup U_0`$. We define passing that check, failing it, and being worth keeping.

- **Consistency.** $\mathsf{Con}(k,\Delta,y;g,e;Y)$ reads triples $Y$ on $\Gamma_g$, whose bits on $U_0$ give a header $\alpha(Y)$. Rule (i) is that the bit $a_g$ obeys $e$: it is free, the value of a gate, or a named bit of $\Delta$, $k$ or $y$, and it is 1 if flagged. Rule (ii) is that, if $\mathsf{ty}=\mathsf{N}$, the pairs at $g$, $g_1$ and $g_2$ open $\alpha(Y)$.
- **Violation.** $\mathsf{Viol}(k,\Delta;\alpha,\omega)$ says that $\omega$ exhibits an inconsistent wire under $\alpha$. That is, $i=\operatorname{rk}(\alpha)\le L$, the string $\omega$ opens $\Delta$ at some $g$ to $e$ and holds pairs that open $\alpha$ on $\Gamma_g$, and $\mathsf{Con}(k_i,\Delta,y(\alpha);g,e;\cdot)$ fails on their decryptions by $S_i$. It reads only the prefix $`k_{i+1}`$ of $k$.
- **Evidence.** $\mathsf{Sec}(k,\Delta,y;\alpha',\mathsf{ty},\omega)$ requires $`\mathsf{Bad}^{*}(\alpha')`$. For a nest it also requires $t(\alpha')\sqsubseteq\operatorname{ht}(y)^{-}$. For a record it also requires $`\operatorname{rk}(\alpha')<\operatorname{rk}(\operatorname{ht}(y))`$ and $\mathsf{Viol}(k,\Delta;\alpha',\omega)$.

A *break* is a pair $(\tau,\omega)$ with $o=1$ for which $`\mathsf{Acc}(\Delta^{*};\tau)`$, $\mathsf{Bad}(y)$ and $`\mathsf{Viol}(k_{L+1},\Delta^{*};\alpha,\omega)`$ all hold. It is the forgery of Section 1, cut down to its short part and the cells that show the defect. The break is *at* $g$ if $\omega$ opens the table at $g$.

### Filling a slot

In slot $i$ the prover evaluates three circuits under $`\mathsf{ek}_i`$, so they can read $k_i$. They open the layers of the blamed input, search each for an inconsistent wire, and write the new array. The search is a binary tree over the $T$ wires, so that one statement of the batch argument has to recompute only one leaf and its path.

The circuits read public *data* about the step object ($j=0$) and the inputs ($1\le j\le m$). These are the headers $\alpha_0=(0,\varphi,h_0)$ and $\alpha_j=(1,y_j,h_j)$, where $h_j$ stands for the roots; the cells of $A_0^{L+1}$ and $A_j^1,\ldots,A_j^L$, with their paths; and bits $a_j[p]$. The bits equal $(\alpha_j,\Delta)$ on $U_0$ and 0 on $U_2$, and should be a run of $\mathsf{Acc}$ on $U_1$. Cells are padded to $n_1$ bits, and undefined data (slot $L+1$ of an input) are zero.

*Stage* 0 is the array that would nest object $J$ as it stands: $Y^0[p]$ is $a_J[p]$ with the path and cell at $p$ of $A_J$ in slot $\operatorname{rk}(\alpha_J)$. Each later stage removes a layer. Put $\alpha^{\ell}=\alpha(Y^{\ell})$ and $`i_{\ell}=\operatorname{rk}(\alpha^{\ell})`$. While $`i_{\ell}<i`$, the triple $Y^{\ell+1}[p]$ is the decryption by $`S_{i_{\ell}}`$ of the cell in $Y^{\ell}[p]$.

$`\mathsf{Leaf}_g`$ checks the wires $`\Theta_g=\{g\}\cup U_0\cup U_2`$, and so reads the positions $\Xi_g=\Gamma_g\cup U_2$. For each $`\ell<i`$, it finds the first $g'\in\Theta_g$ that fails $`\mathsf{Con}(k_{i_{\ell}},\Delta,y(\alpha^{\ell});g',e_{g'};Y^{\ell+1})`$. It outputs as $\omega^{\ell}$ that position, its entry and path, and the pairs of $Y^{\ell}$ on $`\Gamma_{g'}`$. If there is no such wire, or once $`i_{\ell}\ge i`$, it outputs zeros.

$\mathsf{Join}$ combines two children. For each $\ell$ it keeps the left $\omega^{\ell}$ if that satisfies $\mathsf{Viol}(k_i,\Delta;\alpha^{\ell},\cdot)$, and otherwise the right.

$`\mathsf{Out}_p`$ takes the $\omega^{\ell}$ from the root. It goes through $\ell=0,\ldots,i-1$, and stops at the first of these cases to apply.

| Case | Applies if | Origin | $\mathsf{ty}$ | $\omega$ |
|-|-|-|-|-|
| Nest | $`i_{\ell}\ge i`$ | $Y^{\ell}$ | $\mathsf{N}$ | 0 |
| Record | $\mathsf{Viol}(k_i,\Delta;\alpha^{\ell},\omega^{\ell})$ | $Y^{\ell}$ | $\mathsf{R}$ | $\omega^{\ell}$ |
| Carry | $Y^{\ell+1}$ has $\mathsf{ty}=\mathsf{R}$ | $Y^{\ell+1}$ | $\mathsf{R}$ | that of $Y^{\ell+1}$ |

It outputs the origin's triple at $p$, with the cell cut to $`n_{i+1}`$ bits. For $p\in U_2$ it replaces the bit by wire $p$ of $\mathsf{Sec}$, run on $k_i$, $y$, $\mathsf{ty}$, $\omega$ and the origin's bits on $U_0$. If no case applies, it outputs zeros.

### The batch statement

Statement $g$ says that the new cells on $\Gamma_g$ were computed in this way. Its circuit is $`I[\Delta,y,h](g;\mathsf{wit})`$. The witness holds $\varphi$, $\xi$ and the roots $h_j$, which determine the headers and all bits outside $U_1$. It also holds $e_g$, the paths to $\Delta$ for $\Theta_g$ (the entries of $U_0$ and $U_2$ are hardwired), the data on $\Xi_g$, and for each slot $\delta$ sibling labels, randomness and paths. There are three tests.

- **(a)** The data are well formed. The frame holds $y$, has $m\le r$ and passes $\mathsf{Link}$. Equal positions carry equal data, and roots and data for $j>m$ are zero. The paths to $\Delta$ are valid, and for $j\le m$ so is each cell's path, on the $n_i$ bits of its slot.
- **(b)** If $g\in U_1$, each $a_j$ with $0\le j\le m$ obeys rule (i) of $e_g$.
- **(c)** For all $i$ and all $p\in\Gamma_g$, the root $h^i$ opens at $p$ to $\mathsf{Pack}$ of $`\widehat{\mathsf{Out}}_p`$ under $`\mathsf{ek}_i`$. That circuit reads $p$, $\Delta$, the headers, the data at $p$, $U_0$ and $U_2$, and a label $\Lambda_i$ for the root of the search.

The label $\Lambda_i$ is recomputed from $`\widehat{\mathsf{Leaf}}_g`$, which reads $g$, $\Delta$, the entries with their paths, the headers and the data on $\Xi_g$. It is combined with each sibling in turn, at fixed levels of the chain, by $\widehat{\mathsf{Join}}$, which reads $\Delta$, the headers and the data on $U_0$.

$\mathsf{Ver}$ accepts $\pi=(\mathsf{rt},\pi_B)$ if $\pi_B$ is a valid batch proof for the circuit $I'$, which tests that $I(g;\mathsf{wit})=1$ and that $\mathsf{rt}$, a root of (X), opens at $g$ to $\mathsf{wit}$.

The prover's algorithm $\mathsf{Step}$ takes $\xi$, an accepted step object with frame $\varphi$, and accepted objects for the $y_j$. It sets $a_j$ to the run of $`\mathsf{Acc}(\Delta^{*};\tau_j)`$, labels each slot's search tree from all $T$ leaves, and computes the $A^i$ as in test (c). Then it computes the $h^i$, $\mathsf{rt}$ and $\pi_B$.

### Sizes

An array must hold a run of its own verifier, so we have to see that the sizes close. Starting from $\delta$, define in turn: $\lambda_b$, the $n_i$, and $H$ with $n_H$ above $n_1$ and the length of every entry; $\mathsf{Con}$, $\mathsf{Viol}$ and $\mathsf{Sec}$; $\mathsf{Leaf}$, $\mathsf{Join}$ and $\mathsf{Out}$; the chain's depth $d$, the sum of their depths with $\mathsf{Join}$ counted $\delta$ times; the $`\mathsf{ek}_i`$; $I$, $\mathsf{crs}$ and $\mathsf{Ver}$; and $`\Delta^{*}`$. Formats have fixed lengths, and outputs are refreshed to level $d$.

Nothing in this list depends on a later item. The length $|\omega|=O(|U_0|n_1)$ ignores $U_2$, $\mathsf{Sec}$ holds no $`\mathsf{ek}_i`$, $I$ holds neither $\mathsf{Ver}$ nor $\mathsf{Cmp}$, and $\mathsf{Ver}$ fills in $\Delta$. So $\mathsf{Ver}$ and $\mathsf{Sec}$ have polynomial size $\mathsf{p}(\lambda,L,r,\varsigma_0,\delta)$, which involves $T$ only through its logarithm. The bounds $\varsigma_0$ and $\varsigma_1$ may depend on $\delta$ too, polynomially. For steps with $n_A$ bits of data we take the least $\delta$ with $T=2^{\delta}\ge n_A+\varsigma_1+\mathsf{p}$, which exists because the right side is polynomial in $\delta$. Since $`(1+1/L)^L<3`$, the longest cell has

```math
n_1\le 3+2L(2+2\delta\kappa+\kappa_b)\le 5L\kappa_b
```

bits, and an object has at most $(L+1)Tn_1$.

## 5. Security of the compiler

The proof needs no induction over the history. For a bad message, a true statement $g$ makes wire $g$ consistent whatever the inputs' cells contain, short of a hash collision. So a break points straight at a false statement in its own batch proof.

**Theorem A3 (the compiler).**

- **(a)** For all $\mathsf{pp}$ and all randomness, $\mathsf{Step}$ on a frame that has $m\le r$ and passes $\mathsf{Link}$ outputs an accepted object for $y$.
- **(b)** Given $k_1$, trapdoor mode is $L\varepsilon_F$-close to the ordinary $\mathsf{pp}$.

Now let (D) hold, and let an adversary get $\mathsf{pp}$ in trapdoor mode and $`k_{L+1}`$, and choose $\mathsf{Cmp}$.

- **(c)** It finds a break with probability at most $`\varepsilon_S=T(\varepsilon_I+\varepsilon_X+\varepsilon_{ss}+\varepsilon_H)`$.
- **(d)** A deterministic algorithm $\mathsf{Ext}$ maps its accepted object with $\mathsf{Bad}(y)$ to an accepted step object with $\mathsf{Flt}(\varphi)$, except with probability $\varepsilon_S+\varepsilon_H$, or $\varepsilon_S$ if $\mathsf{Flt}$ is always 0.

*Proof.* (a) $\mathsf{Join}$ and $`\mathsf{Out}_p`$ read the same data in every statement, so the true siblings give one $\Lambda_i$, and one cell for each $(i,p)$. Accepted inputs supply the paths and pass test (b). No plaintext is tested.

(b) Replace $`\mathsf{ek}_L,\mathsf{ek}_{L-1},\ldots`$ in turn by uniform keys, using E3. The secret $S_i$ occurs only in $`\mathsf{ek}_i`$ and in later $k_j$, which are gone by then.

(c) Whether the output is a break at position $g$ can be decided from $\mathsf{pp}$, $\mathsf{Cmp}$ and $`k_{L+1}`$. So we may take $`\mathsf{crs}_g`$, bind (X) at $g$, and decrypt $\mathsf{wit}$ from $\mathsf{rt}$. If $I(g;\mathsf{wit})=0$, then statement $g$ of $I'$ has no witness. Otherwise Lemma A4 gives a collision. Sum over $g$.

(d) $\mathsf{Ext}$ peels one layer per round. It holds a $\tau$ with $o=1$ that satisfies $\mathsf{Acc}$ and $\mathsf{Bad}(y)$, and $T$ pairs that open $\alpha$. At first these come from $A^i$, with $i=\operatorname{rk}(\alpha)$. It decrypts them with $S_i$. If $\mathsf{Con}$ fails anywhere, the table and the pairs give a break. Otherwise the bits are accepting runs of $\mathsf{Acc}$ and $\mathsf{Sec}$. If $\mathsf{ty}=\mathsf{R}$, then $(\tau',\omega)$ is a break, since $`\operatorname{rk}(\alpha')<i`$. If $\mathsf{ty}=\mathsf{N}$, then $\tau'$ satisfies $\mathsf{Acc}$ and $`\mathsf{Bad}^{*}`$, and all $T$ inner pairs open $\alpha'$. When $o'=1$, $\mathsf{Ext}$ repeats at a higher rank, so there are at most $L$ rounds. When $o'=0$, it outputs $\tau'$ and the $T$ inner bits, whose root is the one in $\alpha'$ unless $H$ collides. ∎

**Lemma A4 (true statements give consistent wires).** Let (D) hold, and let $\mathsf{pp}$ be in trapdoor mode. Then a break at $g$, a witness with $`I[\Delta^{*},y,h](g;\mathsf{wit})=1`$ and the table together give a collision of $H$.

*Proof.* Let $i=\operatorname{rk}(\alpha)$, and suppose that there is no collision. Then $\omega$ and $\mathsf{wit}$ both hold the true entry at $g$, and the cells in $\omega$ are those of test (c). By E1 and (K), they decrypt to the outputs of $`\mathsf{Out}_p`$ on $(\omega^{\ell})=\operatorname{pt}(\Lambda_i)$. We show that these pass $\mathsf{Con}$, which contradicts $\mathsf{Viol}$. Call stage $\ell$ *sound* if:

1. the bits of $Y^{\ell}$ obey rule (i) on $U_0$, and at $g$ if $g\in U_1$;
2. $`\mathsf{Bad}^{*}(\alpha^{\ell})`$ holds;
3. the pairs of $Y^{\ell}$ open $\alpha^{\ell}$ on all of $\Xi_g$;
4. $t(\alpha^{\ell})\sqsubseteq t(\alpha^0)\prec\operatorname{ht}(y)$ and $`i_{\ell}>\ell`$.

Stage 0 is sound by tests (a) and (b) and condition (D). Now let stage $\ell$ be sound, with neither Nest nor Record applying, so that $`i_{\ell}<i`$ and $\alpha^{\ell}$ has $o=1$. If some $g'\in\Theta_g$ failed on $Y^{\ell+1}$, the leaf's $\omega^{\ell}$ would be a violation, by (3), test (a) and $`\Gamma_{g'}\subseteq\Xi_g`$. $\mathsf{Join}$ keeps a violation whatever the sibling is, so Record would apply. Hence every wire of $\Theta_g$ is consistent. This gives (1) for $Y^{\ell+1}$, and shows that its bits on $U_2$ are an accepting run of $`\mathsf{Sec}(k_{i_{\ell}},\Delta^{*},y(\alpha^{\ell});\ldots)`$.

If that run has $\mathsf{ty}=\mathsf{R}$, Carry applies. If it has $\mathsf{ty}=\mathsf{N}$, stage $\ell+1$ is sound: the run gives (2) and $t(\alpha^{\ell+1})\sqsubseteq t(\alpha^{\ell})^{-}$, hence (4), and rule (ii) on $\Theta_g$ gives (3). A sound stage $i-1$ has $`i_{i-1}\ge i`$, so $\mathsf{Out}$ stops at some sound stage.

It remains to check wire $g$ of the output. For $g\notin U_2$, rule (i) reads only $\Delta$ and bits of the origin, and holds by (1). For $g\in U_2$ the bits are true wire values, with $`\Delta^{*}`$ on $U_0$ by (1), so we need only that $`\mathsf{Sec}(k_i,\Delta^{*},y;\ldots)`$ accepts.

- *Nest.* We have (2). All set bits of $t(\alpha^{\ell})$ lie at positions $\ge i$, so by (4) they are set in $\operatorname{ht}(y)^{-}$.
- *Record.* We have (2), $`i_{\ell}<i`$ and the case's own test.
- *Carry.* The run above gives $`\mathsf{Bad}^{*}`$, $`\operatorname{rk}(\alpha^{\ell+1})<i_{\ell}<i`$, and $\mathsf{Viol}$ on $`k_{i_{\ell}}`$, which agrees with $k_i$ wherever $\mathsf{Viol}$ reads it.

Rule (ii) concerns only Nest. There $`i_{\ell}>i`$, so the cut keeps the bits that (3) opens. ∎

## 6. Proof of Theorem A1

We compile two ranked systems, with $L=\lambda$, the top height $`t^{*}=2^{\lambda}-1`$, and all of the prover's randomness set to zero. System 1 carries the fault, and System 2 is the clock.

$\mathsf{Gen}$ draws their parameters $`\mathsf{pp}_1`$ and $`\mathsf{pp}_2`$, the string of (P) on the same $H$ as $`\mathsf{pp}_1`$, and a target $`\eta\in\{0,1\}^{2\lambda}`$. It also draws a uniform key $`\mathsf{ek}_0`$ of (K), deep enough for a universal circuit $\mathsf{Univ}$. With it, anyone can compute the $\kappa$-bit string $`\gamma(z)=\widehat{\mathsf{Univ}}(\hat{k},[\![z]\!])`$.

$`\mathsf{Gen}^{*}(G)`$ takes $`\mathsf{ek}_0`$ from $\mathsf{Key}(G)$, puts $`\mathsf{pp}_1`$ in trapdoor mode, and sets $`\mathsf{td}=(\mathsf{pp},G,k_{L+1})`$. Now $\gamma(z)$ is the decider's encrypted verdict: it decrypts to $G(z)$ under the chain's last secret $`s_{\gamma}`$. We call $\gamma$ bad if it decrypts to 0. A proof is bound to $\gamma(z)$, and not to $z$ itself.

### System 1: the fault

The secret is $`k_1=s_{\gamma}`$. A message $y=(t,\gamma)$ has height $t$, and is $\mathsf{Bad}$ if $t\ge 1$ and $\gamma$ is bad. $\mathsf{Link}$ requires that $t=0$, or that $1\le t_j\prec t$ for all $j\le m$. $J$ is the least $j\le m$ with $\gamma_j$ bad, or 0 if there is none. $\mathsf{Flt}$ holds if $m\le r$, $\gamma$ is bad and $J=0$. Condition (D) is immediate.

The table $`F_{\beta}(A,x)`$ tests that the first $n_A$ bits of $A$ are a compliant tuple, and that $`x=(m,\gamma(z),\gamma(z_j)_{j\le m})`$. $\mathsf{Cmp}$ reads $x$ off the frame, and accepts if $`\mathsf{VP}(\mathsf{HT}(F_{\beta}),h^{L+1},x,\pi)`$ does. It also accepts an *identity step*, one with $m=1$ and $\gamma_1=\gamma$, for which the prover uses a zero array.

Identity steps let the prover *raise* inputs of different heights to $t-1$, which always satisfies $t-1\prec t$. To go from $t'\ge 1$ to any greater height, take the greater one, clear its bits below the highest position where the two differ, and then restore them from the top down. From 3 to 7, for example, the heights are 3, 4, 6, 7. Each is $\prec$ the next, and there are at most $L$ steps.

### System 2: the clock

Raising is so quick that anyone could reach $`t^{*}`$, so a proof must also show that its height was reached by counting. The clock at $t$ is a proof of exhaustive search, that none of $1,\ldots,t-1$ is a preimage of $\eta$ under $f$. A uniform $\eta$ almost never has a preimage, so the count can go on. But the reduction can plant $\eta=f(u)$ unnoticed. Then every clock beyond $u$ makes a false claim, which the secret $u$ recognizes. Theorem 1.7 of [Brakerski, Farber Brodsky, Paneth and Solomon](https://eprint.iacr.org/2026/678), on incremental proofs for languages that a trapdoor decides, is a related result.

As a ranked system, the clock has messages $y=t$ of height $t$, with $r=1$, $\mathsf{Cmp}=1$, $\mathsf{Flt}=0$ and $J=m$. $\mathsf{Link}$ allows a start, with $m=0$ and $t=1$, or a tick, with $m=1$, $t=t_1+1\ge 2$ and $f(t_1)\ne\eta$. The secret is $k_1=u$, and $t$ is $\mathsf{Bad}$ if $t>u$. Condition (D) holds when $f(u)=\eta$ and $u\ge 1$, since $t>u$ then forces $m=1$, $t_1\ge u$ and $t_1\ne u$.

### The PCD system

A proof takes one of two forms, tagged and padded to one length. The ordinary form is a height $`1\le t<t^{*}`$, with accepted objects for $(t,\gamma(z))$ in System 1 and for $t$ in the clock. The other keeps the system complete when the clock can go no further. It is an accepted object for $(0,\gamma(z))$ with a reusable *pass*, which is a preimage of $\eta$ or an accepted clock object for $`t^{*}`$.

If no input has a pass, $\mathsf{P}$ sets $t=1+\max t_j$, or $t=1$ at a source. If $m\ge 1$ and $f(t-1)=\eta$, then $t-1$ is a pass. Otherwise $\mathsf{P}$ ticks the clock of a highest input, or starts one, and this is a pass if $`t=t^{*}`$. If it now has a pass, old or new, $\mathsf{P}$ keeps it and sets $t=0$. If not, it raises all inputs to $t-1$. Finally it runs $\mathsf{Step}$ on the step object with array $\nu$ and the proof of (P).

*Completeness* follows from Theorem A3(a) and (P). *Trapdoor hiding* costs $L\varepsilon_F+\varepsilon_K$, since after Theorem A3(b) nothing uses $`s_{\gamma}`$.

*Extraction.* On a proof without a pass, $\mathsf{E}$ runs $\mathsf{Ext}$. The step object that it returns satisfies $\mathsf{Flt}$, so it is not an identity step, and $\mathsf{VP}$ accepts for its array. Except with probability $\varepsilon_P$, that array holds a compliant tuple with the stated verdicts, which is a fault.

It remains to show that an adversary gets no pass. The target $\eta$ has a preimage with probability at most $2^{-\lambda}$. Whether a clock object for $`t^{*}`$ is accepted is public, so we may replace $\eta$ by $f(u)$, where $`1\le u<t^{*}`$ except with probability $2^{1-\lambda}$. Then we put $`\mathsf{pp}_2`$ in trapdoor mode and apply Theorem A3(d). Each reduction makes $\mathsf{td}$ itself and runs the adversary once. In all, extraction fails with probability at most

```math
\varepsilon_S^{(1)}+\varepsilon_H+\varepsilon_P+\varepsilon_f+L\varepsilon_F+\varepsilon_S^{(2)}+3\cdot 2^{-\lambda},
```

where the superscripts name the two systems.

*Lengths.* We have $n_A=O(rn_z+n_w)$, $\varsigma_0=\operatorname{poly}(\lambda,r)$, $n_F=\operatorname{poly}(\lambda,\bar{s},|\mathsf{C}|)$ and $\varsigma_1=\operatorname{poly}(\lambda,r,\mu,\delta)$. So $\delta=O(\log\lambda+\mu)$ and $T\le 2n_A+\mathsf{p}(\lambda,r,\mu)$. The parameters have $\operatorname{poly}(\lambda,\bar{s},r,\mu)$ bits, and $\mathsf{P}$ and $\mathsf{V}$ run in time $\operatorname{poly}(\lambda,\bar{s},|\mathsf{C}|)$. The index $\beta$ enters only $\mathsf{Cmp}$ and $`F_{\beta}`$, so it may be chosen after $\mathsf{pp}$. ∎

For a proof with a pass we prove only completeness, so this system has a cap that the circular one lacks. But it is a cap on height, which takes $2^{\lambda}-1$ steps to reach, whereas a cap of $2^{\lambda}$ on the tree size could be reached by sharing at depth $\lambda$.

When the messages carry their own bounded heights, no clock is needed.

**Corollary A5 (bounded heights).** Let $\bar{s}$ be a polynomial and $`1\le D<t^{*}`$. Under LWE, System 1 alone, with no clock and no pass, gives a PCD system for $\mathsf{C}^{\le D}$ with fault extraction for the deciders of size at most $\bar{s}$ that ignore heights. The system's sizes are independent of $D$.

*Proof.* Let $t$ be the message's height plus 1. The prover raises its inputs as before, and $\mathsf{E}$ gives the fault's output height 1 and its inputs height 0. ∎

## 7. Proof of Theorem A2

A proof in Theorem A1 gives away its history in three ways. Its ciphertexts are deterministic functions of its inputs, its batch proofs depend on their witnesses, and it shows its height. The first two have familiar cures. With fresh randomness, a cell under a uniform key forgets what it packs (E2), and a witness-indistinguishable proof can cover a batch proof.

The height is harder. We would like to keep it in an encrypted counter, but every rerandomization adds noise, and a key could clear its own noise only by decrypting its own ciphertexts, which is circular. So we never clear it. A digit of our counter is a noisy phase on a *wheel*, and a step moves it without reading it, by $3/8$ of a turn, give or take $1/8$ for the new noise.

Without noise, a wheel that starts at $1/8$ goes to $4/8$ and $7/8$, then passes zero and lands on $2/8$. Passing zero moves the next wheel, as in an odometer. Each digit keeps the higher digits inside it, under layers of encryption. Now cut each wheel into four *arcs*. Whatever the noise, a move either passes zero or reaches a higher arc. So the first wheel that does not pass zero, together with its new arc, can serve as the rank. It names a key later than those of all the layers down to that digit's own. Under that key the step strips these layers and nests the higher digits again, unopened and unmoved.

### (Z) Hiding the batch proof

We follow Section 5 of [Canetti, Lombardi and Wichs](https://eprint.iacr.org/2018/1248), and repeat the Hamiltonicity protocol on $\mathsf{v}$ nodes $\lambda_Z$ times. The prover commits to a random cycle with $`\mathsf{Enc}(\mathbf{A}_Z,\cdot)`$. On challenge 0 it opens everything. On challenge 1 it sends a uniform permutation that takes the cycle to the witness, and opens the non-edges to 0. The $\lambda_Z$ challenges come from the correlation-intractable hash for circuits of [Peikert and Shiehian](https://eprint.iacr.org/2019/158) (Corollary 5.2), with its pseudorandom key made uniform. We take for $\lambda_Z\ge\lambda$ the output length of this hash, and $\varepsilon_Z$ is its error under a uniform key. Completeness holds for all keys.

- **Z1.** The largest statistical distance between proofs from two witnesses, over all statements and pairs of witnesses, has mean at most $\varepsilon_W=2\lambda_Z\mathsf{v}^2\cdot 2^{-\kappa}$ over uniform $`\mathbf{A}_Z`$. To see this, let $\varepsilon$ be the distance of $`\mathbf{A}_Z\xi`$ from uniform, which has mean at most $2^{-\kappa}$ and is also the distance of a commitment to either bit. Swap one repetition with the rest fixed. At challenge 0 the output ignores the witness. At challenge 1 it is a restriction of the distribution of the first message and the answer to 1. Replacing the unopened commitments by uniform vectors moves that distribution by at most $\mathsf{v}^2\varepsilon$, and leaves one that ignores the witness.
- **Z2.** If $`\mathbf{A}_Z`$ is an LWE matrix, its secret extracts a witness. Except with probability $\varepsilon_Z$, some repetition has challenge 0 and a decrypted graph that is not a cycle, or challenge 1 and a cycle. The first cannot be accepted, and in the second the permuted cycle is a witness.

$\mathsf{Ver}$ becomes the verifier of (Z), through a witness-preserving reduction, for the statement "there is a $`\xi^{*}`$ with $`c^{*}=\mathsf{Enc}(\mathbf{A}^{*},0;\xi^{*})`$, or a pair $(\mathsf{rt},\pi_B)$ that passes". That pair is now a witness, and is not sent. The first branch is the simulation trapdoor of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010). Nobody generates a secret for it, since $`\mathbf{A}^{*}`$ and $`c^{*}`$ are uniform public strings, but whoever found a $`\xi^{*}`$ could forge proofs.

In the proof of Theorem A3(c) we make both matrices LWE matrices and $`c^{*}`$ an encryption of 1, and extract by Z2. A break is decided without their secrets, so the statement may depend on $\mathsf{pp}$. This adds $2\varepsilon_A+2^{-\kappa}+\varepsilon_Z$ to $\varepsilon_S$.

### The hidden counter

The counter also does the clock's search. Nobody can now test in public whether the count is a preimage of $\eta$, so the counter tests that under encryption, and *latches* a preimage by keeping it in a register.

**Keys.** Put $L=3\lambda+2$. Each digit $`j<\lambda`$ has a wheel key $K_j^0$ and a key $K_j^1$. For each arc $\vartheta=1,2,3$, it also has a key $`K_{j,\vartheta}^2`$ for the higher digits and a key $`K_{j,\vartheta}^3`$ for its register. The order starts with $`s_{\gamma}`$. Then come $`K_j^0,K_j^1,K_{j,1}^2,K_{j,2}^2,K_{j,3}^2`$ for $j=0,\ldots,\lambda-1$, then the $`K_{j,\vartheta}^3`$ likewise, and last a key $`K_{\top}^3`$. Under $\mathsf{Gen}$ all are uniform. A real one is the $\mathsf{Key}$ of (E) on all earlier secrets.

A wheel key differs, in adding to (K) only the matrices $`\mathbf{C}_{\iota}`$ and an $\mathbf{M}$ of $3\mathsf{k}$ columns, with noise $\chi$, in dimension $\lambda$ modulo $\mathsf{q}$. Here $\mathsf{k}=(\lambda+1)\log_2\mathsf{q}$, and $\mathsf{q}$ is the least power of 2 with $\mathsf{q}\ge 8(\mathsf{k}n_s+3)\mathsf{k}B$. If the $`c_{\iota}`$ encrypt the bits of a vector $v$, then

```math
\mathsf{Copy}_j(v)=\sum_{\iota}\mathsf{Boot}(c_{\iota};0,\mathbf{G}[\iota])+\mathbf{M}\xi
```

has the phase of $v$ to within $\mathsf{q}/8$.

**Reading a counter.** A counter is a nested string $\sigma=\Sigma_0$, with $\Sigma_j=(\zeta_j,\Phi_j)$. Innermost is $`\Sigma_{\lambda}=(\mathsf{wr},R_{\top})`$, a bit that marks an overflow and a last register. The wheel $\zeta_j$ is in arc $\vartheta_j=\lfloor 4\operatorname{phase}(\zeta_j)/\mathsf{q}\rfloor$, and $K_j^1$ opens the cell $\Phi_j$ to $(\mathsf{on},R,\mathsf{body})$. Digit $j$ is *on* if $\mathsf{on}=1$ and $\vartheta_j\ge 1$. In that case $`K_{j,\vartheta_j}^2`$ opens $\mathsf{body}$ to $`\Sigma_{j+1}`$, and $`K_{j,\vartheta_j}^3`$ opens $R$ to the register $`\mathsf{reg}_j`$. Otherwise $`\Sigma_{j+1}`$ is a prefix of $\mathsf{body}$.

The *count* $n=\sum_j 2^j[\vartheta_j\ge 2]$ reads each wheel's upper half as a 1. We write $\mathsf{Cur}$ if $n$ or some $`\mathsf{reg}_j`$ is a preimage of $\eta$, and $\mathsf{Old}$ if $`R_{\top}`$ holds one. The counter is latched, $\mathsf{Lat}$, if $\mathsf{Cur}$ holds, or if $\mathsf{Old}$ holds and $n$ is below the clock's secret $u$.

**Advancing it.** $\mathsf{Inc}(\varphi;\xi)$ advances the counter $\sigma_J$ of the blamed input, whose parts we mark with primes, and starts afresh if $J=0$. The prover knows neither $J$ nor which wheels pass zero, so it prepares every outcome and lets a circuit choose. Each circuit parses as much of $\sigma_J$ as it needs, and has the strings already made as constants.

First $`R_{\top}`$ packs, under $`K_{\top}^3`$, the first preimage among $n'$ and all the $`\mathsf{reg}'_j`$. A register packs zeros if $J=0$ or there is no preimage. Then, for $j$ from $\lambda-1$ down to 0:

1. $\zeta_j$ is $`\mathsf{Copy}_j`$ of $`\zeta'_j+(0,3\mathsf{q}/8)`$, or of $(0,\mathsf{q}/8)$ if $J=0$.
2. For each $\vartheta$, the cell $`M_{j,\vartheta}`$ packs $`\Sigma'_{j+1}`$ under $`K_{j,\vartheta}^2`$, and $`R_{j,\vartheta}`$ packs the first preimage among $`n',\mathsf{reg}'_0,\ldots,\mathsf{reg}'_j`$ under $`K_{j,\vartheta}^3`$. Both pack zeros unless $J\ge 1$ and $`\vartheta'_j<\vartheta`$.
3. $\Phi_j$ packs $`(1,R_{j,\vartheta_j},M_{j,\vartheta_j})`$ if $J\ge 1$ and $`\vartheta_j>\vartheta'_j`$, and otherwise $`(0,0,\Sigma_{j+1})`$. The bit $\mathsf{wr}=[J\ge 1]$ of $`\Sigma_{\lambda}`$ is computed inside the circuit.

Thanks to the condition $`\vartheta'_j<\vartheta`$, every circuit reads only earlier keys. There are at most $`2\lambda+1<L`$ layers, so lengths stay within $5L\kappa_b$. The outermost strings, $\zeta_0$ and $\Phi_0$, use the randomness $\xi$.

The count may fall, but the clock needs only that it never skips a value on the way up.

**Lemma A6 (the counter).** For real keys, all strings and all randomness, $J=0$ gives $n=\mathsf{wr}=0$. For $J\ge 1$, let $i$ be the least digit whose new wheel has $`\vartheta_i>\vartheta'_i`$. If there is none, put $i=\lambda$ and call the step a *wrap*. Then:

- Digits $`j<i`$ are off, with $`\vartheta'_j\ge 2>\vartheta_j`$. If $`i<\lambda`$, digit $i$ is on and $`\Sigma_{i+1}=\Sigma'_{i+1}`$.
- We have $n\le n'+1$. A wrap has $`n'=t^{*}`$, $n=0$ and $\mathsf{wr}=1$.
- If $f(u)=\eta$ and $u\ge 1$, then $\mathsf{Lat}'$ implies $\mathsf{Lat}$.

*Proof.* At $J=0$ the phases lie in $[0,\mathsf{q}/4]$. Otherwise a phase moves by between $\mathsf{q}/4$ and $\mathsf{q}/2$, so its arc rises, or falls from the upper half to the lower. By E1 the new counter reads as it was packed, and $n-n'\le 2^i-(2^i-1)$.

A preimage in a register above digit $i$ stays there. If $n'$ or a register up to digit $i$ is a preimage, one enters $`R_{i,\vartheta_i}`$, or at a wrap it enters $`R_{\top}`$, with $`n=0<u`$. Finally, under $\mathsf{Old}'$ and $`n'<u`$ there is no wrap, so $`R_{\top}`$ stays. Then $n\le u$, and $n=u$ gives $\mathsf{Cur}$. ∎

### The two systems

Both systems have messages $y=(\gamma,\sigma)$ and the $J$ of System 1 in Section 6, and $\mathsf{Link}$ tests $\sigma=\mathsf{Inc}(\varphi;\xi)$. Heights are read off the digits that are on, through $`t^{\circ}=\sum_{j\text{ on}}2^{3j+\vartheta_j}`$, with $\top=2^{L-1}$ as a top bit.

| | System 1: the fault | System 2: the clock |
|-|-|-|
| Secret $k_1$ | $`s_{\gamma}`$ and the secrets of the $K^0,K^1,K^2$ | also those of the $K^3$, and $u$ |
| $\mathsf{Bad}$ | $\gamma$ is bad and $\mathsf{wr}=0$ | $\mathsf{Lat}$ fails, and either $\mathsf{wr}=1$ or $n>u$ |
| $\operatorname{ht}$ | $\top+t^{\circ}$ | $`\max(1,\top\cdot[n<u]+t^{\circ})`$ |
| $\mathsf{Flt}$; $\mathsf{Cmp}$ | as in Section 6 | 0; 1 |

A proof is $\sigma$ with accepted objects for $y$ in both systems, and $\mathsf{P}$ runs $\mathsf{Inc}$ and then $\mathsf{Step}$ in each. One $\delta$ serves throughout, and the sizes still close with $\varsigma_0=\operatorname{poly}(\lambda,r,\delta)$.

*Condition (D).* Let the counter's keys be real. With $J\ge 1$ and no wrap, the lowest set bit of the height is $2^{3i+\vartheta_i}$, and each of the input's bits below $\top$ is either lower or shared. In System 1, $\mathsf{wr}=0$ and $J\ge 1$ exclude a wrap, so $\mathsf{wr}'=0$ and the input is bad.

In System 2, let $f(u)=\eta$ and $u\ge 1$, as in Section 6. A bad output has $J\ge 1$, and $\mathsf{Lat}'$ fails by Lemma A6, so $n'\ne u$. At a wrap $`n'=t^{*}>u`$, so the input is bad and lacks the bit $\top$, which is the output's whole height. Otherwise $\mathsf{wr}'=\mathsf{wr}$, and $n>u$ gives $n'>u$, so again the input is bad. Also $`n'<u`$ gives $`n<u`$, so the output keeps the bit $\top$ if the input has it.

*Fault extraction.* $`\mathsf{Gen}^{*}`$ makes $`\mathsf{ek}_0`$, the counter's keys and $`\mathsf{pp}_1`$ real, and gives out their secrets. Trapdoor hiding costs $(L+8\lambda+1)\varepsilon_F+\varepsilon_K$. On a proof of a bad $z$ with $\mathsf{wr}=0$, extraction fails with probability at most $\varepsilon_S^{(1)}+\varepsilon_H+\varepsilon_P$, as before.

So let $\mathsf{wr}=1$, which takes the place of a pass. $\mathsf{Cur}$ or $\mathsf{Old}$ would show a preimage of $\eta$. That neither holds can be decided from $\eta$ and the counter's secrets, so we may switch $\eta$ and $`\mathsf{pp}_2`$ as in Section 6. The message is then bad in System 2, and the bound of Section 6 holds.

*The output's distribution.* By the leftover hash lemma, some $`\xi^{*}`$ fits $`c^{*}`$ except with probability $2^{-\kappa}$. Fix $\sigma$ and all cells, and swap both witnesses to $`\xi^{*}`$ by Z1. Then apply E2 to each cell and to $\Phi_0$, and the same argument to $\zeta_0$. What remains depends only on $(\mathsf{pp},\beta,z)$. Each swap costs a distance that depends on $\mathsf{pp}$ alone, so the largest distance, over $\beta$, tuples and input proofs, has mean at most $2\varepsilon_W+(2LT+4)2^{-\kappa}$. ∎

Hiding the history needs fresh randomness at every step, and parameters from $\mathsf{Gen}$.

## 8. Part A: trapdoor languages, the limits and the price

**Trapdoor languages.** [Brakerski, Farber Brodsky, Paneth and Solomon](https://eprint.iacr.org/2026/678) study *mergeable arguments* for languages that a trapdoor decides. In Example 19 of [the companion page](fault-extracting-pcd.md), the messages are instances $x$ of NP languages $`L_{\beta}`$, a source supplies a witness $w$ with $V_L(\beta,x,w)=1$, and every other step applies an instance merger $\mathsf{IM}$ to at most $r$ instances. Corollary 20 there merges such proofs at a fixed length with the circular system. Theorem A1 does it without circular security.

**Corollary A7 (trapdoor languages).** In that example, let instances, witnesses and the operations $u$ have polynomially bounded lengths. Let a trapdoor $\theta$ be sampled together with $\beta$, and let $`L_{\theta}^{*}`$ be sets that circuits of size at most a polynomial $\bar{s}$ decide, with $`\mathsf{IM}(\beta,u,(x_1,\ldots,x_m))\in L_{\theta}^{*}\cup\{\bot\}`$ for all $u$ and all $`x_1,\ldots,x_m\in L_{\theta}^{*}`$. Under LWE, the predicate has a PCD system of fixed length $\operatorname{poly}(\lambda)$ with fault extraction for the sets $`L_{\theta}^{*}`$ of good instances. Every fault is a source $`(x;\,;w)`$ with $V_L(\beta,x,w)=1$ and $`x\notin L_{\theta}^{*}`$.

*Proof.* Apply Theorem A1. A compliant tuple with inputs is not a fault, since $`L_{\theta}^{*}`$ is closed under merging. ∎

The arity is bounded, and proofs grow with the data of one step. There is no bound on the depth, and no need for the weight that must rise at every merge in that paper's Definition 3.1. Soundness refers to the set $`L_{\theta}^{*}`$, which may differ from $`L_{\beta}`$. By Lemma 6 of the companion page, the system is sound if faults are hard to find given $\beta$ and the decider, and in particular if $`L_{\beta}\subseteq L_{\theta}^{*}`$, when there are none.

The decider depends on $\theta$, so the pair $(\beta,\theta)$ must be drawn independently of $\mathsf{pp}$, though it may be drawn later. An index that the adversary makes after seeing $\mathsf{pp}$ is covered only for a decider fixed beforehand. If one $\mathsf{pp}$ serves $K$ independent pairs and the adversary picks among them, a union bound multiplies the soundness error by $K$. Many proofs for one pair add no factor, since the adversary holds the decider, and can test them and output the first that wins.

**Limits.** Messages are public, and encrypted data are only copied and tested. The clock ignores the messages, so $`t^{*}`$ empty ticks, done once for a given $\mathsf{pp}$, would give a pass that any proof can use. In Theorem A2 a wrap likewise ends the guarantee. The circular system extracts from honestly made proofs at every depth, and it is open whether that can be kept without circular security.

**The price.** A bit of a message takes a cell in each of $L$ slots, which comes to $\tilde{O}(\delta\lambda^6)$ bits, against $\kappa+1=\tilde{O}(\lambda)$ in the circular system. The fixed cost is far larger, because an array has a position for each wire of its own verifier. [We compute](../../code/recursion/lwe-proof-carrying-data/sizes.py) lower bounds from two groups of wires alone ([output](../../code/recursion/lwe-proof-carrying-data/sizes.out)). At $\lambda=128$ the wires for the secrets $k$ force $T\ge 2^{119}$. The matrices $`\mathbf{W}_j`$ are constants of $\mathsf{Ver}$, and at one wire per bit they force $T\ge 2^{167}$. Then $n_1>2^{60}$, and a proof in Theorem A1 has $2T\sum_i n_i>2^{234}$ bits. In the reduction to base LWE, the term $T\varepsilon_H$ loses a factor $Tn_H(2\log_2 n_H+1)>2^{234}$. The matrices alone also give $\mathsf{pp}$ more than $2^{166}$ bits for each system, and $\mathsf{V}$ hashes the whole proof.

[Two further groups](../../code/recursion/lwe-proof-carrying-data/further_sizes.py) are larger ([output](../../code/recursion/lwe-proof-carrying-data/further_sizes.out), with the other figures below). The witness of one statement holds an input's cells in every slot at every position of $U_2$, and $\mathsf{rt}$ spends $\kappa$ bits on each of its bits. This forces $T\ge 2^{199}$. And the circuit $I$, which $\mathsf{Ver}$ holds, evaluates $`\mathsf{Leaf}_g`$ under encryption, which decrypts a cell at each of those positions. For the direct circuit, count one gate for each position and each bit of $S_1$, and for each gate one bootstrapping, with its table of $n_sq$ vectors of $\kappa$ bits (Definition 43 of the companion page). One slot and one stage then give $T\ge 2^{303}$, with a proof and a loss above $2^{371}$.

In these figures 128 is the dimension of base LWE, against 512 for ML-KEM-512, and is not a security level. There $q=2^{42}$, and with noise of standard deviation $\sqrt{\lambda}$ the [primal attack](../../conventions.md#lattices) needs a block size of at most 50. By the same estimate, base LWE reaches the block size 624 of ML-DSA-65 near $\lambda=2{,}760$, where the matrices give a proof of more than $2^{324}$ bits and a loss above $2^{321}$. The estimate allows $4\lambda$ of the $2^{40}$ samples that base LWE gives there, and the block size is the same from $2\lambda$ to $16\lambda$. These figures leave out the batch argument, which adds to the length and rests on an instance of LWE of its own.

The bound is void at $\lambda=2{,}760$ too. A reduction draws $\mathsf{pp}$, hashes a table of $T$ entries and reads the adversary's proof, so $\varepsilon_A$ is taken at a size above $2^{324}$, while block size 624 costs $2^{182}$. If we model $\varepsilon_A$ as size divided by $2^{0.292b}$, for block size $b$, then loss times size falls below that cost near $\lambda=8{,}950$, or near 13,850 with the evaluation counted.

The other assumptions cost more. At $\lambda=128$, trying all $2^{\lambda}$ seeds of $f$ is cheaper than reading a proof, so $\varepsilon_f$ is close to 1 at the reduction's size, for any $f$ of fewer than $2^{100}$ gates. The generic $f$ of (G) draws a secret of base LWE from its seed. At $\lambda=2{,}760$ a uniform secret fits only up to dimension 70, where the block size is at most 50. The alternative form avoids this but has $L=n_s$, and the matrices then give a proof of more than $2^{319}$ bits at $\lambda=128$ and $2^{414}$ at $\lambda=2{,}760$, with losses above $2^{314}$ and $2^{405}$. Theorem A2 has $L=3\lambda+2$, which gives more than $2^{259}$ and $2^{349}$ bits. Its modulus $\mathsf{q}$ is $2^{68}$ at $\lambda=2{,}760$, where the block size is 457, and it reaches 624 near $\lambda=3{,}570$.

## 9. Part B: a barrier to extracting a fault

Take a binary tree with $N$ leaves, each holding its own signed random string, and let the decider call one path from the root bad. The fault is the leaf on that path, so an extractor must recover that leaf's string. A proof of $`n_{\Pi}`$ bits has room for at most about $`n_{\Pi}/\lambda`$ of the strings, and the prover had better keep the right one.

In Part A it does so unknowingly, steered by the decider that $`\mathsf{Gen}^{*}`$ encrypts in $\mathsf{pp}$. But let the decider hold a random key longer than $\mathsf{pp}$, and pick the path by hashing that key with a fresh seed. Then $\mathsf{pp}$ says almost nothing about the path, and the prover can do no better than to keep leaves at random.

### The predicate and the bound

Letters are local to this section. Fix a perfectly correct, EUF-CMA secure signature scheme with a deterministic signer, which circuits of size $S$ forge with probability at most $\varepsilon_s(S)$. The index $\beta$ is the verification key for a signing key $\mathsf{sk}$. A message is $(a,t,p)$, with a seed $a\in\mathbb{F}^2$ for $\mathbb{F}=\mathrm{GF}(2^{5\lambda})$, a tag $t$ of $\lambda$ bits, and a path $p$ of at most $\lambda$ bits, written with its length. An inner step derives $(a,t,p)$ from $(a,t,p0)$ and $(a,t,p1)$. A source holds a string $x$ of $2\lambda$ bits and a signature on $(a,t,p,x)$. This one predicate $\mathsf{C}$ serves every depth $D$.

Let $`n_{pp}`$ bound the length of $\mathsf{pp}$. The decider's key $K$ has $`n_{pp}+4\lambda+1`$ uniform bits, read as a polynomial over $\mathbb{F}$ with $K(0)=0$ and degree at most $2^{\lambda}$. Let $`Y=(t^{*},j)`$ be the first $2\lambda$ bits of $a_2K(a_1)$. The decider $G_K$, of size $`O((n_{pp}+\lambda)\lambda)`$, calls $(a,t,p)$ bad if $`t=t^{*}`$ and $p$ is a prefix of $j$. The tag only makes bad messages rare. A bad inner output has a bad input, so the faults are the bad sources.

**Lemma B1 (the path is hidden).** Let $u$ be independent of $K$. Let $\mathsf{pp}$, which may depend on both, be a string of at most $`n_{pp}`$ bits or a refusal, and let $a$ be fresh and uniform. Then $Y$ is within statistical distance $2^{-\lambda}$ of uniform, given $(u,\mathsf{pp},a)$.

*Proof.* Two keys give the same $Y$ with probability at most $2^{-4\lambda}+2^{-2\lambda}$. By Lemma 2.2(b) of [Dodis, Ostrovsky, Reyzin and Smith](https://eprint.iacr.org/2003/235), $K$ keeps $4\lambda$ bits of average min-entropy. The leftover hash lemma then gives the distance $\frac{1}{2}(2^{1-2\lambda})^{1/2}$. ∎

For $N=2^d$ with $d\le\min(D,\lambda)$, the adversary $A_N$ has advice $(\mathsf{sk},K)$ and size $N\operatorname{poly}(\lambda)$. It refuses a $\mathsf{pp}$ that is too long. Otherwise it draws $a$, sets $`t=t^{*}`$, and draws and signs a string $x_i$ for each path $i$ of length $d$. It runs $\mathsf{P}$ up the tree, with node $p$ at height $d-|p|$, and cuts each proof to $`n_{\Pi}`$ bits. Its output is the root, which is bad, so under $\mathsf{Gen}$ it always wins.

**Theorem B2 (the loss grows with the tree).** Take any PCD system for $\mathsf{C}^{\le D}$ with $`|\mathsf{pp}|\le n_{pp}`$ and $`|\Pi|\le n_{\Pi}`$, let $`\mathsf{Gen}^{*}`$ also receive $\beta$, and put $`c=(n_{\Pi}+\lambda+1)/\lambda`$. Over the choice of $(\beta,\mathsf{sk},K)$, against $A_N$, the extractor outputs a fault with probability at most

```math
\frac{c-1/\lambda}{N}+2^{1-\lambda}+\varepsilon_s(N\operatorname{poly}(\lambda)).
```

So if $\bar{s}\ge|G_K|$ and $X$ contains the roots, the loss on $X$ is $\rho\ge N/c$, for every polynomial $N=2^d\le 2^D$ and all large $\lambda$.

*Proof.* A fault on an unsigned text is a forgery. Any other fault names $x_J$, where $J$ is the first $d$ bits of $j$. Put $v=(\beta,\mathsf{sk},\mathsf{pp},a,t)$. The $x_i$ are independent of $(v,K,\mathsf{td})$, and $\Pi$ is a function of $v$ and the $x_i$. So for each $v$ and $i$ we may fix the $\mathsf{td}$ that best finds $x_i$, which makes the extractor a map $g_i(\Pi)$. By Lemma B1 we may take $J$ uniform given $v$.

It remains to count the $i$ with $g_i(\Pi)=x_i$. With $y=\lceil c\rceil$, a union bound over proofs and sets of leaves shows that there are at least $y$ with probability at most $`2^{n_{\Pi}+1}N^y2^{-2\lambda y}\le 2^{-\lambda}`$. Otherwise there are at most $y-1\le c-1/\lambda$. For the loss, fix for each $\lambda$ a triple $(\beta,\mathsf{sk},K)$ on which the extractor does no better than its mean. ∎

**Corollary B3 (the answer to Question B).** Let there be one-way functions secure against circuits. For this predicate:

- **(i)** The answer to Question B is no unless $D=O(\log\lambda)$, even with $\rho=\operatorname{poly}(\lambda,D,\bar{s})$.
- **(ii)** For large $\lambda$ and $D>\log_2 c$, fault extraction for size $\bar{s}$ forces $`n_{pp}\ge\Omega(\bar{s}/\lambda)-O(\lambda)`$.
- **(iii)** Corollary 39 of [the companion page](fault-extracting-pcd.md), given its batch argument, has loss $2^h$ on heights up to $h\le D$. For $h=O(\log\lambda)$ and deciders as large as $G_K$, this is tight up to a factor $O(c)$.

*Proof.* One-way functions give the signatures. For (i), $`n_{pp}`$ fixes the $\bar{s}$ that Theorem B2 needs, and leaves $N$ free. For (ii), fault extraction has loss 1, so $N>c$ forces $`\bar{s}<|G_K|`$. For (iii), take $N=2^h$. ∎

### Soundness for the same predicate: a sketch

The adversary $A_N$ holds the signing key, so it shows no scheme unsound. Suppose instead that an adversary must ask a signer, who signs only good sources, and that it asks on $Z$ messages. A reduction then needs only some unsigned leaf, which need not be the fault. In a large tree most leaves are unsigned, and in a small tree the bad one is easy to guess.

We assume a rate-1 *functional* batch argument, in which a hidden machine picks the statement to extract. It is Definition 36 of the companion page, with these changes. The prover and verifier also receive a tag of at most $2^{\lambda}$ bits, whose length counts in their times. The generator receives a machine that maps tags to positions, and a unary bound on its running time. Keys are indistinguishable for machines of equal size and equal bounds, and extraction holds for the tags on which the machine answers with a position within its bound. A proof is longer than a witness by at most a fixed polynomial in $\lambda$.

[Paneth and Pass](https://eprint.iacr.org/2026/662) obtain a close relative from LWE in their Theorem 3.2, by applying the transformation of [Farber Brodsky, Choudhuri, Jain and Paneth](https://eprint.iacr.org/2024/899) to the rate-1 arguments of [Döttling, Malavolta and Paneth](https://eprint.iacr.org/2026/003). That form differs in details, such as fixing the statements' time bound in advance, so we take ours as a hypothesis.

Draw $K$ without using $\mathsf{sk}$, and take $G=G_K$; the argument needs this decider. We follow the system and the analysis in Step 1 of Paneth and Pass's Section 1.2, with one key for each length $|p|$ and no steps with a single input. Proofs show leaf counts, which are 1 at a source and otherwise $n=n_0+n_1\le 2^{\lambda-|p|}$, with $n_b\ge 1$. The reduction walks down, extracting child $b$ with probability $n_b/n$. They track $[z\text{ is bad}]/n$ along this walk, and we add a term for the unsigned leaves. If $\operatorname{ask}(z)$ counts the asked messages at or below $z$, the potential

```math
\max\big(0,\ 1-\operatorname{ask}(z)/n,\ [z\text{ is bad}]/n\big)
```

does not fall in the mean. It is at least $1/(Z+1)$ at a bad root, and 0 at a source that the signer signed. It lies in $[0,1]$, and is computed from the output, $K$, the queries, the earlier trapdoors and the current step's randomness. So each step of the walk costs one key swap and one extraction error. With such a batch argument, LWE and unforgeability should give soundness, with a reduction that loses a factor $Z+1$.

### What Part B leaves open

The tree of $A_N$ shares nothing. So Theorem B2 does not touch what [Brakerski, Farber Brodsky, Paneth and Solomon](https://eprint.iacr.org/2026/678) call the *maximal tree barrier*: a loss that grows with the tree size, which sharing can make exponential. Nor does it cover extractors that see oracle queries. The *general case* remains open, even for deterministic computations. It asks to pass that barrier at polynomial hardness, with no ideal model, without the assumptions of [Chakraborty et al.](https://eprint.iacr.org/2025/311), and with a prover that does not pay the time to decide good messages.

With $\mathsf{Gen}$, $\mathsf{P}$ and $\mathsf{V}$ independent of $\bar{s}$, four relaxations of Question B are also unsettled in general:

- a loss $\operatorname{poly}(\lambda,D,|A|)$ that grows with the adversary's size, which would suffice for soundness;
- deciders that are short but slow;
- deterministic predicates beyond Corollary C4;
- polynomially many messages, where a good output may have a bad input.

For the last, [the page on free wiring](free-wiring-price.md) gives an asymptotic lower bound on the loss of one class of black-box reductions, and derives how that loss grows with the depth. Corollary 12 of [the page on directed transitive signatures](../signing/directed-transitive-signatures.md) treats the merging of paths.

## 10. Part C: a loss that counts distinct messages

Take a circuit of depth $D$ and $N$ gates, wired by a small circuit, and let each party prove one gate's value from proofs for its two inputs. The tree size can be about $2^D$, though there are only $N$ true values. The decider has to evaluate the large circuit, so encrypting it as in Part A would make every party pay for the whole computation.

We encrypt instead a short random *aim*, which in the security proof *hits* each message with probability about $\lambda/N$. A proof carries, under encryption, a list of the first few hit messages of its history in depth-first order, each with the steps that lead to it.

Suppose for now that a good output has only good inputs. Start from the *top*, the adversary's bad message, and keep taking the first bad input. This path ends in a fault. Before the fault in depth-first order come only its ancestors, at most $D$, and good messages, of which about $\lambda$ are hit if there are $N$. So a list of $D+8\lambda$ entries almost always has room for the fault, and shows it when its output is hit.

A cheater, however, need not have any history behind its list. So we keep two lists, under independent keys and aims, and prove that they are consistent. Since the aims are hidden, each list forces the other, on average, one step further down the path.

### The system

Letters are again local, and messages are the pairs $x=(h,z)$ of $\mathsf{C}^{\le D}$. The algorithms $\mathsf{Gen}$, $\mathsf{P}$ and $\mathsf{V}$ and the proofs will cost $\operatorname{poly}(\lambda,D,|\mathsf{C}|)$, independently of $G$ and of $N$, where $\lambda\le N\le 2^{\lambda}$.

An aim $k$ names a power of 2, called $\alpha$, and a $2\lambda$-wise independent map from messages to bits, each of which is 1 with probability exactly $\alpha$. It hits $x$ if $k(x)=1$. The *null* aim hits nothing. A circuit $\mathsf{Up}$, defined on all strings, maps $k$, a tuple $\nu$ and the inputs' lists to the output's list.

A trusted $\mathsf{Gen}$ outputs two independent chains of keys, each cut into blocks $l\le D$ as deep as $\mathsf{Up}$, with the null aim encrypted at every block. It also sets up an inner system $`\mathsf{PCD}_0`$ with fault extraction, whose index and decider hold tables of keys by block. Theorem A1 will do, or Theorem 34 of [the companion page](fault-extracting-pcd.md). So will Corollary A5, which needs neither the clock nor (G): its height is a second copy of the block, which the decider ignores. A proof contains a proof of the inner system. So with Part A inside, the prices of Section 8 apply, with half the length for Corollary A5, and $\varepsilon_0$ below includes the loss.

$\mathsf{Gen}$ may also output uniform strings in place of the chains and the encrypted aims. Evaluation is defined for any keys, so completeness stays, and the probability $p$ of Theorem C2 moves by at most $\varepsilon_1$. With Part A inside, the parameters are then uniform if $\mathsf{crs}$ is.

The messages of $`\mathsf{PCD}_0`$ are $`(l,x,\hat{s}_1,\hat{s}_2)`$ with $h\le l$. A step to block $l$ either evaluates $\mathsf{Up}$ under each chain, on a compliant $\nu$ with $h=l$ and inputs of block $l-1$, or refreshes one input. A proof for $x$ is $`\hat{s}_1`$, $`\hat{s}_2`$ and a proof of $`\mathsf{PCD}_0`$ at $l=h$. The prover refreshes its inputs to block $h-1$, and inherits completeness.

Let chain $i$ encrypt the aim $k_i$, and let $`\hat{s}_i`$ decrypt to the list $s_i$. We use two properties.

- **(Inv)** Let a test $I(x,s_1,s_2)$ of fixed size, which may read $\beta$, $k_1$ and $k_2$, be preserved by $\mathsf{Up}$ on compliant tuples. Then an accepted output fails it with negligible probability $\varepsilon_0$. Indeed, evaluation is right on all strings, so as a decider for $`\mathsf{PCD}_0`$ the test has no fault (Lemma 6 of the companion page).
- **(NS)** Let a test read the output, one chain's secrets, $k_1$ and $k_2$. Its probability moves by at most $\varepsilon_1$, the cost of $(D+1)|k|$ IND-CPA steps, if the other chain encrypts the null aim.

Put $\varepsilon=\varepsilon_0+2\varepsilon_1$.

### The lists

Here a *record* below $x$ is a path $\pi\in[r]^{\le h}$ with tuples $`\nu_0,\ldots,\nu_{|\pi|}`$, and its *end* is the output of the last tuple. Paths are in dictionary order, prefixes first. $\mathsf{Up}$ lists $(\emptyset;\nu)$ if the output is hit, and then the inputs' records in order, extended by $\nu$. It drops repeated ends and keeps the first $c$ records, for a fixed $c$. The test $I$ has three items.

1. *Each list is well formed.* List $i$ has at most $c$ records, with increasing paths that stay within the arities, and distinct ends hit by $k_i$. The tuples are compliant, $\nu_0$ outputs $x$, and $`\nu_{j+1}`$ outputs input $`\pi_{j+1}`$ of $\nu_j$.
2. *The lists agree.* Two records, from either list, have the same $\nu_j$ if their paths agree for $j$ steps.
3. *No visible hit is skipped.* The *known* paths are the empty path, and the prefixes of either list's paths extended by one input. If a known $\pi$ leads to a message $y$ hit by $k_i$, then list $i$ has the end $y$ at a path $\le\pi$, or is *full below* $\pi$: it has $c$ records, all with paths $`<\pi`$.

**Lemma C1 (the test is invariant).** $\mathsf{Up}$ preserves $I$, also if hits and ends read a fixed function of the message.

*Proof.* Items 1 and 2 hold because all records gain the same $\nu_0$. For item 3, a hit output is listed first. If $j\pi$ is known, then so is $\pi$ below input $j$. If that input's list has $y$ at a path $\le\pi$, then $\mathsf{Up}$ first meets $y$ at a path $\le j\pi$, and keeps it unless $c$ records precede it. If that list is full below $\pi$, then $c$ distinct ends lie before $j\pi$, so the first $c$ do. ∎

### Extracting a fault

A record is *canonical* if its tuples' outputs are bad and each step takes the first bad input. It is *left* if it makes canonical steps from a bad top, takes an input before the first bad one, and then goes on in any way. Left records are the ones that can crowd a list, so we need their ends to be few.

**Hypothesis (on a set $X$ of tops).** One polynomial-size circuit, fixed before $\mathsf{pp}$ and run only by $\mathsf{E}$ and the reduction, maps the adversary's output (and the hash key of the next subsection) to three things:

- the decider $G$;
- a set of *stray* tuples, which contains all those with a bad input and a good output;
- a set $\Gamma$ of at most $N$ messages $(h,z)$, which contains the end of every compliant left record without strays below the top.

Let $Q$ be the event that a bad top in $X$ is accepted, and $p$ its probability under $\mathsf{Gen}$.

**Theorem C2 (a loss linear in $N$).** Assume LWE and the Hypothesis. Let $c=D+8\lambda$, and let $\alpha$ be the largest power of 2 below $\lambda/N$. Let $`\mathsf{Gen}^{*}`$ encrypt independent aims $k_1$ and $k_2$, for which it needs only $N$, and put the Hypothesis's circuit in $\mathsf{td}$. Let $\mathsf{E}$ decrypt the lists and test all their tuples. Then

```math
\Pr[Q\text{ and }\mathsf{E}\text{ finds a fault}]\ge\alpha p-e,\qquad e=\frac{c}{\alpha}\big(\mathsf{st}+2^{-\lambda}+O(\varepsilon)\big),
```

where $\mathsf{st}$ is the probability that $Q$ and $I$ hold and a stray is listed.

Suppose that $G$ and $X$ are fixed, and that no compliant record below a bad top in $X$ holds a stray. Then $\mathsf{E}$ needs only $\beta$, $G$ and the chains' secrets, and only the reductions run the Hypothesis's circuit. So this is loss $2N/\lambda$ in the sense of Section 2, for polynomial $N$ and the $(\beta,G)$ that meet the Hypothesis. If strays are only hard to find, we draw $(\beta,G)$ as in Lemma 6 of the companion page.

*Proof.* We count canonical records, on the event $Q$. Each count reads one list, is 0 if that list fails item 1, and is at most $c$. Bars denote means. The test $I$ holds except with probability $\varepsilon_0$, and then by item 2 the canonical records lie on one path.

In list $i$, let $A_i$ count those whose last tuple has a bad input, and $F_i$ the others, which end in a fault. Let $B_i$ count those with a nonempty path, and $S_i$ the one with the empty path. Then $A_i+F_i=B_i+S_i$. Let $A'$ count the records of $A_1$ whose first bad input $y$ is hit by $k_2$, and $B'$ the records of $B_2$ whose end's parent is hit by $k_1$.

We claim that $A'\le B'$, unless list 2 has a stray or $k_2$ hits $8\lambda$ members of $\Gamma$. Extend a path counted in $A'$ to the path $\pi$ of $y$. By item 2, a record of list 2 before $\pi$ is a proper prefix or is left. There are at most $D$ prefixes, and their ends are higher than $y$. A left record has a good end, in $\Gamma$. So list 2 is not full below $\pi$ and has no earlier $y$. By item 3 it has the record at $\pi$, which $B'$ counts.

Now apply (NS). When a chain encrypts the null aim, its $k_i$ is independent of the output. This gives

```math
\bar{A}'\ge\alpha\bar{A}_1-O(c\varepsilon),\qquad\bar{B}'\le\alpha\bar{B}_2+O(c\varepsilon),\qquad\bar{S}_i\ge\alpha p-O(\varepsilon),
```

the last by item 3 at the empty path. Likewise $8\lambda$ hits in $\Gamma$ have probability at most $\binom{N}{2\lambda}\alpha^{2\lambda}/\binom{8\lambda}{2\lambda}+\varepsilon_1\le 2^{-\lambda}+\varepsilon_1$. So $`\bar{A}_1\le\bar{B}_2+e`$, and by symmetry $`\bar{A}_2\le\bar{B}_1+e`$. Adding the two identities gives $`\bar{F}_1+\bar{F}_2\ge 2\alpha p-2e`$. When $I$ holds, the canonical records lie on one path and only the last can end in a fault, so $F_i\le 1$. Hence $\mathsf{E}$ finds a fault with probability at least $`(\bar{F}_1+\bar{F}_2)/2-c\varepsilon_0`$, and $e$ absorbs the last term. ∎

Part B's predicate, at tops of height $h=O(\log\lambda)$, has $`N<2^{h+2}`$. So by Theorem B2 this loss is tight, up to a factor $\operatorname{poly}(\lambda,D)$ independent of $N$.

### When a false input gives a true output

An OR gate can have the right value although one input is wrong, and such a step is a stray in Theorem C2. To tell it from the honest step, we let each proof carry a digest of its derivation.

Now the strays may be any decidable set, and both they and $G$ ignore heights. A proof adds a depth $d=1+\max d_j$, which is 0 at sources, and $\mathsf{V}$ tests $d\le h$. It also adds $`g=H(m,(z_j,d_j,g_j)_j)`$, with the key of (H) in $\mathsf{pp}$. The fields have fixed lengths, missing inputs are zero, and $n_H$ is above the total, so distinct lists are distinct inputs of $H$. Tuples carry their inputs' $(d_j,g_j)$, and both rules are tested by the steps of $`\mathsf{PCD}_0`$ and by item 1. Hits and ends read the triple $(z,d,g)$.

A triple is *derived* if it lies on a transcript of good messages without strays. A *trail* is a compliant record without strays that starts from the adversary's bad top and always takes the first underived input.

**Hypothesis (with digests).** The circuit lists a set $\Gamma$ of at most $N$ derived triples, each with its inputs in one such transcript, and these inputs are in $\Gamma$ too. In each tuple of a trail, $\Gamma$ contains every input before the first underived one, or all inputs if there is none.

**Theorem C3 (extraction with digests).** Under LWE and this Hypothesis, the bound of Theorem C2 holds with $`2\,\mathsf{st}+\varepsilon_H`$ in place of $\mathsf{st}$.

*Proof.* Repeat the proof with "in $\Gamma$" for good, and $d$ for the height. A bad top is underived, so it is outside $\Gamma$. A tuple with its output in $\Gamma$ and an input outside collides with the listed inputs, so left records end in $\Gamma$. By induction, a canonical record without strays is a trail of underived triples. If its last tuple has all inputs in $\Gamma$, a good output would be derived, so that tuple is a fault. ∎

**Corollary C4 (memoized recursion).** Let fixed small circuits compute the arity of a call $a$, its subcall $j$ from $a$ and the earlier subcalls' values $`b_1,\ldots,b_{j-1}`$, and its value from $a$ and all the $b_j$. The tuples that follow these rules are compliant, and none is a stray. Call $(a,b)$ bad if the memoized run of $a$ ends within $N$ distinct calls with a value other than $b$. Under LWE, for any polynomial $N\ge\lambda$, a bad $(h,a,b)$ is accepted with probability at most

```math
\frac{4cN^2}{\lambda^2}\big(\varepsilon_H+2^{-\lambda}+O(\varepsilon)\big).
```

The reductions add time $N$ times a polynomial, and the bound is vacuous unless $`\varepsilon<\lambda^2/(4cN^2)`$.

*Proof.* Each call of the run has at most one derived triple, and none if it is deeper than $D$. Let $\Gamma$ be these triples. On a trail the earlier inputs are true, so the input taken is again a call of the run, and the Hypothesis holds. There is no fault, so $p\le e/\alpha$. ∎

For its class of computations, which includes this section's opening example, Corollary C4 passes the maximal tree barrier at polynomial hardness, with a prover that does not pay for deciding. Its $N^2$ is the reduction's factor and not the $\rho$ of Section 2, which is 1 for these deciders.

It is of use only when $r^D$ is superpolynomial and $N$ exceeds the verifier's own time. The companion page gives more if we allow $2^D$-hardness, at arity 2 and given its Definition 36 (Corollary 39 and the remarks after it), or parameters and proofs that grow with $N$ (Corollary 35). A proof of height $D$ cannot be merged, and we do not cover dropped or unlisted inputs, monotone policies or hiding.

A small case shows what lies between Parts B and C. The sequence $`x_{i+1}=x_ix_{i-1}`$ has exponential tree size. If messages name their calls, then $N\le D+2$ and Corollary C4 is trivial. If they are bare products, an output does not determine its inputs, and neither part settles the case.

## 11. Quantum adversaries, related work and toy models

As in Section 9 of [the companion page](fault-extracting-pcd.md), a quantum adversary is a polynomial-size quantum circuit with classical input and output, and with an advice state that depends only on $\lambda$. The systems' algorithms, the extractors and the deciders stay classical.

**Proposition (quantum adversaries).** Take $\varepsilon_A$ (over all instances of base LWE used), $\varepsilon_I$, $`\varepsilon_{ss}`$, $\varepsilon_f$, $\varepsilon_Z$, and the hardness of faults or strays where it is used, against quantum adversaries. Then (K), (E), (X), (H), (P), (Z), Theorems A1 to A3, C2 and C3, and Corollaries A5, A7 and C4 hold against them with the same bounds. Theorem B2 and the lower bounds of Corollary B3 apply to systems that are secure against them.

The batch argument and the correlation-intractable hash are cited for classical adversaries, so here it is a hypothesis that $\varepsilon_I$, $`\varepsilon_{ss}`$ and $\varepsilon_Z$ are negligible. The same goes for $\varepsilon_f$, except in the alternative form of (G), where it equals $\varepsilon_A$.

*Proof.* Completeness, E1, Theorem A3(a) and Lemmas A4, A6 and C1 are statements about all strings. E2, Z1, the output's distribution in Section 7 and Part A's terms $2^{-\kappa}$ and $2^{-\lambda}$ concern classical strings drawn without the adversary.

Every other step either swaps one string of $\mathsf{pp}$, such as a key, $\mathsf{crs}$, $\eta$ or $`c^{*}`$, or hands one string to a game, such as a false batch statement, a collision or a stray. In each, the reduction draws the other keys and secrets itself, runs the adversary once, and applies a classical circuit to its output. So it is itself a quantum adversary, with one copy of the advice. The sums over $g$ and $j$ fix the position as classical advice.

In Theorem C2, a mean count is the sum of the probabilities that the count is at least $1,\ldots,c$. An aim that has been replaced by the null aim enters neither the input nor the advice, so it is independent of the output. The facts taken from the companion page carry over by its Proposition 51. In Part B, $A_N$ is a classical circuit and so also a quantum adversary, and the forger built from $`\mathsf{Gen}^{*}`$ and $\mathsf{E}$ is classical. ∎

### Related work

The closest work is that of [Brakerski, Farber Brodsky, Paneth and Solomon](https://eprint.iacr.org/2026/678). They merge proofs along any graph for languages that a trapdoor decides, with proofs that grow with the depth under LWE (Theorem 1.1) and have fixed length under obfuscation (Theorem 3.5). Several ingredients of Part C have counterparts there: two ciphertexts under a merged proof whose decider holds both secrets (Section 1.2.3), a hidden sparse predicate like our aim (Sections 1.2.4 and 7.2), and the extraction of a first hit (Definition A.1). Their aggregate signatures (Theorem 7.2) are related to the sketch in Section 9.

[Paneth and Pass](https://eprint.iacr.org/2026/662) merge proofs for deterministic languages along trees of polynomial size. That work, [their earlier one](https://eprint.iacr.org/2023/1394) and that of [Devadas, Goyal, Kalai and Vaikuntanathan](https://eprint.iacr.org/2022/1236) build on rate-1 batch arguments, with a length or a loss that grows with the computation. Our two lists are related to the alternating keys and agreeing paths in Section 1.2 of the first, and to the two keys of [Nassar, Waters and Wu](https://eprint.iacr.org/2023/1967). [Naor, Paneth and Rothblum](https://eprint.iacr.org/2019/1407) update an encrypted state at each step, and [Chakraborty et al.](https://eprint.iacr.org/2025/311) put a hash in the merge of SNARKs.

A binary schedule already serves [Valiant](https://doi.org/10.1007/978-3-540-78524-8_1)'s incremental proofs, as [Paneth and Pass](https://eprint.iacr.org/2023/1394) recount them (Section 1): proofs are merged along a binary tree, and about $\log t$ are kept at time $t$. There it bounds the depth of merging, and here it orders the keys. The clock's planted $f(u)$ is familiar from the hardness proofs for Nash equilibria of [Bitansky, Paneth and Rosen](https://eprint.iacr.org/2014/1029) and [Garg, Pandey and Srinivasan](https://eprint.iacr.org/2015/1078). Part A's records and search tree are related to Sections 4 and 5 of the companion page. [The page on ranked records](../systems/ranked-records-ledger.md) also has a ranked compiler and a hidden counter, and its Theorem 4 gives a mergeable argument, at bounded arity and lengths, against adversaries that do not hold the extraction trapdoor. Its proofs grow with the decider, whereas here the arrays, $\gamma$ and (P) make the length linear in a step, at fixed arity.

Part B combines a compression count, as in Theorems 2 and 8 of [Campanelli, Ganesh, Khoshakhlagh and Siim](https://eprint.iacr.org/2022/638), with a hidden position ([Hubáček and Wichs](https://eprint.iacr.org/2014/669)) and a key too big to leak ([Bellare, Kane and Rogaway](https://eprint.iacr.org/2016/541)). Barriers to black-box proofs of soundness are given by [Gentry and Wichs](https://eprint.iacr.org/2010/610) for succinct arguments, and by [Chen and Jin](https://eprint.iacr.org/2026/1144) for incremental ones with a short reference string.

### Toy models

[The scripts](../../code/recursion/lwe-proof-carrying-data/) run $\mathsf{Pack}$ and $\mathsf{Copy}$ at toy sizes, the compiler and the hidden counter with ideal cells, and the potential of Section 9 and the lists of Section 10 in plaintext. A lookup table plays the batch argument, so the runs test the constructions' logic and not their security. They find no counterexample to the rules as stated here, while the controls, which drop or alter one rule, do fail.
