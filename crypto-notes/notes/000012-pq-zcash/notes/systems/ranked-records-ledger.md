# Unlinkable merges at any depth from LWE, and a polylogarithmic ledger

A proof in [Tachyon](../../01-tachyon.md), the next protocol proposed for Zcash, goes on changing once it has been made. Strangers holding no secret in common with its author merge it with other proofs, cut parts out of a merge, lift it to a more recent state of the chain, and rerandomize it, so that [it cannot be linked to its sources](../../goals.md#r18). Tachyon gets this from recursion over curves. Is all of it possible from LWE?

In theory, it can. We build proofs of one fixed size that survive any polynomial number of such steps, with no bound set in advance, and on them we build a private ledger. We need a common random string and LWE with a polynomial modulus. We need no random oracle, no [assumption of extraction](../../07-recursion.md), and no circular security, the assumption that a key can safely encrypt its own secret. This is a feasibility result: at security parameter 128, [we estimate](#l-comparison-sizes-and-limits) that one proof would have over $2^{272}$ bits.

## Evidence that travels with the proof

An *object* is a statement with its proof. A *base* object is proved from a witness, and a *hop* makes a new object from older ones. The usual security argument unwinds the hops, extracting each proof from the next, and its cost compounds with every hop. We make the last object say what went wrong instead.

Suppose that a secret trapdoor recognizes *bad* statements, such as a ciphertext that should hold a witness and does not, and that a bad result always has a bad input. Then following the first bad input at each hop leads back to the source of the trouble. [Brakerski, Farber Brodsky, Paneth and Solomon](https://eprint.iacr.org/2026/678) use this to merge proofs from LWE, at a size that grows with the length of the longest path.

We walk that path forward, under homomorphic encryption. The public key carries an encryption of the trapdoor, so anyone can pick out the bad input without learning which it is. Each object has a short proof and a long encrypted array. If the statement is bad, the array should hold *evidence*, of one of two kinds:

- a bad base statement with its witness, which in most of our uses cannot exist;
- a *record* of a *break*. A break is an accepted short proof of a bad statement, with a *complaint* that points to a few places where that proof's own array fails to be evidence.

A hop verifies its inputs, and inspects the bad one's array under encryption. If the array holds evidence, the hop copies it. If not, that input is itself a break, and the hop records it. Either way the new array holds evidence, however the input was made. The new short proof says that all this was done. A record is only a short proof and a complaint, so nothing grows.

The security proof now decrypts the last object alone. If that object is accepted and bad, then it holds a bad base with its witness, or it holds a break, or it is a break itself. And the only way to produce a break is to cheat in the proof of one hop, so soundness for a single hop is all that we need.

This is the idea of [self-incriminating recursion](../recursion/self-incriminating-recursion.md), and it has a catch. To inspect an array, the hop must decrypt it under encryption, so the key has to encrypt its own secret.

## Ranks remove the cycle

Take $L$ keys in place of one. Key $i$ encrypts the trapdoor and the secrets of keys $1$ to $i-1$, so it can read their ciphertexts, and there is no cycle. An object has an array under each key. Only one array counts, the one named by the object's *rank*.

If ranks could only rise, we would be stuck after $L$ hops. So we allow a third kind of evidence. When a hop meets an object of higher rank, it *nests* it: it encrypts that object's short proof and array as they stand, unread. Whoever holds all the secrets can look inside later.

Now count an object's *depth* along its path of bad inputs, starting from 1 at the base. Write the depth in binary, and let the rank be the position of its lowest 1. Here is a stretch of a chain of bad statements, with each object named by its depth.

| Depth | In binary | Rank | What the array holds |
|-|-|-|-|
| 4 | 0100 | 3 | A base witness |
| 5 | 0101 | 1 | Object 4, unread |
| 6 | 0110 | 2 | Object 4, unread. Key 2 has taken it out of object 5 |
| 7 | 0111 | 1 | Object 6, unread, with object 4 inside it |
| 8 | 1000 | 4 | The base witness. Key 4 has opened objects 7, 6 and 4 |

The layers of encryption follow the 1s of the depth. A hop opens the layers below its rank and wraps those above. It never meets a layer of its own rank, because that bit was 0 a moment ago. So $L$ keys serve for about $2^L$ hops, with never more than $L$ layers. We use an encryption scheme in which a layer adds to the length instead of multiplying it. Such binary counters are familiar from incrementally verifiable computation, where Brakerski, Farber Brodsky, Paneth and Solomon, following [Valiant](https://doi.org/10.1007/978-3-540-78524-8_1) and others, keep one proof for each 1 in the step count.

A public depth would show how often a proof has been handled, and at a merge only the trapdoor knows whose count to continue. So we encrypt the counter too (Section G). But then any string passes for a counter, and it may start anywhere, even one step from full. Our increment therefore works on any string. Each of the counter's $L_0$ bits takes four ranks, and one spare rank lets it wrap around once. To wrap again it would have to pass a *secret point* $`u^{*}`$. The counter is given $`f(u^{*})`$, for a one-way function $f$, and if it ever reaches a preimage it writes that down and keeps it. An attacker who gets so far has inverted $f$.

In real use, none of these keys works. They are part of the common random string, or *the string* for short, and while they are uniform they encrypt nothing. The arrays are then statistically close to noise, which is the source of unlinkability. Only the security proof swaps in working keys, and by LWE nobody can tell.

## The result

We call the construction *ranked records*. It is a compiler (Theorems 1 and 2), which we apply to lists of NP statements, to trapdoor languages and to a ledger. Let $\lambda$ be the security parameter and $\eta=2^{-2\lambda}$. Let $f$ have $L_0$ input bits, put $L=4L_0+1$, and let $T$ be the number of entries in the longest array, a polynomial fixed by the construction. Put

```math
\varepsilon=\varepsilon_{ci}+2\varepsilon_f+2T(\varepsilon_F+\varepsilon_i+\varepsilon_{ss}+\varepsilon_{cr}).
```

The terms are the errors of tools built from LWE: a correlation-intractable hash ($`\varepsilon_{ci}`$), the one-way function ($\varepsilon_f$), the swap to a working key ($\varepsilon_F$), a batch argument ($`\varepsilon_i,\varepsilon_{ss}`$) and a collision-resistant hash ($`\varepsilon_{cr}`$). We also use signatures ($`\varepsilon_{euf}`$) and a PRF ($`\varepsilon_{prf}`$).

**Main theorem.** Take the tools of Section B and a uniform string.

1. *Lists (Theorem 3).* Lists of up to $`k_{\mathrm{max}}`$ NP statements, or *items*, have objects of one size that show no depth. Anyone can rerandomize an object, hide parts of an item, drop items or join lists. For all but a fraction $(L+9)\eta$ of strings, the output from any valid inputs is within statistical distance $`(LT+(k_{\mathrm{max}}+1)(L_0+2)+2L_ZN_Z^2)\eta`$ of a distribution fixed by its statement. Here $L_Z$ and $N_Z$ are polynomial sizes from Section D.
2. *Extraction (Theorem 3).* These objects are simulation extractable with error at most $`\varepsilon+\varepsilon_{euf}`$, even if the adversary holds the extraction key.
3. *Trapdoor languages (Theorem 4).* For a language that a trapdoor decides, with bounded arity and lengths, proofs can be merged without growing, as in Definitions 3.3 and 3.6 of Brakerski, Farber Brodsky, Paneth and Solomon. One extraction, with the extraction key hidden, has error at most $\varepsilon$. Here and in part 2, switching to the extraction setup costs at most $(7L_0+4)\varepsilon_F$.
4. *A ledger (Theorems 5 to 8).* Divide a chain into epochs $0,\ldots,E$ of at most $H$ blocks, and let one object cover $R$ buckets of $c_b$ transactions. Let $E$, $H$ and $R$ be powers of two, with $E$ polynomial. Let a transaction have at most $n_a$ inputs and $n_a$ outputs, with values up to $`v_{\mathrm{max}}`$, and let memo lengths and the depth of the note tree be $\mathrm{poly}(\lambda)$. An object then has $`\mathrm{poly}(\lambda,c_b,n_a,\log(RHEv_{\mathrm{max}}))`$ bits beside the transactions themselves. An adversary creates value with probability at most $R(H+2E+3)\varepsilon$, and makes an unapproved spend under one of $n_u$ honest keys with probability at most $`R(\varepsilon+n_u\varepsilon_{euf})`$. Privacy holds up to the leak stated in Section K, at a cost of $`\varepsilon_{prf}`$ per key plus statistical terms.

The depth enters these errors only through the adversary's size, which includes the whole history of hops.

The theorem is asymptotic. At $\lambda=128$ or $256$ its computational bounds and the ledger's statistical one are vacuous, and at $\lambda=128$ so is the statistical bound for lists (Section L). The ledger's object is far larger even than a list's, and one ordinary proof per transaction is smaller at every real ledger size.

Its scope has limits too. Parts 1 and 2 cover operations that copy witnesses, and not those that compute on them. [Afshar et al.](https://eprint.iacr.org/2024/1806) cover those from LWE without a key cycle, with computational unlinkability and with statements and proofs that grow. Our extraction follows one path through the merges and does not recover the whole tree. Whoever can choose the string can forge or decrypt without being noticed. And the ledger's model leaves out the delivery of notes, reorganizations of the chain, and wallets that are restored or cloned.

## Definitions and proofs

### A. Definitions and games

Circuits use NAND gates of fan-in two, and adversaries are non-uniform circuits. We write $`[T]=\{0,\ldots,T-1\}`$, and $[\mathcal{E}]$ for the bit that is 1 when a condition $\mathcal{E}$ holds. Two distributions are *within* $\epsilon$ if their statistical distance is at most $\epsilon$. For $`\xi\in\mathbb{Z}_q`$, $|\xi|$ is the absolute value of its representative in $(-q/2,q/2]$, and two vectors are *within* $\beta$ if every coordinate of their difference has $|\cdot|\le\beta$.

All lengths are fixed in advance, and every string of the right length parses. Every error term is a maximum over the instances used, and over adversaries whose size is that of the whole experiment, all hops included, plus a polynomial.

**Items and maps.** Fix a circuit $\mathcal{R}(id,z)$ of size $t$ with $`z\in\{0,1\}^{n_z}`$, a capacity $`k_{\mathrm{max}}`$ and an arity $K$. An *item* $(id,\mathcal{M},\bar{z})$ shows some bits of a $z$ and claims that the rest can be filled in. Its *mask* $\mathcal{M}$ is the set of hidden positions, and $\bar{z}$ holds the other bits. A *witness* of the item is a $z$ that agrees with $\bar{z}$ outside $\mathcal{M}$ and has $\mathcal{R}(id,z)=1$.

An item $(id,\mathcal{M},\bar{z})$ is a *hiding* of $`(id,\mathcal{M}_0,\bar{z}_0)`$ if $`\mathcal{M}_0\subseteq\mathcal{M}`$ and $`\bar{z},\bar{z}_0`$ agree outside $\mathcal{M}$. This relation is reflexive and transitive, and a witness of an item is a witness of its hidings.

A statement $x$ is a sorted list of $`k\le k_{\mathrm{max}}`$ items. A *map* from $x_1,\ldots,x_K$ to $x$ is a table $\alpha$ that names, for each item of $x$, an item of some $x_j$ of which it is a hiding. This one notion covers rerandomizing, hiding, projecting (dropping items) and AND (joining lists, up to the capacity). A caller with fewer than $K$ inputs repeats the first.

**Syntax.** Given the string $\mathsf{urs}$, the algorithm $`\mathsf{Prove}(x,(z_i)_i)`$ makes an object from witnesses, and $\mathsf{Maul}(o_1,\ldots,o_K,x,\alpha)$ makes one from other objects. An object contains its statement, and is *valid* if the deterministic $\mathsf{Check}$ accepts it. A *valid call for $x$* is $\mathsf{Prove}$ with witnesses of all items, or $\mathsf{Maul}$ on valid objects with a map to $x$. Those objects may come from strangers, so we assume nothing about how they were made. We ask for four properties.

- *Level-free completeness.* For every $\mathsf{urs}$ and all randomness, a valid call for $x$ returns a valid object for $x$. Objects are *level-free*: they all have one length, and show no depth.
- *Unlinkability.* An unbounded adversary sees a uniform $\mathsf{urs}$ and makes $Q_0$ adaptive queries. Each is a pair of valid calls for one statement, and the answer is always the output of call $\mathsf{b}$. The advantage is the distance between the views for $\mathsf{b}=0$ and $\mathsf{b}=1$.
- *Zero knowledge.* A simulator outputs $(\mathsf{urs},\mathsf{sk})$, and answers each of $Q_0$ valid calls for $x$ by $\mathsf{Sim}(\mathsf{sk},x)$. The advantage is the distance from the real view.
- *Simulation extraction.* $\mathsf{XSetup}$ outputs $(\mathsf{urs},\mathsf{sk})$ and an extraction key $\mathsf{xk}$. The *switch error* is the advantage in telling $(\mathsf{urs},\mathsf{sk})$ from the simulator's pair. The adversary gets $(\mathsf{urs},\mathsf{xk})$ and may query $\mathsf{Sim}(\mathsf{sk},\cdot)$ on any statements. It wins with a valid object $o$ if some item of $o$ is not a hiding of an item of a queried statement, and the deterministic $\mathsf{Ext}(\mathsf{xk},o)$ gives no witness for that item.

The games follow the malleable proofs of [Chase, Kohlweiss, Lysyanskaya and Meiklejohn](https://eprint.iacr.org/2012/012). Unlinkability and zero knowledge are statistical forms of their Definitions 2.4 and 2.5. Simulation extraction is their Definition 3.1, taken item by item, with an indistinguishable setup in place of an identical one.

### B. Assumptions and cited tools

**LWE.** Let $q=2^Q$ and $\sigma=2\sqrt{n}$. We write $`\varepsilon_{lwe}`$ for the advantage in telling polynomially many samples $(\mathbf{a},\langle\mathbf{a},\mathbf{s}\rangle+\mathsf{e})$ from uniform. Here $`\mathbf{s},\mathbf{a}\in\mathbb{Z}_q^n`$ are uniform, and $\mathsf{e}$ comes from the discrete Gaussian $`D_{\mathbb{Z},\sigma}`$, of weight $\exp(-\pi\mathsf{e}^2/\sigma^2)$. This is Definition 1 of [Choudhuri, Jain and Jin](https://eprint.iacr.org/2021/808), with its standard instantiation. We assume it for $n=\mathrm{poly}(\lambda)$, $n\ge 2\lambda$, and for the moduli fixed below, each polynomial in $\lambda$ and the stated sizes.

Put $B=\lceil\sigma\sqrt{2\lambda}\rceil$. Then $\Pr[|\mathsf{e}|>B]\le 2\exp(-6\lambda)\le\eta$, by Lemma 2.8 of [Micciancio and Peikert](https://eprint.iacr.org/2011/501) and the tail bound before it. Our hash, commitments and one-way function are all the usual SIS function.

**Lemma 1 (hash, commitment, one-way function).** Let $`A_0\in\mathbb{Z}_q^{n\times w}`$ be uniform, $`Bw<q/4`$ and $\kappa=nQ$. The map $\xi\mapsto A_0\xi$ on binary $\xi$ has collision error $`\varepsilon'\le 2\varepsilon_{lwe}+2w\eta`$. For $w=2\kappa$, its inversion error on a uniform input is at most $2\varepsilon'+2^{-\kappa}$.

*Proof.* A collision gives a nonzero $`\xi\in\{-1,0,1\}^w`$ with $A_0\xi=0$. On an LWE challenge $(A_0,\mathbf{b})$, output 1 if a collision is found and $`|\langle\mathbf{b},\xi\rangle|<q/4`$. For LWE samples this test passes unless an error exceeds $B$. For uniform $\mathbf{b}$ the product is uniform, so it passes with probability below $1/2$. Hence $`\varepsilon'/2-w\eta\le\varepsilon_{lwe}`$. For inversion, at most $2^{\kappa}$ of the $2^{2\kappa}$ inputs are alone in their fiber. For any other input, a found preimage differs from it with probability at least $1/2$. ∎

**Plain trees.** These are ordinary Merkle trees over the function $`\mathsf{Hs}:\{0,1\}^{2\kappa}\to\{0,1\}^{\kappa}`$ of Lemma 1, with a uniform key. For a string of preset length, $\mathsf{Hash}$ is the root of the tree over its $\kappa$-bit words, padded with zeros to a power of two. For an array of $2^{\delta}$ strings of one length, $\mathsf{HT}$ is the root of the depth-$`\delta`$ tree over their hashes. A root *opens at $p$ to a string* by a path of $\delta$ siblings, and true paths pass under every key. Depths are fixed, so two openings of one root at one position to different strings give a collision. We write $`\varepsilon_{cr}`$ for a bound on finding a collision in $\mathsf{Hs}$ or, in the ledger, in any of its four commitment maps.

**One-way function.** The function $f$ maps $[2^{L_0}]$ to strings and has a uniform key. Let $\varepsilon_f$ be the probability of finding a preimage of $`f(u^{*})`$ for uniform $`u^{*}\ne 0`$, which is at most the usual error plus $2^{-L_0}$. Lemma 1 gives such a function, with $L_0=2\kappa$.

**(BA) Batch argument.** An index batch argument, as built by Choudhuri, Jain and Jin, proves that $C(g;\cdot)$ is satisfiable for every $g\in[T]$, with a proof that hardly grows with $T$. We take it in the form of Definition 11 of [proof-carrying data with fault extraction](../recursion/fault-extracting-pcd.md). Its string, its proof and its verifier $`V_B(\mathsf{crs}_B,C,\pi_B)`$ have size $\mathrm{poly}(\lambda,|C|,\log T)$, and proving takes time $\mathrm{poly}(\lambda,|C|,T)$.

It is sound one index at a time: a string from $\mathsf{TGen}(g)$ secretly guards instance $g$. We write $\varepsilon_i$ for the advantage in telling such a string from a uniform $`\mathsf{crs}_B`$, with $g$ chosen first. We write $`\varepsilon_{ss}`$ for the probability that, under $\mathsf{TGen}(g)$, $V_B$ accepts a circuit chosen afterward for which $C(g;\cdot)$ is unsatisfiable.

We need the string to be uniform, and completeness to hold for every string. The lemma on the uniform batch argument in Section B.2 of [self-incriminating recursion](../recursion/self-incriminating-recursion.md) gives an instance with both. It rests on LWE at polynomial moduli with rounded Gaussian noise, as in Section A of [our batch argument from LWE](../short-proofs/coinless-lwe-batching.md).

**(CI) Correlation-intractable hash.** This lets us apply Fiat–Shamir without a random oracle. For a circuit $f_Z$ of preset size, let $`\varepsilon_{ci}`$ be the probability that an adversary who knows $f_Z$, and is then given a uniform hash key $k_H$, finds $\Gamma$ with $H_Z(\Gamma)=f_Z(\Gamma)$. [Peikert and Shiehian](https://eprint.iacr.org/2019/158) build such an $H_Z$ from LWE with polynomial factors. Its keys are pseudorandom, so $`\varepsilon_{ci}`$ is at most the pseudorandomness error plus the error that they state. We take $L_Z=\mathrm{poly}(\lambda)$ output bits, at least $\lambda$, one for each repetition of the proof in Section D.

The batch strings ($`\mathsf{crs}_B`$ and that of Section J) and $k_H$ may also be drawn from the generators of the published schemes. Our proofs are then unchanged. For those parts of the string, "uniform" and "every string" refer to the generators' outputs, and the LWE parameters are those of the published schemes.

**(Sig) Signatures and PRF.** Signatures have adaptive forgery error $`\varepsilon_{euf}`$. Section H needs a scheme whose public key is within $\eta_s$ of uniform, and whose signatures verify except with probability $\eta_s$. The intended instance is Theorem 6.1 of Micciancio and Peikert, with the chameleon-hash step that they describe. The ledger uses any perfectly correct signature scheme, and any PRF, with error $`\varepsilon_{prf}`$.

**Attackers.** The cited theorems are stated for classical adversaries. Our reductions run the adversary once and handle only classical queries and output. So our bounds also hold against quantum adversaries with classical queries, whenever the errors of the tools do.

### C. Keys without cycles

We need homomorphic encryption with three features. A uniform string must pass for a key, and under a uniform key outputs must reveal nothing. Under a working key, evaluation must be correct on every input string, since inputs come from strangers. And ciphertexts must be barely longer than their plaintexts, so that they can be nested. We assemble this from the scheme of [Gentry, Sahai and Waters](https://eprint.iacr.org/2013/340).

**Links.** A link is one public key of that scheme, with encryptions of some bits, its *payload*. Precisely, a *link with $\ell$ rows* is a matrix $`M=(A;\bar{B})\in\mathbb{Z}_q^{(n+\ell)\times m}`$, where $m=(n+\ell)Q+8\lambda$, with attached matrices of the shape of $`G=I_{n+\ell}\otimes(1,2,\ldots,2^{Q-1})`$. Here $(a;b)$ stacks $a$ on $b$, and $G^{-1}$ is binary decomposition.

The link is *off* if all of it is uniform. It is *on*, with secret $S$ and payload bits $\mu_j$, if $A$ and $`S\in\mathbb{Z}_q^{\ell\times n}`$ are uniform, $\bar{B}=SA+\mathsf{E}$, and the attached matrices are $MY_j+\mu_jG$. The entries of $\mathsf{E}$ are Gaussian conditioned on $|\cdot|\le B$, and the $Y_j$ are uniform binary matrices.

To decrypt a vector $v=(a;b)$, take its *phase* $\mathrm{ph}(v)=b-Sa$ and round. The phase is linear, $\mathrm{ph}(0;b)=b$, and $\mathrm{ph}(M\xi)=\mathsf{E}\xi$ is within $Bm$ of 0 for binary $\xi$. We always round by one rule, $\mathsf{rd}(\xi)=[\xi\in[q/4,3q/4)]$ on each coordinate. It has $\mathsf{rd}(\xi+q/2)=1-\mathsf{rd}(\xi)$.

**Keys.** A key is a chain of links, each of which encrypts the secrets of those before it. A *key* of depth $d$, width $\ell$ and payload $\mathsf{p}$ has $d$ one-row links with secrets $s_1,\ldots,s_d$, and a last link with $\ell$ rows and secret $S$. When the key is on, link $a$ has the bits of $`(\mathsf{p},s_1,\ldots,s_{a-1})`$ as its payload. The key's *secret* is $S$, and its *full secret* is $(s_1,\ldots,s_d,S)$.

Call $M$ *good* if $M\xi$, for uniform binary $\xi$, is within $\eta$ of uniform. Adding $M\xi$ to a vector erases it if $M$ is good, and barely moves its phase if the link is on.

**Lemma 2 (masking and switching).** (a) A uniform matrix with $h$ rows and $hQ+8\lambda$ columns is good except with probability $\eta$. If it is good, all but an $\eta$ fraction of vectors have the form $M\xi$. (b) Take a key of $N_k$ bits whose payload $\mathsf{p}$ is fixed before the key is drawn. Even given $\mathsf{p}$, the advantage in telling on from off is at most $`\varepsilon_F=(d+\ell)\varepsilon_{lwe}+2N_k\eta`$. The same holds for a link with one attached vector $M\xi+v_0$, for fixed $v_0$.

*Proof.* (a) This is the leftover hash lemma. For binary $\xi\ne\xi'$ the difference has an entry $\pm 1$, so $M(\xi-\xi')$ is uniform. The collision probability $p_M$ of $M\xi$ therefore has mean at most $2^{-hQ-8\lambda}+q^{-h}$. By Cauchy–Schwarz the distance from uniform is at most $\frac{1}{2}\sqrt{q^hp_M-1}$, and by Jensen its mean is at most $\eta^2/2$. Markov's inequality gives the first claim. For the second, the uniform mass outside the support is at most the distance.

(b) Turn the links off from the last to the first. When a link's turn comes, its secret occurs in no payload of a link that is still on, which is why plain LWE suffices. Remove the conditioning of each error entry, at cost $\eta$ each. Replace the rows of $\bar{B}$ by uniform rows one at a time, at cost $`\varepsilon_{lwe}`$ each; the reduction makes the other rows and the attached matrices. Then apply (a) once to $M$ and once per attached column. There are at most $2N_k$ terms $\eta$. ∎

From now on, $\varepsilon_F$ is the maximum of these bounds over all the keys, tree keys and single links of a scheme.

**Selection.** We need just one homomorphic operation: choosing between two public vectors according to a shallow function $\psi$ of a link's payload and of public bits. Let $d_0$ bound the depth of the functions that we use, which are:

- a payload bit or a public bit;
- the decryption $`\mathsf{rd}\,\mathrm{ph}`$ of a public vector under an earlier one-row secret;
- the NAND of two such decryptions or bits, or the choice between them by a payload bit;
- equality of at most $n$ payload bits with public bits.

Carry-save addition gives $d_0=O(\log(nQ))$. To keep the modulus polynomial we evaluate $\psi$ as a branching program, following [Brakerski and Vaikuntanathan](https://eprint.iacr.org/2013/541) and [Alperin-Sheriff and Peikert](https://eprint.iacr.org/2014/094). By [Barrington](https://doi.org/10.1016/0022-0000%2889%2990037-8)'s theorem, $\psi$ has a program of $4^{d_0}$ steps. Step $j$ reads one input bit $\mu$ and applies a permutation $`\varpi_{j,\mu}`$ of $[5]$, and the point 0 ends at 0 exactly when $\psi=0$.

To choose between vectors $\theta_1$ and $\theta_0$, run the program backward, keeping for each point $\varsigma\in[5]$ a vector $v_j[\varsigma]$, the outcome if the run stands at $\varsigma$ after step $j$. Start after the last step, $j=4^{d_0}$, with $v_j[0]=\theta_0$ and $v_j[\varsigma]=\theta_1$ otherwise. If step $j$ reads a public bit $\mu$, put $`v_{j-1}[\varsigma]=v_j[\varpi_{j,\mu}\varsigma]`$. If it reads the payload bit with attached matrix $C$, put

```math
v_{j-1}[\varsigma]=CG^{-1}(v')+(G-C)G^{-1}(v''),\qquad v'=v_j[\varpi_{j,1}\varsigma],\quad v''=v_j[\varpi_{j,0}\varsigma].
```

The result is $\mathsf{Sel}(\psi;\theta_1,\theta_0)=v_0[0]$. Put $\beta_0=4^{d_0}Bm^2$, with $m$ the largest column count of a link of the key.

**Lemma 3 (selection).** If the link is on, then for all public bits and all $\theta_0,\theta_1$, the phase of $\mathsf{Sel}(\psi;\theta_1,\theta_0)$ is within $\beta_0$ of $`\mathrm{ph}(\theta_{\psi})`$.

*Proof.* For $C=MY+\mu G$, one step gives the vector chosen by $\mu$, plus $MY(G^{-1}(v')-G^{-1}(v''))$. The entries of $\mathsf{E}Y$ are at most $Bm$ in size, and the difference has fewer than $m$ entries, all in $`\{-1,0,1\}`$. So each step along the true run from 0 adds at most $Bm^2$. ∎

**Blocks.** For a deep circuit we spend one link per layer. Each gate decrypts its inputs with the previous link's secret, so noise never builds up.

A *template at offset $a$* is a fixed layered circuit $\phi$ on $(\mathsf{p},s_1,\ldots,s_a)$ and public bits. Its depth $d'$ has $a+1+d'\le d$, and all its outputs are in the last layer. Each wire of layer $j$ gets the vector $\mathsf{Sel}(\psi;(0;q/2),0)$ under link $a+1+j$. For an input wire, in layer 0, $\psi$ is its bit. For a gate, which is a NAND or passes a bit on, $\psi$ is that gate on the rounded phases of its input vectors under $`s_{a+j}`$.

The *block* $\mathsf{Blk}(\phi)$ is the tuple of output vectors, and it *sits at* link $a'=a+1+d'$. Any tuple of vectors is *read* at $a'$ by applying $`\mathsf{rd}\,\mathrm{ph}`$ under $`s_{a'}`$. Let $\psi_j$ be the function that reads output $j$.

**Cells.** A block spends $c=(n+1)Q$ bits on each bit of plaintext, which would be ruinous if nested $L$ deep. The compression of [Brakerski, Döttling, Garg and Malavolta](https://eprint.iacr.org/2019/720) pays for $c$ only once. Pack all $\ell$ bits into one vector $v=(a;b)$ under the last link, shift $b$ until no coordinate is near a rounding boundary, and keep one bit of each coordinate.

Let $B_0=\ell\beta_0+Bm$, and require $q>4\ell B_0$. Let $z\in[q]$ be the least shift such that, for each $j$, $\mathsf{rd}$ is constant on the interval of radius $B_0$ around $b_j+z$. It exists for every $v$, because $\mathsf{rd}$ has two jumps, each excludes $2B_0$ values of $b_j+z$, and $`4\ell B_0<q`$. Put $`\mathsf{Shrink}(v)=(a,z,\mathsf{rd}(b_1+z),\ldots,\mathsf{rd}(b_{\ell}+z))`$, a string of $c+\ell$ bits. For a template $\phi$ with $\ell$ outputs, and unit vectors $\iota_j$, the last link gives the *cell*

```math
\mathsf{Ev}(\phi;\xi)=\mathsf{Shrink}\Big(M\xi+\sum_{j=1}^{\ell}\mathsf{Sel}(\psi_j;(0;\frac{q}{2}\iota_j),0)\Big).
```

Every string $(a,z,w)$ with $|w|\le\ell$ decrypts: $\mathsf{Dec}(S,\cdot)$ has the bits $`w_j\oplus\mathsf{rd}((Sa)_j+z)`$. Let $`\mathcal{U}_{\ell}`$ be the distribution of $\mathsf{Shrink}$ of a uniform vector.

**Copies.** The hidden counter needs one more operation, after Peikert and Shiehian. Let $\ell=1$, and suppose that $\phi$ outputs a vector $`v\in\mathbb{Z}_q^{n+1}`$, with output $(j,a)$ being bit $a$ of coordinate $j$. Adding the bits back up with their weights, under the last link, gives the *copy*

```math
\mathsf{Cp}(\phi;\xi)=M\xi+\sum_{j,a}\mathsf{Sel}(\psi_{j,a};2^a\iota_j,0).
```

When the key is on, the copy has nearly the same phase under $S$ as $v$, although none of the key's links encrypts $S$. Put $\beta=c\beta_0+Bm$.

$\mathsf{Blk}$, $\mathsf{Ev}$ and $\mathsf{Cp}$ are fixed circuits in the key, the public bits and $\xi$, of size polynomial in $|\phi|,n,Q,\ell,\lambda$. They are defined whatever string stands in the key's place. Their outputs are public strings, so any template may hold them as public bits.

**Lemma 4 (evaluation).**

- (E1) Let the key be on and $`\beta_0<q/4`$. For all public bits and binary $\xi$, $\mathsf{Blk}(\phi)$ reads as the value of $\phi$, $\mathsf{Dec}(S,\mathsf{Ev}(\phi;\xi))$ is the value of $\phi$, and the phase of $\mathsf{Cp}(\phi;\xi)$ is within $\beta$ of $\mathrm{ph}(v)$.
- (E2) If the last $M$ is good and $\xi$ is uniform, then $\mathsf{Ev}(\phi;\xi)$ is within $\eta$ of $`\mathcal{U}_{\ell}`$, and $\mathsf{Cp}(\phi;\xi)$ is within $\eta$ of uniform.
- (E3) For every $S$, the first $j$ bits of $\mathsf{Dec}(S,F)$ depend only on the first $c+j$ bits of $F$, and $\mathsf{Dec}(S,0^c\Vert w)=w$.
- (E4) If $\ell\le\mathrm{poly}(\lambda,nQ,s)$ for a size $s$, then some $q=\mathrm{poly}(\lambda,s)$ meets $q>4\ell B_0$ and $q>32\beta$, whatever $d$ and $|\mathsf{p}|$ are.

*Proof.* (E1) Lemma 3 and induction on the layers give the first claim. So $\psi_j$ equals output $\phi_j$, and by Lemma 3 the vector $(a;b)$ inside $\mathsf{Ev}$ has $`b_j=(Sa)_j+\frac{q}{2}\phi_j+e_j`$ with $|e_j|\le B_0$. By the choice of $z$, the error does not affect the rounding:

```math
\mathsf{rd}(b_j+z)=\mathsf{rd}((Sa)_j+z+\tfrac{q}{2}\phi_j)=\mathsf{rd}((Sa)_j+z)\oplus\phi_j.
```

For $\mathsf{Cp}$, the selected vectors sum to $v$, and there are $c$ terms. (E2) A fixed vector plus $M\xi$ is within $\eta$ of uniform. (E3) This follows from the definition and $\mathsf{rd}(0)=0$. (E4) Both right sides are at most $(\lambda sQ)^{O(1)}$, so $Q=O(\log(\lambda s))$ suffices. ∎

**Extractable trees.** Selection also gives a hash tree whose root secretly contains one chosen leaf. The key encrypts an index, and each node encrypts whichever of its children lies toward that index. This is the somewhere statistically binding hash of [Hubáček and Wichs](https://eprint.iacr.org/2014/669) (their Theorem 3.2).

The key is a chain of $\delta'$ one-row links as above, with $`\beta_0<q/4`$. Its payload is an index $i\in[2^{\delta'}]$ with bits $`i_1,\ldots,i_{\delta'}`$, lowest first, and when it is on we say that it is *bound at $i$*. Leaves are strings of $\ell'$ bits, and the *empty* leaf is zero. A node of height $j\ge 1$ is a tuple of $\ell'$ vectors, which $`\mathrm{val}_j`$ reads at link $j$, and $`\mathrm{val}_0`$ is the identity. Coordinate $a$ of the parent $`\mathsf{nd}_j(\Lambda_0,\Lambda_1)`$ is $\mathsf{Sel}(\psi;(0;q/2),0)$ under link $j$, where $\psi$ is bit $a$ of $`\mathrm{val}_{j-1}(\Lambda_{i_j})`$. Roots, paths and openings are as in any hash tree, and the extractor is $`\mathsf{xt}=\mathrm{val}_{\delta'}`$.

The ledger's trees grow by appending leaves, so we need a way to show that one root continues another. A root $rt'$ *extends $rt$ at $f'$* if there are paths from one leaf at position $f'$ to $rt$ and to $rt'$ with equal left siblings, and the right siblings on the path to $rt$ are the roots of all-empty subtrees.

**Lemma 5 (extractable trees).** Under every key, true paths pass, and if an array is empty beyond $f'$ and another agrees with it up to $f'$, then the second root extends the first at $f'$. Under a key bound at $i$:

- (a) If $rt$ opens at $i$ to a leaf, that leaf is $\mathsf{xt}(rt)$.
- (b) If $rt'$ extends $rt$ at $f'$, then $\mathsf{xt}(rt)=\mathsf{xt}(rt')$ when $i\le f'$, and $\mathsf{xt}(rt)$ is empty when $i>f'$.

Binding a uniform key costs $\varepsilon_F$. Roots have $\ell'c$ bits, and paths at most $\delta'\ell'c$.

*Proof.* The first two claims hold because nodes are deterministic. By Lemma 3, $`\mathrm{val}_j(\mathsf{nd}_j(\Lambda_0,\Lambda_1))=\mathrm{val}_{j-1}(\Lambda_{i_j})`$ for all strings. On a path at $i$ the chosen child is always the path's own node, which gives (a), and (b) for $i=f'$. Otherwise let $j$ be the top bit where $i$ and $f'$ differ. Above $j$ the chosen child is on the path, and at $j$ it is the sibling. If $`i<f'`$, that is a left sibling, common to both paths. If $i>f'$, on the path to $rt$ it is an all-empty subtree, whose value is empty by induction. Lemma 2(b) gives the cost. ∎

### D. The outer proof

A batch argument promises no privacy, so an object never shows one. It shows an *outer proof* that its maker knows one. Under a uniform key the outer proof statistically hides which witness was used, and under a working key the witness can be decrypted from it. We use the proof of a Hamiltonian cycle that [Canetti, Lombardi and Wichs](https://eprint.iacr.org/2018/1248), and then Peikert and Shiehian, make non-interactive with a correlation-intractable hash.

The standard reduction maps a circuit $\Phi$ of preset size to a directed graph without loops on $N_Z=\mathrm{poly}(|\Phi|)$ nodes, and maps satisfying inputs to Hamiltonian cycles and back. The prover commits to a random cycle. It then shows either that this is a cycle, or that it fits inside a permuted copy of the graph. The key is $k_H$ and a one-row link $M_Z$ with $`Bm<q/4`$.

**The prover** $`\mathsf{P}_Z(\Phi;wit)`$ works as follows.

1. For $j=1,\ldots,L_Z$, draw a permutation $\varphi_j$ of the nodes, and let $`\mathcal{C}_j`$ be the adjacency matrix of the permuted cycle.
2. Commit to each entry $\mu$ of $`\mathcal{C}_j`$ as $M_Z\xi+(0;\mu q/2)$, with its own uniform binary $\xi$. Call the result $\Gamma_j$.
3. Compute the challenge $`\epsilon=H_Z(\Gamma_1,\ldots,\Gamma_{L_Z})`$.
4. If $\epsilon_j=0$, answer with $`\mathcal{C}_j`$ and every $\xi$ used for it. If $\epsilon_j=1$, answer with $\varphi_j$ and the $\xi$ at the images of non-edges. Pad the answers to one length.

Each permutation comes from a Fisher–Yates shuffle whose indices are uniform integers of $2\lambda+\lceil\log_2N_Z\rceil$ bits, reduced modulo their range. So any randomness gives a permutation, and it is within $N_Z\eta$ of uniform.

**The verifier** $`\mathsf{V}_Z`$ recomputes $\epsilon$ and checks the openings. If $\epsilon_j=0$, it checks that $`\mathcal{C}_j`$ is a cycle through all nodes. If $\epsilon_j=1$, it checks that $\varphi_j$ is a permutation and that the opened entries are 0. It accepts honest proofs for every key and all randomness.

**Lemma 6 (outer proof).** (a) For good $M_Z$ and every $k_H$ and $\Phi$, proofs from any two witnesses are within $\varepsilon_W=2L_ZN_Z^2\eta$. (b) Let $M_Z$ be on with secret $s_Z$, and let $k_H$ be uniform. From $s_Z$ and an accepted proof, a *decoder* computes a satisfying input of $\Phi$, except with probability $`\varepsilon_{ci}`$. This holds even if $\Phi$ and the proof come from an adversary who knows $s_Z$.

*Proof.* (a) Change the witness in one repetition $j$ at a time, fixing the randomness of the others. Make $\varphi_j$ uniform on both sides, at cost $2N_Z\eta$. The proof is now a function of $\Gamma_j$ and its answer, and $\epsilon_j$ is a function of $\Gamma_j$. For either witness $`\mathcal{C}_j`$ is a uniform cycle, so the two distributions agree where $\epsilon_j=0$. Where $\epsilon_j=1$, they are restrictions of the distributions of $\Gamma_j$ with the second kind of answer. In those, the opened entries do not depend on the witness, and each of at most $N_Z^2-N_Z$ closed entries is within $\eta$ of uniform. So one repetition costs $2N_Z^2\eta$ in all.

(b) Let $f_Z$ name the challenges that a cheat could answer: $`f_Z(\Gamma)_j=1`$ exactly if the decrypted matrix $`\mathsf{rd}\,\mathrm{ph}(\Gamma_j)`$ is not a cycle through all nodes. This circuit depends only on $s_Z$, so except with probability $`\varepsilon_{ci}`$ there is a $j$ with $`\epsilon_j\ne f_Z(\Gamma)_j`$. An entry that opens to $\mu$ decrypts to $\mu$, so $\epsilon_j=0$ would give $`f_Z(\Gamma)_j=0`$. Hence $\epsilon_j=1$, and the decrypted matrix is a cycle that is 0 on the images of non-edges. Its preimage under $\varphi_j$ is a Hamiltonian cycle of the graph. ∎

### E. The compiler

#### E.1 Descent systems

The compiler does not need to know what its statements mean. It needs rules for making them, and a way to step from a bad statement down to a bad input. A *descent system* supplies both.

First, a *lower setup* samples $(\mathsf{pp},\mathsf{td},\mathsf{aux})$: the application's public constants, its trapdoor, and side data. This setup is efficient, or is given as non-uniform advice. The system then has five circuits of size at most $t_0$, with constants from $\mathsf{pp}$. The last three also read $\mathsf{td}$, as an input that we suppress.

- $\mathsf{Base}(y;w)$ says that $w$ is a witness for the base statement $y$.
- $\mathsf{Mrg}(y;y_1,\ldots,y_K,w)$ says that a hop may go from $y_1,\ldots,y_K$ to $y$, with witness $w$.
- $\mathsf{Bad}(y)$ says that $y$ is bad.
- $`J(y,y_1,\ldots,y_K,w)\in\{1,\ldots,K\}`$ names the input to blame.
- The relation $y'\preceq y$ says what must tie a bad ancestor $y'$ to $y$. In most of our uses it always holds.

The system is *ranked* if a further circuit of this kind, which also reads $\mathsf{td}$, gives a set $`P(y)\subseteq\{1,\ldots,L\}`$. These are the keys under which the evidence for $y$ may be wrapped, and the outermost is the *rank* $r(y)=\min P(y)$. For every $\mathsf{td}$ that the setup can output, $\preceq$ must be reflexive and transitive, whether or not the system is ranked, and every $P(y)$ must be nonempty.

A hop to a bad statement $y$ should meet three conditions.

- (D1) The blame is right: $\mathsf{Bad}(y_J)$ and $y_J\preceq y$.
- (D2) The new rank is unused: $r(y)\notin P(y_J)$.
- (D3) Higher ranks are kept: every member of $P(y_J)$ above $r(y)$ lies in $P(y)$.

The *closure error* $\varepsilon_C$ is the probability that an adversary given $(\mathsf{pp},\mathsf{td},\mathsf{aux})$ finds inputs with $\mathsf{Mrg}=1$ and $\mathsf{Bad}(y)$ that fail one of them. For an unranked system, only (D1) counts.

In the opening example, $P(y)$ is the set of positions of the 1s in the depth. From depth 5 to depth 6 it goes from $`\{1,3\}`$ to $`\{2,3\}`$: the new rank 2 was unused, and 3 is kept. Adding 1 without overflow always meets (D2) and (D3) in this way (`hop_succ` in [Lean](#m-lean)). We first compile ranked systems, and Section G then gives any descent system hidden ranks.

#### E.2 Objects, tables and claims

A hop proves its work by a batch argument, and one instance of that argument is too small to run the verifier, which reads the instance's whole circuit. Yet evidence may include an accepted proof. So we write evidence out as the run of a *claim circuit* that checks it, with one wire to a cell. A wrong run is wrong at some gate. Each instance can then answer for one gate, and a complaint can expose a faulty array by opening four cells.

**The string.** Let $T=2^{\delta}$. The string is $`(\mathsf{ek}_1,\ldots,\mathsf{ek}_L,M_{*},c^{*},\mathsf{hk},\mathsf{hk}_X,\mathsf{crs}_B,M_Z,k_H)`$, drawn independently of the lower setup. Here $`\mathsf{ek}_i`$ is the key of array $i$, with depth $d$, width $\ell_i$ and secret $S_i$, and all $L$ keys share one $(n,q)$. The one-row link $`M_{*}`$ has $`Bm<q/4`$ and one attached vector $`c^{*}`$, and serves the proof of unlinkability. The key $\mathsf{hk}$ is for $\mathsf{Hs}$, and $`\mathsf{hk}_X`$ is for an extractable tree of depth $\delta$.

In Sections E and F, $k$ is the list of secrets $(\mathsf{td},S_1,\ldots,S_L)$, and $k_i$ is $k$ with $S_i,\ldots,S_L$ set to zero. We truncate other such lists in the same way. The payload of $`\mathsf{ek}_i`$ is $k_i$.

**Cells and tuples.** A cell of array $i$ encrypts a *tuple* of four fields. The field $\mathsf{bit}$ is the value of one wire, and the others are for nesting. The pointer $\mathsf{ptr}=(\text{root},\text{rank})$ names the nested array, $\mathsf{sub}$ is that array's cell at the same position, and $\mathsf{path}$ leads from $\mathsf{sub}$ to the root. A nested array has a higher rank, so we fix the lengths $\ell_i$ of tuples and $n_i$ of cells from the top down:

```math
n_{L+1}=0,\qquad\ell_i=1+(\kappa+\lceil\log_2(L+2)\rceil)+\delta\kappa+n_{i+1},\qquad n_i=\ell_i+c.
```

We pad cells with zeros to $n_1$ bits, and take any string of that length as a cell. It *fits* $r'$ if $1\le r'\le L+1$ and it is zero beyond bit $`n_{r'}`$. So a tuple whose $\mathsf{sub}$ fits $i+1$ takes $\ell_i$ bits. The map $`\mathsf{Dec}_r`$ applies $\mathsf{Dec}(S_r,\cdot)$ to the first $n_r$ bits of a cell, and gives a tuple.

A tuple is *sound at $p$ for $(\hat{h},r')$* if that is its $\mathsf{ptr}$, its $\mathsf{sub}$ fits $r'$, and its $\mathsf{path}$ opens $\hat{h}$ at $p$ to $\mathsf{sub}$. An array that nests nothing uses the *null pointer* $(\mathsf{HT}(0),L+1)$, which names the all-zero array.

**Objects.** An object is $o=(\tau,D^1,\ldots,D^L)$. Each $D^i$ is an array of $T$ cells that fit $i$, sent without padding. The short part $\tau=(y,h,\pi)$ holds the statement, the roots $h=(h^1,\ldots,h^L)$ of the arrays, and an outer proof.

**Entries.** A table describes the claim circuit, with an *entry* for each wire. The circuit will contain the verifier, and the verifier must refer to the table, so both take the table's root $\gamma$ as an input. The circuit is also given a list of secrets $k'$, the statement $y$ and a pointer $\varrho$.

An entry $\mathsf{e}=(type,out,u,v,op)$ has $u,v,op\in[T]$, and is padded to $n_1$ bits. At index $g$, and given $(k',\gamma,y,\varrho)$, it imposes a *rule* on the bits $a_g,a_u,a_v$ of wires $g,u,v$. According to its type, $a_g$ is *free*, or a constant, or $\mathrm{NAND}(a_u,a_v)$, or *tied* to equal bit $op$ of $\gamma$, $k'$, $y$ or $\varrho$. If $out=1$, then $a_g$ must also be 1.

The entry *names* the positions $\mathsf{pos}(g,\mathsf{e})=(g,u,v,0)$. Position 0 is there to make all tuples agree on one pointer. The test $\mathsf{Con}(k',\gamma,y;g,\mathsf{e};\cdot)$ takes the four tuples at these positions, and lets $\varrho$ be the fourth one's $\mathsf{ptr}$. It is 1 if the rule holds on the bits of the first three, and each tuple is sound at its position for $\varrho$.

**Complaints.** A *complaint* $\nu$ has an index $g$, an entry $\mathsf{e}$, four cells and five paths. Take a statement $y'$ of rank $r$, with roots $h'$. The complaint is *upheld*, written $\mathsf{Viol}(k',\gamma;y',h',\nu)=1$, if

- $\gamma$ opens at $g$ to $\mathsf{e}$;
- the cells fit $r$, and $h^{\prime r}$ opens to them at $\mathsf{pos}(g,\mathsf{e})$;
- $`\mathsf{Con}(k'_r,\gamma,y';g,\mathsf{e};\cdot)=0`$ on their decryptions by $`\mathsf{Dec}_r`$ under $k'$.

This test reads only $\mathsf{td},S_1,\ldots,S_r$, so it has one value on $k$ and on every $k_i$ with $i>r$. Any higher key can judge a complaint.

**The claim circuit.** Evidence for $y$ concerns a statement $y'$, with roots $h'$ and a proof $\pi'$. A bit $be$ says that $y'$ is a base, and otherwise a bit $ty$ tells a record from a nest. Let $V(\gamma,\tau)$ be the verifier of Section E.4. The claim circuit has two parts, and the first is

```math
\mathsf{Cl}_1=be\vee V(\gamma,(y',h',\pi')).
```

The second, $`\mathsf{Cl}_2(k',y,\varrho;be,y',h',\gamma;ty,\nu,w_0)`$, is 1 if $\mathsf{Bad}(y')$ and the evidence has one of three types.

- *Base:* $be=1$, $\mathsf{Base}(y';w_0)$ and $y'\preceq y$.
- *Record:* $be=0$, $ty=1$, $`r(y')<r(y)`$ and $\mathsf{Viol}(k',\gamma;y',h',\nu)$.
- *Nest:* $be=0$, $ty=0$, $y'\preceq y$, $`P(y')\subseteq P(y)\setminus\{r(y)\}`$ and $\varrho=(h^{\prime r(y')},r(y'))$. Then $r(y')>r(y)$.

The two parts are handled differently. $`\mathsf{Cl}_1`$ is large, but it involves neither $k'$ nor $y$, so a hop can copy its run wire by wire. $`\mathsf{Cl}_2`$ has to be run afresh for each new statement and key, but it holds no verifier, so every instance can afford to run all of it. We number the wires in $[T]$ and sort them accordingly.

- $U_0$ holds the inputs that the parts share: $be,y',h'$ (free) and $\gamma$ (tied).
- $U_2$, which includes wire 0, holds the rest of $`\mathsf{Cl}_2`$: the inputs $k',y,\varrho$ (tied) and $ty,\nu,w_0$ (free), constants, and gates that read $U_0\cup U_2$.
- $U_1=[T]\setminus U_2$ holds $U_0$ and the rest of $`\mathsf{Cl}_1`$: the input $\pi'$ (free), constants, gates that read $U_1$, and free padding.

The two output wires have $out=1$, and entries other than gates have $u=v=g$. Rules in $U_1$ ignore $k'$, $y$ and $\varrho$. Call the table $\mathsf{Tab}$, and put $`\gamma^{*}=\mathsf{HT}(\mathsf{Tab})`$.

An array of tuples meets *constraint $g$ for $(k',y)$* if $`\mathsf{Con}(k',\gamma^{*},y;g,\mathsf{Tab}[g];\cdot)=1`$ on it. It is *evidence* for $y$ if it meets all $T$ constraints for $`(k_{r(y)},y)`$. A *break* is a pair $(\tau,\nu)$ with $`V(\gamma^{*},\tau)=1`$, $\mathsf{Bad}(y)$ and $`\mathsf{Viol}(k,\gamma^{*};y,h,\nu)=1`$.

**Lemma 7 (runs).** Fix $`(k',\gamma^{*},y,\varrho)`$ and bits on the wires. (a) If the rules of $U_0\cup U_2$ hold, then the $\gamma$ wires carry $`\gamma^{*}`$, and $`\mathsf{Cl}_2=1`$ on $k',y,\varrho$ and the free wires. (b) If the rules of $U_1$ hold, then $`\mathsf{Cl}_1=1`$ on $`\gamma^{*}`$ and the free wires. (c) Let the bits on $U_2$ be the run of $`\mathsf{Cl}_2`$ on $k',y,\varrho$, the bits on $U_0$ and some $(ty,\nu,w_0)$. If the run outputs 1, then all rules of $U_2$ hold.

*Proof.* The gates of $U_0\cup U_2$ read only that set, and likewise for $U_1$. By induction in gate order each bit is its wire's value, and the output rule gives 1. Part (c) is the definition of a run. ∎

The lemma is also proved in [Lean](#m-lean), for the lists $k'=k_i$, pointers of rank at most $L+1$, and any table of such entries in which the two output wires are gates that compute $`\mathsf{Cl}_1`$ and $`\mathsf{Cl}_2`$. The matching Lean statements are `Nand.sound0` together with `Nand.sound2` for part (a), `Nand.sound1` for part (b), and `Nand.complWire` for part (c).

#### E.3 What array $i$ encrypts

Whoever makes a hop lacks the trapdoor, which decides the input to blame and the new rank. So they fill every array $i$ as if $i$ were the rank, by evaluating templates under $`\mathsf{ek}_i`$. The templates open the blamed input one layer at a time, in *stages*, until they reach something to nest, record or carry over. From here to the end of Section F, $m$ counts stages.

The templates draw on two kinds of bits that the maker holds in the clear. The *headers* are $`(\gamma,y,be,w,(y_j,h_j)_{j\le K})`$, where $be=1$ when making a base. The *data at $u$* are, for every input $j$ and rank $r$, a cell $D_j^r[u]$, its path $pa_j^r[u]$, and a bit $W_j[u]$. The bits $W_j$ should be the run of $`\mathsf{Cl}_1`$ that verifies input $j$. By definition they are $(be,y_j,h_j,\gamma)$ on $U_0$ and 0 on $U_2$. Everything below is a total function of $k_i$ and these bits.

**Stages.** Stage $m$ looks at an object with statement $y^m$ and roots $h^m$, starting from the blamed input, $(y^0,h^0)=(y_J,h_J)$. Let $r_m=r(y^m)$, and let $\hat{h}^m$ be component $r_m$ of $h^m$. So that all stages look alike, we first write the input as if it were nested:

```math
X^{-1}[u]=\big(W_J[u],\ (\hat{h}^0,r_0),\ pa_J^{r_0}[u],\ D_J^{r_0}[u]\big).
```

For $`0\le m<i`$, let $`X^m[u]=\mathsf{Dec}_{r_m}(X^{m-1}[u].\mathsf{sub})`$ under $k_i$, and read $(y^{m+1},h^{m+1})$ from the bits of $X^m$ on $U_0$. So $X^{m-1}$ shows the object of stage $m$ from outside, as a proof with an unread array, and if $`r_m<i`$ then $X^m$ shows what is inside. Of all the data, $X^m[u]$ depends only on those at $u$ and on $U_0$.

**Complaint trees.** All cells of the new array must agree on whether $X^m$ is faulty, though each instance sees only a little of it. So we hold a tournament. Each index $g$ enters a complaint if it has one, and each match passes on an upheld complaint if it is given one. An instance need only follow its own path to the root: if its complaint is upheld then so is the winner, whatever the others entered.

Instance $g$ looks at gate $g$ and at all of $`\mathsf{Cl}_2`$. Given an entry $\mathsf{e}$ for $g$, it checks the entries in $`\mathcal{G}(g)=\{g\}\cup U_0\cup U_2`$, taking those on $U_0\cup U_2$ from $\mathsf{Tab}$. They name exactly the positions in the set $\mathcal{Q}(g)=\mathsf{pos}(g,\mathsf{e})\cup U_0\cup U_2$. The tournament is a binary tree of blocks, made from two templates.

- $`\mathsf{leaf}_{i,m}`$ finds the first $g'\in\mathcal{G}(g)$ at which $`\mathsf{Con}((k_i)_{r_m},\gamma,y^m;\cdot)`$ fails on $X^m$, and outputs zero if there is none. Otherwise it outputs a complaint: $g'$, its entry and path to $\gamma$, and the fields $\mathsf{sub},\mathsf{path}$ of $X^{m-1}$ at the named positions. Its public bits are the headers, $g$, $\mathsf{e}$, the paths to $\gamma$ and the data on $\mathcal{Q}(g)$.
- $`\mathsf{node}_{i,m,j}`$ reads two blocks of height $j-1$ as $\nu,\nu'$. It outputs $\nu$ if $\mathsf{Viol}(k_i,\gamma;y^m,h^m,\nu)=1$, and otherwise $\nu'$. Its public bits are the two blocks, the headers and the data on $U_0$.

Blocks are made by $\mathsf{Blk}$ under $`\mathsf{ek}_i`$, and each height starts at the link where the height below sits. The root block is $`\Lambda_{i,m}`$, and it reads as the winner $\nu_m$.

**Output.** The template $`\mathsf{out}_i`$ computes the new tuple at a position $p$. Its public bits are the headers, $p$, the data at $p$ and on $U_0\cup U_2$, and the roots $`\Lambda_{i,0},\ldots,\Lambda_{i,i-1}`$. It first picks a *source*, the array from which to copy the run of $`\mathsf{Cl}_1`$, and a triple $(ty,\nu,w_0)$. If $be=1$, the source has the bits $W_1$ and the triple is $(0,0,w)$. Otherwise it takes the first of these cases that occurs, for $m=0,\ldots,i-1$ in turn.

| Case | Condition | Source | Triple |
|-|-|-|-|
| NEST | The array cannot be read: $r_m\ge i$ | $X^{m-1}$ | $(0,0,0)$ |
| RECORD | The winner is upheld: $\mathsf{Viol}(k_i,\gamma;y^m,h^m,\nu_m)=1$ | $X^{m-1}$ | $(1,\nu_m,0)$ |
| CARRY | $X^m$ is a base or a record: it has $be=1$ or $ty=1$ | $X^m$ | That of $X^m$ |

In the opening example, the hop to object 6 has rank $i=2$. Stage 0 opens object 5 and finds a faultless nest, so no case occurs. Stage 1 meets object 4, of rank 3, which is NEST. The hop to object 8 has $i=4$, so it opens objects 7, 6 and 4, and ends with CARRY at stage 2.

In NEST, the new tuple has the source's $\mathsf{ptr},\mathsf{path},\mathsf{sub}$ at $p$, and $\varrho$ is the source's $\mathsf{ptr}$ at 0. Otherwise $\varrho$ is the null pointer, and the tuple has $\varrho$, its true path and a zero cell. For $p\in U_1$, the tuple's bit is the source's. For $p\in U_2$, it is wire $p$ of the run of $`\mathsf{Cl}_2`$ on $k_i$, the new $y$, $\varrho$, the source's bits on $U_0$ and the triple. If no case occurs, or $\mathsf{sub}$ does not fit $i+1$, the output is zero.

#### E.4 The step circuit, the verifier and the algorithms

**The step circuit.** Instance $g$ of $C[\gamma,y,h]$ redoes just the part of a hop that yields the cells named by entry $g$. Its witness has $`be,w,(y_j,h_j)_j`$, an entry $\mathsf{e}$, the data at each position of $\mathcal{Q}(g)$, $\delta$ sibling blocks for each pair $(i,m)$, and randomness and paths. It makes four checks.

- (C1) *The hop is allowed.* If $be=1$, then $\mathsf{Base}(y;w)=1$ and $y_1=y$. If $be=0$, then $\mathsf{Mrg}(y;y_1,\ldots,y_K,w)=1$.
- (C2) *The data match the roots.* The root $\gamma$ opens at each $g'\in\mathcal{G}(g)$ to its entry. For all $j,r$ and $u\in\mathcal{Q}(g)$, the cell $D_j^r[u]$ fits $r$, and $pa_j^r[u]$ opens $h_j^r$ at $u$ to it. A position that occurs twice has equal data, and $\mathsf{e}=\mathsf{Tab}[g]$ if $g\in U_0\cup U_2$.
- (C3) *The inputs verify, at this gate.* If $g\in U_1$, the rule of $\mathsf{e}$, given $(0,\gamma,0,0)$, holds on each $W_j$.
- (C4) *The new cells are right.* Compute each $`\Lambda_{i,m}`$ from the leaf block at $g$ and the siblings, placed left or right by the bits of $g$. For all $i$ and $p\in\mathsf{pos}(g,\mathsf{e})$, the root $h^i$ opens at $p$ to $`\mathsf{Ev}(\mathsf{out}_i\text{ at }p;\xi_{i,p})`$ under $`\mathsf{ek}_i`$.

The batch argument shows only that a witness exists, which means little, since collisions in plain trees exist too. The reduction needs the witness in hand. So the prover commits to all $T$ witnesses in an extractable tree under $`\mathsf{hk}_X`$, with root $rt$. Instance $g$ of $C'[\gamma,y,h,rt]$ checks that $rt$ opens at $g$ to a witness of instance $g$ of $C$.

It would not do to hash the arrays themselves with extractable trees. A root that binds a cell statistically is as long as the cell. With such a root in $\mathsf{ptr}$ we would have $`\ell_i\ge 2n_{i+1}`$, and lengths would grow as $2^L$ (`binding_root_blowup` in Lean).

**The verifier.** The circuit $\Phi[\gamma,y,h]$ accepts a pair $(rt,\pi_B)$ with $`V_B(\mathsf{crs}_B,C'[\gamma,y,h,rt],\pi_B)=1`$. It also accepts a binary $`\xi^{*}`$ with $`c^{*}=M_{*}\xi^{*}`$. Put $`V(\gamma,\tau)=\mathsf{V}_Z(\Phi[\gamma,y,h],\pi)`$.

The second branch is a [simulation trapdoor](../../08-zero-knowledge.md), the technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010). Under almost every uniform string it gives $\Phi$ a witness that does not depend on the call, which is how we prove unlinkability. Nobody generates $`\xi^{*}`$, since $`c^{*}`$ is just part of the uniform string, but whoever found one could forge proofs.

**The algorithms.** $\mathsf{Check}(o)$ accepts if $h^i=\mathsf{HT}(D^i)$ for all $i$, and $`V(\gamma^{*},\tau)=1`$. A hop, $\mathsf{Step}(y,o_1,\ldots,o_K,w)$, sets $be=0$. A base comes from $\mathsf{Start}(y,w)$, which sets $be=1$ and takes dummy inputs, with $y_j=y$, $D_j^r=0$, $h_j^r=\mathsf{HT}(0)$ and $\pi_j=0$. Both go on in the same way.

1. Let $W_j$ be the run of $`\mathsf{Cl}_1`$ on $`(be,\tau_j,\gamma^{*})`$.
2. Build the complaint trees over all $T$ leaves, with the true entries and paths.
3. Set $`D^i[p]=\mathsf{Ev}(\mathsf{out}_i\text{ at }p;\xi_{i,p})`$, with fresh randomness for each cell.
4. Compute $h$, the root $rt$ of the $T$ witnesses, the batch proof $\pi_B$ and the outer proof $\pi$.

A call is *valid* if $\mathsf{Base}(y;w)=1$ for $\mathsf{Start}$, or if the $o_j$ are valid and $\mathsf{Mrg}=1$ for $\mathsf{Step}$.

These definitions look circular: an array holds a run of the verifier, which checks a proof about arrays. But an instance touches few cells, so the verifier's size is polynomial in $\delta=\log_2T$, and a large enough $T$ has room for its run.

**Lemma 8 (well-foundedness and sizes).** The definitions are well founded, with $T$, all moduli and all running times $\mathrm{poly}(\lambda,t_0,K,L)$. An object has $|\tau|+T\sum_in_i=O(L^2T(c+\delta\kappa))$ bits.

*Proof.* Fix $\delta$, and then $\kappa>\log_2(L+2)+2$. Since $\ell_1\le L(c+(\delta+2)\kappa)$, (E4) gives $(n,q,\ell_i)$. Next fix $\mathsf{Viol}$, $`\mathsf{Cl}_2`$, $U_0$, $U_2$ and their entries, and after them the templates and the depth $d$. Last come $C$, $`\mathsf{hk}_X`$, $C'$, $V_B$, $\Phi$, $V$, $\mathsf{Tab}$ and $`\gamma^{*}`$, in that order. Nothing refers forward, because $`\mathsf{Cl}_2`$ holds no $`\mathsf{ek}_i`$ and no $V$, $C$ holds no $V$, and $\gamma$ is an input throughout.

Each step is polynomial, so there are at most $(\Theta\delta)^{\vartheta}$ wires, for $\Theta=\lambda t_0KL$ and a constant $\vartheta$. Take $\delta=\lceil 2\vartheta\log_2\Theta\rceil$, which is at most $\Theta$ for large $\lambda$. Then $(\Theta\delta)^{\vartheta}\le 2^{\delta}\le 2\Theta^{2\vartheta}$. ∎

### F. The compiler theorem

Under a uniform string, the output of a valid call hides how it was made. Under the *binding string*, a valid object with a bad statement can be traced to a bad base. In that string $M_Z$, $`M_{*}`$ and all the $`\mathsf{ek}_i`$ are on, $`c^{*}=M_{*}\xi+(0;q/2)`$ for a uniform binary $\xi$, and the rest is uniform.

**Theorem 1 (the compiler).** Take a ranked descent system.

- (a) For every string, every $\mathsf{pp}$ and all randomness, a valid call for $y$ returns a valid object with statement $y$.
- (b) For all but a fraction $(L+3)\eta$ of strings, there is a binary $`\xi^{*}`$ with $`c^{*}=M_{*}\xi^{*}`$, and the following holds for any such $`\xi^{*}`$ and every $\mathsf{pp}$. The output of any valid call for $y$ is within $LT\eta+\varepsilon_W$ of a distribution $\mathcal{D}(y)$ that can be sampled given $`\xi^{*}`$.
- (c) Given $(\mathsf{pp},\mathsf{td},\mathsf{aux})$, the advantage in telling the binding string from a uniform one is at most $(L+2)\varepsilon_F$. Under the binding string, an adversary that also holds all full secrets finds a break with probability at most $`\varepsilon_S=\varepsilon_{ci}+T(\varepsilon_F+\varepsilon_i+\varepsilon_{ss}+\varepsilon_{cr}+\varepsilon_C)`$.
- (d) An extractor $`\mathsf{Ext}_1(k,o)`$ maps every valid $o$ with $\mathsf{Bad}(y)$ either to a break, or to $(y_0,w_0)$ with $\mathsf{Base}(y_0;w_0)$, $\mathsf{Bad}(y_0)$ and $y_0\preceq y$. In the second case it *succeeds*. So the probability that the adversary of (c) outputs such an $o$ on which $`\mathsf{Ext}_1`$ does not succeed is at most $\varepsilon_S$.

No term depends on the depth or shape of the history, except through the adversary's size. With ideal primitives, [Lean](#m-lean) proves part (a) (`Alg.start_valid`, `Alg.step_valid`) and the first claim of (d) (`Sys.extract_or_break`). It also adds up the errors in (c) and (d), taking each error as a hypothesis (`break_bound`, `extraction_bound`). Part (b), the switch in (c) and the reductions behind the errors are proved on paper only.

The heart of the proof is that a satisfied instance gets its own gate right, whatever the rest of the input holds.

**Lemma 9 (local step).** Let the $`\mathsf{ek}_i`$ be on, let $y$ be bad, and put $i=r(y)$. Let a witness with entry $\mathsf{Tab}[g]$ satisfy instance $g$ of $`C[\gamma^{*},y,h]`$, and meet (D1) to (D3) if $be=0$. Then the decryptions of the cells of array $i$ in (C4) meet constraint $g$ for $(k_i,y)$.

*Proof.* By (E1), these decryptions are the values of $`\mathsf{out}_i`$, and computed blocks read as their templates' values. The case, source, triple and $\varrho$ are the same at all four positions. For $g\in U_1$ the three bits are the source's, and for $g\in U_2$ Lemma 7(c) applies, so three facts suffice.

- (F1) If $g\in U_1$, its rule holds on the source's bits.
- (F2) The output tuples are not replaced by zero, and are sound for $\varrho$. This is immediate for the null pointer.
- (F3) The run of $`\mathsf{Cl}_2`$ outputs 1.

If $be=1$, then (F1) is (C3), and (F3) holds with type base, by (C1) and $y\preceq y$. So let $be=0$. We claim that whenever stage $m$ is reached:

1. every tuple of $X^{m-1}$ on $\mathcal{Q}(g)$ is sound for $(\hat{h}^m,r_m)$;
2. the bits of $X^{m-1}$ on $U_0$ are $`(0,y^m,h^m,\gamma^{*})`$, and if $g\in U_1$, its rule holds on $X^{m-1}$;
3. $\mathsf{Bad}(y^m)$, $y^m\preceq y_J$, $P(y^m)\subseteq P(y_J)$ and $r_m>m$.

For $m=0$ this is (C2), (C3) and (D1). Assume it for $m$, and suppose that neither NEST nor RECORD occurs there. Then $`r_m<i`$, so $X^m$ is decrypted with the true $`S_{r_m}`$. If a constraint of $\mathcal{G}(g)$ for $`(k_{r_m},y^m)`$ failed on $X^m$, the leaf's complaint would be upheld, by (C2) and item 1. So would the complaint at every node above it, whatever the siblings read as, and that is RECORD.

Hence all these constraints hold on $X^m$. The rule of $g$ holds, every tuple on $\mathcal{Q}(g)$ is sound for $X^m[0].\mathsf{ptr}$, and by Lemma 7(a), $`\mathsf{Cl}_2=1`$ for $`(k_{r_m},y^m)`$ with root $`\gamma^{*}`$. Call this $`(*)`$. If CARRY does not occur either, then the type is nest, which gives the claim for $m+1$ by transitivity and $`r_{m+1}>r_m`$. At stage $i-1$ we would have $r_m\ge i$, so some case occurs, at a stage $m$.

- *NEST.* (F1) is item 2. Since $r_m\in P(y_J)$, (D2) gives $r_m>i$. So $\mathsf{sub}$ fits $i+1$, and (F2) holds with $\varrho=(\hat{h}^m,r_m)$. The members of $P(y^m)$ lie in $P(y_J)$ above $i$, so they lie in $`P(y)\setminus\{i\}`$ by (D3). Also $y^m\preceq y_J\preceq y$, so (F3) holds with type nest.
- *RECORD.* (F1) is item 2. Since $`r_m<i`$ and $\mathsf{Viol}$ was tested under $k_i$, (F3) holds with type record.
- *CARRY.* By $`(*)`$, (F1) holds and the source is a base or a record for a bad $y'$. It keeps its type for $y$. For a base, $y'\preceq y^m\preceq y$. For a record, $`r(y')<r_m<i`$, and $\mathsf{Viol}$ has one value on $`k_{r_m}`$ and $k_i$. ∎

In Lean the lemma is `Sys.c_core`, with (E1) and the conclusions of Lemma 7 as hypotheses.

*Proof of Theorem 1.* (a) For instance $g$, take the true entry, data, paths and siblings. (C1) holds by validity, (C2) because $h_j^r=\mathsf{HT}(D_j^r)$, and (C3) because $W_j$ is a run with output 1. $\mathsf{Blk}$ is deterministic, and each template has the same public bits as in the full tree, so (C4) recomputes the true roots and then $D^i[p]$. The extractable tree, the batch argument and the outer proof are complete for every key.

(b) By Lemma 2(a), outside the stated fraction the $L$ last links, $M_Z$ and $`M_{*}`$ are good, and $`\xi^{*}`$ exists. Let $\mathcal{D}(y)$ draw each $D^i[p]$ from $`\mathcal{U}_{\ell_i}`$ and prove $\Phi$ from $`\xi^{*}`$. In a real call, fix all randomness but that of $`\mathsf{P}_Z`$, and swap the witness for $`\xi^{*}`$ by Lemma 6(a). Now $`\xi_{i,p}`$ is used only in its own cell, whose template is fixed by the call. Apply (E2) to each of the $LT$ cells.

(c) Since $S_i$ occurs only in higher payloads, Lemma 2(b) turns off $`\mathsf{ek}_L,\ldots,\mathsf{ek}_1`$ in this order, and then $`M_{*}`$ and $M_Z$.

Now take a break. Except with probability $`\varepsilon_{ci}`$, the decoder of Lemma 6(b) gives a witness of $\Phi$. It is not a $`\xi^{*}`$, since $`c^{*}`$ decrypts to 1 and $`M_{*}\xi^{*}`$ to 0. So for some $g$ we have the event $`\mathsf{Win}_g`$: $y$ is bad, $\nu$ is upheld and has index $g$, and the decoder gives a pair $(rt,\pi_B)$ that $V_B$ accepts. This event is decided from $k$ and $s_Z$, with $`\gamma^{*}`$ recomputed from the current string.

Fix $g$. Bind $`\mathsf{hk}_X`$ at $g$ and draw $`\mathsf{crs}_B`$ from $\mathsf{TGen}(g)$, at cost $\varepsilon_F+\varepsilon_i$, and let $wit=\mathsf{xt}(rt)$. If $C(g;wit)=0$, then instance $g$ of $C'$ is unsatisfiable by Lemma 5(a), which costs $`\varepsilon_{ss}`$. Otherwise, unless we hold a collision ($`\varepsilon_{cr}`$), the entries of $wit$ and $\nu$ are both $\mathsf{Tab}[g]$, and the cells of $\nu$ are those of (C4) for $i=r(y)$. If $be=0$, then (D1) to (D3) hold except with probability $\varepsilon_C$. Each of these reductions samples all other parts itself. Now Lemma 9 says that $\nu$ is not upheld. Sum over $g$.

(d) The extractor holds an accepted $\tau$ with $\mathsf{Bad}(y)$, and for each $u\in[T]$ a cell that fits $r=r(y)$, with a path to $h^r$. At first these cells are $D^r$. It decrypts them to an array $X$. If a constraint for $(k_r,y)$ fails, that gives a break. Otherwise $X$ is evidence, and both parts of the claim circuit are 1 by Lemma 7.

For a base, the extractor outputs $(y',w_0)$. Otherwise $be=0$, so $\tau'=(y',h',\pi')$ is accepted. For a record, $(\tau',\nu)$ is then a break. For a nest, $y'$ is bad, $y'\preceq y$, and constraint $u$ makes $X[u]$ sound for $(h^{\prime r(y')},r(y'))$. So the extractor starts again at a higher rank, at most $L$ times. Whichever layer the break comes from, one algorithm outputs it, so (c) is used only once. ∎

### G. The hidden counter

We want a counter whose states look like noise, which anyone can increment from any string, and whose keys have no cycle. With $\mathsf{Cp}$, a key can add a constant to the phase of its own ciphertext, but without its own secret it cannot clear the error. If we flipped a bit by adding $q/2$, the phase could drift to a rounding boundary, where errors could hold the bit at 1 forever.

**The wheel.** So we treat a phase as a *wheel*, and turn it by a little more than half. Let $32\mid q$ and $`32\beta<q`$. A *move* adds $19q/32$ and an error of size at most $\beta$. Cut the wheel into 16 arcs, with $\xi\in[q]$ on arc $\lfloor 16\xi/q\rfloor$, and give each point a *potential*.

| Arcs | 0 to 5 | 6, 7 | 8, 9 | 10 to 14 | 15 |
|-|-|-|-|-|-|
| $\mathsf{pot}(\xi)$ | 0 | 2 | 4 | 1 | 3 |

**Lemma 10 (the wheel).** (W1) A move from $\mathsf{pot}=0$ ends at $\mathsf{pot}>0$. (W2) A move that ends at $\mathsf{pot}>0$ raises $\mathsf{pot}$.

*Proof.* A move adds between $9q/16$ and $10q/16$, so the arc advances by 9 or 10 modulo 16. Arcs 0 to 5 go to arcs 9 to 15. From other arcs, the moves that avoid arcs 0 to 5 are $6\to 15$, $12\to 6$, $13\to 6,7$, $14\to 7,8$ and $15\to 8,9$, and each raises $\mathsf{pot}$. ∎

[Lean](#m-lean) proves (W1) and (W2) for every such $q$ and $\beta$ (`move_leaves_zero`, `move_raises_pot`, `moveOK_of_dvd`).

Read the wheel as the bit $[\mathsf{pot}>0]$. Whatever the errors do, a 0 turns to 1, and a 1 may stick but returns to 0 within four moves. A slow wheel might visit arcs 3, 12, 6, 15, 9, 2, with potentials 0, 1, 2, 3, 4, 0. This is why each bit takes four ranks.

**Levels.** The counter has *levels* $0,\ldots,L_0$, with a wheel at each but the last. An increment moves wheel 0, and carries to the next level whenever a wheel lands on potential 0. Levels that the carry does not reach must stay exactly as they are, or errors would build up in them, and yet they must look fresh. So each level keeps all higher ones inside a cell. Where the carry stops, that cell is encrypted again, unread. By (W2), this happens at most four times before a carry passes through and replaces it.

Each level also has a *latch*, in which to write down a preimage of $`f(u^{*})`$. A carry hands what is written up to the level where it stops.

The last level can also hold a *value* of $`n_{\mu}`$ bits. The value gains error only when the counter wraps around, and to wrap twice it would have to pass $`u^{*}`$, which inverts $f$. So a counter with a value, or *value counter*, is a ciphertext that anyone can rerandomize again and again. Sections H and J use it to carry witnesses.

**Keys.** A *counter over a secret $`\mathsf{td}_0`$* has a key for $f$, and keys $`\mathsf{a}_j`$ for the wheels, $`\mathsf{b}_j`$ for the cells, $`\mathsf{t}_j`$ for the latches and, if $`n_{\mu}>0`$, $\mathsf{v}$ for the value. They share one $(n,q)$. The $`\mathsf{b}_j`$ are used with $\mathsf{Ev}$, and the others have width 1 and are used with $\mathsf{Cp}$. Their order is

```math
\mathsf{a}_0,\ \mathsf{b}_0,\ \ldots,\ \mathsf{a}_{L_0-1},\ \mathsf{b}_{L_0-1},\ \mathsf{v},\ \mathsf{t}_0,\ \ldots,\ \mathsf{t}_{L_0}.
```

To turn the counter on, draw a uniform *secret point* $`u^{*}\ne 0`$. Each key's payload is $`\mathsf{td}_0`$ and the secrets of the earlier keys, and the $`\mathsf{t}_j`$ also get $`\mathsf{im}=f(u^{*})`$. None of these payloads holds $`u^{*}`$. By Lemma 2(b), from the last key down, the switch costs $`(3L_0+1+[n_{\mu}>0])\varepsilon_F`$, even given $`(\mathsf{td}_0,u^{*})`$.

**States.** A state is $\omega=St_0$, where $`St_j=(\zeta_j,\mathsf{la}_j,F_j)`$ for $`j<L_0`$, and $`St_{L_0}=(\mathsf{la}_{L_0},\mu)`$. The wheel $\zeta_j$ is one vector, the latch $`\mathsf{la}_j`$ is $L_0$ vectors, and the value $\mu$ is $`n_{\mu}`$ vectors. The cell $F_j$ has room for $`St_{j+1}`$ under five layers of encryption: $`\mathsf{b}_j`$ has width $`|St_{j+1}|+4c`$, so $`|F_j|=|St_{j+1}|+5c`$. A state has $`O(L_0^2+n_{\mu})c`$ bits, so (E4) supplies a modulus.

Any string of this length parses. Let $`\mathsf{pot}_j`$ be the potential of the phase of $\zeta_j$ under $`\mathsf{a}_j`$. Apply $\mathsf{Dec}$ under $`\mathsf{b}_j`$ to $F_j$ exactly $`\mathsf{pot}_j+1`$ times, and keep the first $`|St_{j+1}|`$ bits as $`St_{j+1}`$. Put $`\mathsf{pot}_{L_0}=0`$. The *count* is $`\mathsf{ctr}=\sum_{j<L_0}2^j[\mathsf{pot}_j>0]`$. When a bit sticks the count may fall back, but we will see that it never skips ahead.

- Level $j$ *holds* $u$ if $f(u)=\mathsf{im}$, and the phases of $`\mathsf{la}_j`$ under $`\mathsf{t}_j`$ are within $`(\mathsf{pot}_j+1)\beta`$ of $\frac{q}{2}$ times the bits of $u$. This margin is below $q/4$, so rounding finds $u$.
- $\mathsf{Cur}$ says that a level below $L_0$ holds a preimage, and $\mathsf{Old}$ says that level $L_0$ does. The state is *latched* if $\mathsf{Cur}$, or if $\mathsf{Old}$ and $`\mathsf{ctr}<u^{*}`$. The second case covers the stretch from a wrap until the count next reaches $`u^{*}`$.
- The state *has value* $\mathsf{m}$ if the phases of $\mu$ under $\mathsf{v}$ are within $`(1+[\mathsf{ctr}<u^{*}])\beta`$ of $\frac{q}{2}\mathsf{m}$. Then $\mathsf{m}=\mathsf{Read}(\omega)$, the rounding of these phases, which needs no $`u^{*}`$.

**The increment.** $\mathsf{Inc}$ takes candidate states, randomness, and a circuit on $`\mathsf{td}_0`$ and public bits that selects one candidate, $\omega'$. Primed fields are parsed from $\omega'$ inside the templates. The caller cannot see where the carry stops, so it computes a new version of every level, and step 3 chooses under encryption.

1. *Move the wheels.* Put $`\zeta_j=\mathsf{Cp}(\zeta'_j+(0;19q/32))`$ under $`\mathsf{a}_j`$, and $\mu=\mathsf{Cp}(\mu')$ under $\mathsf{v}$.
2. *Hand latches up.* For $j>0$, work under $`\mathsf{t}_j`$. If a level of $\omega'$ below $j$ holds a preimage, let $u$ be that of the lowest such level. Then $`\mathsf{la}_j`$ is *written* with $u$: it is $\mathsf{Cp}$ of the vectors $(0;\frac{q}{2}u_a)$, for the bits $u_a$ of $u$. Otherwise $`\mathsf{la}_j=\mathsf{Cp}(\mathsf{la}'_j)`$.
3. *Carry or stop.* For $j=L_0-1,\ldots,0$, let $\hat{p}$ be the potential of the new $\zeta_j$, and let $F_j$ be $\mathsf{Ev}$ under $`\mathsf{b}_j`$ of the following plaintext, padded or cut to the width. If $\hat{p}=0$, it is the new $`St_{j+1}`$. Otherwise it is $`\max(0,\hat{p}-\mathsf{pot}'_j-1)c`$ zeros, followed by the first $`(\mathsf{pot}'_j+1)c+|St_{j+1}|`$ bits of $`F'_j`$. By (E3) the zeros act as empty layers, which bring the total to $\hat{p}+1$.
4. *Test the count.* Under $`\mathsf{t}_0`$, parse the new $\mathsf{ctr}$ from $(\zeta_0,F_0)$. If $f(\mathsf{ctr})=\mathsf{im}$, write $`\mathsf{la}_0`$ with it. Otherwise $`\mathsf{la}_0=\mathsf{Cp}(\mathsf{la}'_0)`$.

Only the visible parts, $\zeta_0$, $F_0$ and the vectors of $`\mathsf{la}_0`$, get randomness; the other calls use $\xi=0$. Each template reads only earlier secrets, since parsing $`St'_j`$ needs just $`\mathsf{td}_0`$ and the secrets of $`\mathsf{a}_{j'},\mathsf{b}_{j'}`$ for $`j'<j`$.

To encrypt a value, let $\mathsf{Enc}(\mathsf{m})$ be $\mathsf{Inc}$ of the state with $\zeta_j=0$, $`\mathsf{la}_j=0`$, $`F_j=0^c\Vert St_{j+1}\Vert 0^{4c}`$ and $`\mu=(0;\frac{q}{2}\mathsf{m}_a)_a`$. Let $\mathcal{W}$ be the distribution on states with $`\zeta_0,\mathsf{la}_0`$ uniform and $F_0$ from $`\mathcal{U}_{\ell}`$, for $\ell$ the width of $`\mathsf{b}_0`$.

**Lemma 11 (counter).** (a) If the last links of $`\mathsf{a}_0,\mathsf{b}_0,\mathsf{t}_0`$ are good, then on any inputs, with uniform randomness, the output of $\mathsf{Inc}$ is within $(L_0+2)\eta$ of $\mathcal{W}$.

Now let the counter be on. Let $\mathsf{Inc}$, on any strings and randomness, select $\omega'$ and output $\omega$. Let $i$ be where the carry stops: the least level of $\omega$ with $`\mathsf{pot}_i>0`$, or $L_0$ if there is none.

- (b) The $St_j$ parsed from $\omega$ is the new one for $j\le i$, and is $`St'_j`$ for $j>i$. If $`i<L_0`$, then $`\mathsf{pot}_i>\mathsf{pot}'_i`$.
- (c) $\mathsf{ctr}\le\mathsf{ctr}'+1$. If $i=L_0$, then $`\mathsf{ctr}'=2^{L_0}-1\ge u^{*}`$ and $\mathsf{ctr}=0$. If $`\mathsf{ctr}=u^{*}`$, then $\mathsf{Cur}$. So if $`\mathsf{ctr}'<u^{*}`$, then $\mathsf{Cur}$ or $`\mathsf{ctr}<u^{*}`$.
- (d) If $\omega'$ is latched, so is $\omega$.
- (e) The property "latched or of value $\mathsf{m}$" passes from $\omega'$ to $\omega$, and holds for $\mathsf{Enc}(\mathsf{m})$.
- (f) Let an adversary hold all full secrets of the counter, with a view that depends on $`u^{*}`$ only through $\mathsf{im}$. It outputs a state with $\mathsf{Cur}$ or $\mathsf{Old}$ with probability at most $\varepsilon_f$.

*Proof.* (a) Apply (E2) to $\zeta_0$, then to $F_0$ given $\zeta_0$, then to $`\mathsf{la}_0`$ given both.

(b) By (E1), each new $\zeta_j$ is a move from $`\zeta'_j`$, and a new $St_j$ with $`\mathsf{pot}_j=0`$ decrypts to the new $`St_{j+1}`$. At $`i<L_0`$, (W2) gives the rise, so the plaintext has $`\mathsf{pot}_ic+|St_{i+1}|`$ bits and nothing is cut. Of the $`\mathsf{pot}_i+1`$ decryptions, the first gives this plaintext. By (E3), the next $`\mathsf{pot}_i-\mathsf{pot}'_i-1`$ strip the zeros, and the last $`\mathsf{pot}'_i+1`$ give a string that starts with $`St'_{i+1}`$.

(c) By (W1), $`\mathsf{pot}'_j>0`$ for $`j<i`$, so all bits below $i$ fall from 1 to 0. That settles $i=L_0$, and otherwise $\mathsf{ctr}-\mathsf{ctr}'\le 2^i-(2^i-1)$. A written level $j\le i$ holds its preimage, and level 0 is written if $`\mathsf{ctr}=u^{*}`$.

(d) Let a level $`j<L_0`$ of $\omega'$ hold a preimage. If $j>i$, it is unchanged. If $j=i$, it is written, or else copied with one more $\beta$ of error, which its higher potential allows. If $`j<i`$, then level $i$ is written, which gives $\mathsf{Cur}$, or $\mathsf{Old}$ with $`\mathsf{ctr}=0<u^{*}`$. If instead $\omega'$ has $\mathsf{Old}$ and $`\mathsf{ctr}'<u^{*}`$, then $`i<L_0`$, level $L_0$ is unchanged, and (c) applies.

(e) If $\omega$ is unlatched then so is $\omega'$, which therefore has value $\mathsf{m}$. If $`i<L_0`$, then $\mu$ is unchanged, and by (c) the allowed error does not fall. If $i=L_0$, the error grows from $\beta$ to $2\beta$, which $`\mathsf{ctr}=0<u^{*}`$ allows. The start state of $\mathsf{Enc}$ parses as given, by (E3), and has exact phases.

(f) The reduction gets the key of $f$ and $\mathsf{im}$, samples the rest, and rounds the latches. ∎

Given (E1) and (E3), Lean proves (b) to (d) (`Sys.odometer_facts`) and (e) (`Sys.payload`, `Sys.enc_val`), and that rounding reads a value or a latched preimage (`Sys.read_val`, `Sys.read_latch`). It also proves that each template reads only earlier secrets (`Sys.key_St`, `Sys.key_body`, `Sys.key_holds`, `Sys.key_below`, `Sys.key_b`), and that testing for $\mathsf{Cur}$ or $\mathsf{Old}$ needs no $`u^{*}`$ (`Sys.key_curold`).

**Hidden ranks.** Now take an unranked descent system. We add to the string a counter over $\mathsf{td}$ with no value, and to each statement a state, $y^{+}=(y,\omega)$.

- $\mathsf{Base}^{+}$ ignores $\omega$, and $\mathsf{Start}$ draws it from $\mathcal{W}$.
- $\mathsf{Mrg}^{+}$ also checks that $\omega$ is $\mathsf{Inc}$ from the blamed input's state $\omega_J$, with randomness that is added to $w$. $\mathsf{Step}$ draws this randomness uniformly and computes $\omega$.
- The trapdoor $\mathsf{td}^{+}$ adds the counter's secrets and $`u^{*}`$.
- $\mathsf{Bad}^{+}$ says that $y$ is bad and $\omega$ is unlatched. $J$ and $\preceq$ are unchanged, and ignore all that we added.
- Put $L=4L_0+1$. Level $`j<L_0`$ takes the ranks $4j+4,\ldots,4j+1$ in turn as its potential rises, so $P(y^{+})$ holds $4j+5-a$ for $`1\le a\le\mathsf{pot}_j`$. It also holds the spare rank $L$ if $`\mathsf{ctr}<u^{*}`$.

The counter is fixed first, so these circuits have size $\mathrm{poly}(\lambda,t_0,K,L_0)$. Compile them by Section E, with $T\ge 14L_0+8$ so that the main theorem's $\varepsilon$ covers the extra switches. Let $\mathsf{urs}^{+}$ be the counter's keys with the compiler's string. It is *binding* if the counter is on and the compiler's string is binding.

**Theorem 2 (level-free argument).** Compile an unranked descent system in this way.

- (a) Theorem 1(a) holds. For all but a fraction $(L+6)\eta$ of $\mathsf{urs}^{+}$, the output of any valid call for $y$ is within $\varepsilon_U=(LT+L_0+2)\eta+\varepsilon_W$ of a distribution $\mathcal{D}(y)$ that can be sampled given $`\xi^{*}`$.
- (b) Switching to a binding $\mathsf{urs}^{+}$ costs $`\varepsilon_{sw}=(7L_0+4)\varepsilon_F`$, even given $(\mathsf{pp},\mathsf{td},\mathsf{aux})$.
- (c) Give an adversary only $(\mathsf{pp},\mathsf{td},\mathsf{aux})$, a binding $\mathsf{urs}^{+}$ and the counter's full secrets. It gets no part of the full secret of an $`\mathsf{ek}_i`$, no $`u^{*}`$ and no answer of $`\mathsf{Ext}_1`$. The probability that it outputs a valid object with $\mathsf{Bad}(y)$ on which $`\mathsf{Ext}_1`$ does not succeed is at most $\varepsilon_2=\varepsilon_S+L\varepsilon_F+\varepsilon_f$. Here $\varepsilon_S$ has the unranked system's $\varepsilon_C$.
- (d) (*One use.*) Give an adversary $(\mathsf{pp},\mathsf{td},\mathsf{aux})$ and a uniform $\mathsf{urs}^{+}$. Let $\mathcal{E}$ be an event, decided efficiently from these and its output, that names a valid object with $\mathsf{Bad}(y)$. Put $`\varepsilon_{*}=\varepsilon_S+\varepsilon_f+(11L_0+5)\varepsilon_F`$. Then $`\Pr[\mathcal{E}]\le\Pr_{\mathrm{bind}}[\mathcal{E},\mathsf{Ext}_1\text{ succeeds}]+\varepsilon_{*}`$, where the second probability is under a binding $\mathsf{urs}^{+}$. If *no base is bad*, meaning that $\mathsf{Base}$ accepts no bad statement, then $`\Pr[\mathcal{E}]\le\varepsilon_{*}`$.

*Proof.* (a) Apply Lemma 11(a) to $\omega$, and then Theorem 1(b) given $y^{+}$. (b) Turn off the compiler's $L+2$ keys, and then the counter's $3L_0+1$.

(c) We first show that the counter adds no closure error. $P$ is nonempty, since if every $`\mathsf{pot}_j=0`$ then $`\mathsf{ctr}=0<u^{*}`$. Let $\mathsf{Mrg}^{+}=1$ and $\mathsf{Bad}^{+}$ hold, with (D1) for the unranked system. Lemma 11(d) gives (D1) for the ranked one.

If the carry stops at $`i<L_0`$, the rank is $`4i+5-\mathsf{pot}_i`$, which is not in $P(y_J^{+})$ because the potential rose (Lemma 11(b)). A higher member of $P(y_J^{+})$ comes from a lower potential at level $i$, or from an unchanged level $j>i$, or is $L$, which stays by Lemma 11(c). If $i=L_0$, the rank is $L$, and it was unused because $`\mathsf{ctr}'\ge u^{*}`$. So (D2) and (D3) hold. A reduction can sample the counter itself, so the ranked closure error is at most $\varepsilon_C$.

An unlatched output now costs $\varepsilon_S$, by Theorem 1(d). A latched one has $\mathsf{Cur}$ or $\mathsf{Old}$, and testing for that uses no $S_i$. So turn off $`\mathsf{ek}_L,\ldots,\mathsf{ek}_1`$, whose payloads hold $`u^{*}`$, and apply Lemma 11(f).

(d) Switch by (b), and then use (c). ∎

In part (c), Lean proves that the counter adds no closure error (`same_eC`). It adds up the errors in `ext_soundness_prob`, where the bound $L\varepsilon_F+\varepsilon_f$ on outputs with $\mathsf{Cur}$ or $\mathsf{Old}$ is a hypothesis.

Our extractor needs the restriction in (c). A holder of $S_1$ learns $`u^{*}`$ by (E1), and can plant a latched $\omega$ in a base object. No descendant along $J$ is then $\mathsf{Bad}^{+}$, so none has to carry evidence (`planted` is a small example in Lean).

### H. The rerandomizable argument

We can now build the scheme of Section A. Each item travels with a state of a value counter that holds its witness, and the compiler proves that the state was made and passed on correctly. The extractor just reads the states. It never uses the compiler's keys, which is why the extraction key can be exposed despite the restriction above. The simulator has no witnesses, so it puts in signatures instead.

The string has a signature key $\mathsf{vk}$, the keys of a value counter over the empty secret, and $\mathsf{urs}^{+}$. We write $u_1$ for the value counter's secret point. A value *meets* an item if it is either

- $(0,z)$, where $z$ is a witness of the item; or
- $`(1,\text{item}_0,sg)`$, where the item is a hiding of $`\text{item}_0`$, and $sg$ is a valid signature on $`\text{item}_0`$ under $\mathsf{vk}$.

A value that meets an item meets its hidings, so a hop can pass it on unread.

**The descent system.** A statement is $`y=(x,ct_1,\ldots,ct_{k_{\mathrm{max}}})`$, where $x$ has $k$ items and the $ct_i$ are states of the value counter. For $i\le k$, $\mathsf{Base}$ checks that $`ct_i=\mathsf{Enc}(\mathsf{m}_i)`$ with $`\mathsf{m}_i`$ meeting item $i$. $\mathsf{Mrg}$ checks that $\alpha$ is a map, and that $ct_i$ is $\mathsf{Inc}$ from the state of the item that $\alpha$ names. States beyond $k$ are unchecked, and callers draw them from $\mathcal{W}$.

The trapdoor is the value counter's secrets with $u_1$. A statement is bad if some $ct_i$ with $i\le k$ is neither latched nor of a value that meets item $i$. $J$ is the first bad input, or 1 if there is none, and $\preceq$ always holds.

**The scheme.** $\mathsf{Prove}$ and $\mathsf{Maul}$ are $\mathsf{Start}$ and $\mathsf{Step}$, with fresh randomness for each state. The simulator generates $(\mathsf{vk},\mathsf{sk})$, and $\mathsf{Sim}$ runs $\mathsf{Start}$ on signatures of the items. $\mathsf{XSetup}$ also turns the value counter on, and leaves $\mathsf{urs}^{+}$ uniform. The key $\mathsf{xk}$ is the value counter's full secrets, and $\mathsf{Ext}$ applies $\mathsf{Read}$.

**Theorem 3 (rerandomizable lists).** The scheme has level-free completeness, with objects of $`\mathrm{poly}(\lambda,t,K,k_{\mathrm{max}})`$ bits. For all but a fraction $(L+9)\eta$ of strings, every valid call for $x$ has output within $`\varepsilon'_U=\varepsilon_U+k_{\mathrm{max}}(L_0+2)\eta`$ of a distribution fixed by $x$. The unlinkability advantage is at most $`(L+9)\eta+2Q_0\varepsilon'_U`$, and the bound for zero knowledge adds $`(Q_0k_{\mathrm{max}}+1)\eta_s`$. The switch error is at most $(3L_0+2)\varepsilon_F$, and simulation extraction fails with probability at most $`\varepsilon_f+\varepsilon_{*}+\varepsilon_{euf}`$.

*Proof.* Completeness and size are Theorem 2(a) and Lemma 8. The states $ct_i$ have independent randomness, so Lemma 11(a) and then Theorem 2(a) give the distribution. This holds for each valid call, and for $\mathsf{Sim}$ when its signatures verify, so the errors add over adaptive queries.

By Lemma 11(e), $\varepsilon_C=0$ and no base is bad. Under $\mathsf{XSetup}$, an adversary can win in three ways. A state $ct_i$ may be latched, which has probability at most $\varepsilon_f$ by Lemma 11(f), since a uniform $\mathsf{urs}^{+}$ says nothing about $u_1$. The statement may be bad, which has probability at most $`\varepsilon_{*}`$ by Theorem 2(d), with $\mathsf{aux}=(\mathsf{sk},\mathsf{xk})$. Otherwise $\mathsf{Read}(ct_i)$ meets the winning item and is no witness. It then holds a signature on an $`\text{item}_0`$ that was never signed, which costs $`\varepsilon_{euf}`$. ∎

Here $`\varepsilon_f+\varepsilon_{*}\le\varepsilon`$, which gives parts 1 and 2 of the main theorem. Soundness under a uniform string follows for events that are decided efficiently without $\mathsf{xk}$, at an extra cost of $\eta_s+(3L_0+2)\varepsilon_F$.

Joining lists brings no asymptotic saving, since an object has a state for every item. One could as well keep a list of one-item objects and maul each separately: the distances add, and extraction applies to the first offending item.

Finally, a caller need not have true randomness.

**Lemma 12 (seeded randomness).** Let the randomness of a call be a $\mathsf{PRF}$ output under one of $n_k$ secret keys. Let its input be a nonce, with an injective encoding of the string, the circuits, a name for the software version, and the call. An efficient adversary chooses the key, nonce and call on both sides of each query, subject to one rule: a query repeats an earlier one on one side exactly when it repeats the same one on the other. Then the unlinkability advantage grows by at most $`2n_k\varepsilon_{prf}`$.

*Proof.* On each side, replace the keyed functions by random ones. New triples then get fresh randomness, and a repeat returns the earlier object on both sides. ∎

### I. Merges for trapdoor languages

Our second application is the setting of [Brakerski, Farber Brodsky, Paneth and Solomon](https://eprint.iacr.org/2026/678). For an example, take an encryption scheme whose decryption is exactly additive, and the claim that a ciphertext encrypts 0. A fresh ciphertext has its randomness as a witness. Anyone can add two such ciphertexts, and would like to merge their proofs too. The secret key decides the claim with no witness, which is just what our compiler needs.

In general, $`V_{\mathcal{L}}(\beta',x,w)`$ verifies an NP language with index $\beta'$, a trapdoor $\mathsf{td}$ decides a language $`\mathcal{L}_{\mathsf{td}}^{*}`$, and an *instance merger* $\mathsf{IM}(\beta',x_1,\ldots,x_k)$ outputs an instance or $\bot$. A map $\beta'\mapsto\mathsf{td}$ is *sound for $\mathsf{IM}$* if members of $`\mathcal{L}_{\mathsf{td}}^{*}`$ merge to a member or to $\bot$. It is *sound for $\mathcal{L}$* if every $x$ with a witness is a member.

We use their Definitions 3.3 and 3.6. The key does not depend on $\beta'$, and the prover, merger and verifier are deterministic. In the games, $\beta'$ is fixed before the key, and the adversary sees only the key.

- *Completeness.* Honest proofs are accepted. So is the merge of any accepted proofs, unless $\mathsf{IM}$ gives $\bot$.
- *Depth compactness.* A merged proof is no longer than its longest input.
- *Soundness.* If the map is sound in both senses, it is hard to get an $`x\notin\mathcal{L}_{\mathsf{td}}^{*}`$ accepted under the normal key.
- *Trapdoor hiding.* A trapdoor key, made from $\mathsf{td}$, looks like the normal key.
- *Extraction.* If the map is sound for $\mathsf{IM}$, then under the trapdoor key an accepted $`x\notin\mathcal{L}_{\mathsf{td}}^{*}`$ yields some $`x'\notin\mathcal{L}_{\mathsf{td}}^{*}`$ with a witness. The extractor is not given $\beta'$.

We cap the lengths of instances and witnesses, and cap the arity by $K$. Let $t$ bound the sizes of $`V_{\mathcal{L}}`$, $\mathsf{IM}$ and the decider. The descent system has $y=x$, $`\mathsf{Base}=V_{\mathcal{L}}`$, $`\mathsf{Bad}=[x\notin\mathcal{L}_{\mathsf{td}}^{*}]`$, and $\mathsf{Mrg}=[x=\mathsf{IM}(\beta',x_1,\ldots,x_k)\ne\bot]$ with $k$ in $w$. The index $\beta'$ sits on constant wires, $J$ is the first bad input, and $\preceq$ always holds.

**Theorem 4 (merges for trapdoor languages).** Compile this system by Theorem 2, with all randomness fixed. The result is a depth-compact mergeable argument whose key and proofs have $\mathrm{poly}(\lambda,t,K)$ bits. It has hiding error $`\varepsilon_{sw}`$, extraction error $\varepsilon_2$ and soundness error $`\varepsilon_{*}`$, with no bound on depth or on the weight by which their definition measures it. With fresh randomness, merges are also unlinkable, by Theorem 2(a).

*Proof.* Completeness holds for all randomness, and all proofs have one length. The normal key is the uniform string, and the trapdoor key is the binding one. Give $(\beta',\mathsf{td})$ as advice. Then soundness for $\mathsf{IM}$ gives $\varepsilon_C=0$, and soundness for $\mathcal{L}$ leaves no bad base, so Theorem 2 gives the errors.

The tests of $`\mathsf{Ext}_1`$ need $\beta'$, so our extractor skips them. It decrypts, outputs $(y',w_0)$ if $be=1$, and otherwise descends into the nest, at most $L$ times. Ranks and wire positions do not depend on $\beta'$, and this extractor agrees with $`\mathsf{Ext}_1`$ whenever that succeeds. ∎

The theorem gives one extraction, with the extraction key hidden, for the reason at the end of Section G. A proof is also longer than $K$ instances, a witness and the decider, so it is succinct only in the size and depth of the merge graph.

### J. The ledger

Our last application is a private ledger in which one object can vouch for a whole block. Money is held in *notes*. The chain stores a commitment to each note, and spending the note reveals a *nullifier*, by which a second spend is caught. A spend is proved against an *anchor*, a digest of the chain's state.

As in Tachyon, time is divided into *epochs*, and [a note has a different nullifier in each](../../05-sets.md). Our validators keep the nullifiers of two epochs only. For the earlier epochs of a note's life, its spender must prove that the note's nullifier did not appear. A *sync service*, which is shown nullifiers but no keys, can help with that proof.

The difficulty is size. A short object cannot carry a witness for every transaction, and a short witness cannot carry a proof for every epoch. We use one trick three times: the security proof secretly singles out one position, and only the data at that position can be extracted. The adversary cannot tell which position it is, so it cannot afford to cheat at any. The three positions are a *bucket* of transactions within an object, a block within an epoch, and an epoch within a note's life. They give the factors $R$, $H$ and $E$ in our bounds.

**Parameters.** The epochs are $0,\ldots,E$, each with 1 to $H$ blocks. An object has $R$ buckets of $c_b$ *slots*, so it covers $N=Rc_b$ transactions. A transaction has at most $n_a$ inputs and $n_a$ outputs, with values in $`[0,v_{\mathrm{max}}]`$. The numbers $E$, $H$ and $R$ are powers of two, and $E$ is polynomial.

**Notes.** We commit by $\mathsf{Com}(\mu;\xi)=A_c(\mu;\xi)$ on binary vectors, where $\xi$ has $\kappa+8\lambda$ random bits. Each of the four uses below has its own uniform matrix $A_c$. Two openings of one commitment are a collision (Lemma 1), and a fresh commitment is within $\eta$ of uniform if the columns that multiply $\xi$ form a good matrix. The constant $\mathsf{par}$ hashes the network's name and these matrices.

An address $\mathsf{pk}=\mathsf{Com}(\mathsf{ak},\mathsf{nk})$ commits to a signature key $\mathsf{ak}$ and a nullifier key $\mathsf{nk}$. A note of value $v$ has the commitment $\mathsf{cm}=\mathsf{Com}(v,\mathsf{pk})$, and gets a unique *name* $\mathsf{nid}$ when it is accepted. Its nullifier in epoch $e$ is itself a commitment, with pseudorandom $\xi$:

```math
\mathsf{nf}_e=\mathsf{Com}\big((\mathsf{cm},\mathsf{nid},e);\mathsf{PRF}(\mathsf{nk};\mathsf{par},\mathsf{cm},\mathsf{nid},e)\big).
```

In this section and the next, an *item* is the secret data behind an output or an input. An *output item* opens a $\mathsf{cm}$. A *spend item* opens both $\mathsf{cm}$ and $\mathsf{pk}$, and has a name $\mathsf{nid}$. It is a *dummy* if $\mathsf{nid}=0$, and then it must have $v=0$. Otherwise it is *real*. Its *pair at $e$* is $`(\mathsf{nf}_e,\mathsf{nf}_{e+1})`$.

**Transactions.** A transaction $a$ is a nonzero string with four parts.

- Its *label* $e_a$ is the epoch that it was made for. It can be accepted in that epoch or the next.
- Its *pairs* are a sorted, nonempty list, with one pair at $e_a$ for each input.
- Its *effects* are what the owners sign. They are a digest $\mathsf{ci}$ of the inputs, a sorted list of new commitments $\mathsf{cm}$, the value $vb_a$ that leaves the private pool (negative for a deposit), a transparent part that moves public coins and names their payee, a memo, an expiry, and a rule tag $br$.
- Its ciphertext $x_a$ encrypts its items. It serves the proof that no value is created, and under a uniform string nobody can decrypt it.

The digest is $`\mathsf{ci}=\mathsf{Hash}(n_{in},\mathsf{ci}_1,\ldots)`$, with $`\mathsf{ci}_j=\mathsf{Com}(\mathsf{cm}_j,\mathsf{nid}_j)`$ for each of the $`n_{in}`$ inputs. Put $m_a=\mathsf{Hash}(\mathsf{par},\text{effects})$. Output number $io$ gets the name $\mathsf{nid}=(1,e_a,\text{first nullifier of }a,io)$.

For the ciphertext, let $\mu$ list the items by pair position and output number, in $\ell$ bits. Take a link $M_x$ with $\ell$ rows and $q>4\ell Bm$, and put $x_a=\mathsf{Shrink}(M_x\xi+(0;\frac{q}{2}\mu))$, with radius $Bm$ in place of $B_0$. The proofs of (E1) and (E2) apply to it.

**Chain state.** All sets and trees start empty.

- $NF_e$ is the set of nullifiers accepted in epoch $e$, as a plain tree of depth $\kappa$ indexed by the nullifier.
- $er_e$ is the root of an extractable tree over the roots of the earlier sets $`NF_{e'}`$, $`e'<e`$.
- The *note tree* is a plain tree of preset depth. Its leaves are the *listed* triples $(\mathsf{cm},\mathsf{nid},e_0)$, where $e_0$ is the epoch of acceptance, followed by zeros.
- After each block of epoch $e$, the ledger computes a *block anchor* $ca=(1,\mathsf{Hash}(\text{note root},er_e))$.
- $rt_e$ is the root of an extractable tree, under a second key, over the block anchors of epoch $e$ so far. The root $`rt_{-1}`$ is all-empty.

The *anchor* after a block of epoch $e$ is $`an=(e,rt_{e-1},rt_e)`$. It spans two epochs, as a transaction's life does.

**Range systems.** We split the claim that a note went unspent over a range of epochs in two. The sync service proves that certain nullifiers were absent, and the spender proves that certain nullifiers are the note's. Each adds up its nullifiers into a short digest $dn$, and the two digests must agree.

The digest keeps the nullifier of one hidden epoch $`e^{*}`$ and drops the rest. Take a link $M_d$ with $\kappa$ rows, payload $`e^{*}`$ and $q>4E\beta_0$. The term for epoch $e$ is

```math
\mathsf{tm}(e,\mathsf{nf})=\mathsf{Sel}([e=e^{*}];(0;\tfrac{q}{2}\mathsf{nf}),0).
```

A range $[e_1,e_2)$ has length $len=e_2-e_1$, and it *covers* if it contains $`e^{*}`$. All circuits test $`0\le e_1<e_2\le E`$ on the ranges that they use. A *join* takes statements with adjacent ranges, adds their $dn$, and requires their other fields to be equal. We compile two systems by Theorem 2, each with its own string.

- The *service system* has statements $y=(e_1,e_2,dn,er)$. A base has $len=1$ and $dn=\mathsf{tm}(e_1,\mathsf{nf})$, where $er$ opens at $e_1$ to a root, and that root opens at $\mathsf{nf}$ to "absent". A hop is a join, or it extends $er$ at some $f'\ge e_2-1$ and changes nothing else.
- The *digest system* has statements $y=(e_1,e_2,dn,\mathsf{nk},\mathsf{cm},\mathsf{nid})$, which the prover keeps to itself. A base has $len=1$ and $`dn=\mathsf{tm}(e_1,\mathsf{nf}_{e_1})`$. A hop is a join.

**Local validity.** The predicate $\mathsf{Loc}(a,w)$ checks a transaction against a block anchor that its witness $w$ supplies. It requires the following.

1. The outputs open, all values are in range, each dummy has $v=0$, and inputs minus outputs is $vb_a$ over the integers.
2. The $`\mathsf{ci}_j`$ hash to $\mathsf{ci}$, and the inputs match the $`\mathsf{ci}_j`$ and the pair positions one to one.
3. Each input opens its $\mathsf{cm}$, $\mathsf{pk}$ and $`\mathsf{ci}_j`$, gives its pair at $e_a$, and has a signature on $(m_a,\mathsf{cm},\mathsf{nid})$ under its $\mathsf{ak}$.
4. The ciphertext $x_a$ is formed from these items.
5. The witness has a block index $h_0\in[H]$ and a block anchor $ca=(1,\mathsf{Hash}(nr,er))$.
6. Each real input has a path from some $(\mathsf{cm},\mathsf{nid},e_0)$ to the note root $nr$. If $`e_0<e_a`$, it also has valid service and digest objects for $[e_0,e_a)$, with one $dn$, this $er$ and its own $(\mathsf{nk},\mathsf{cm},\mathsf{nid})$.

**The object system.** A third system makes the objects that are passed around. It has $K=2$, and is also compiled by Theorem 2. A statement is either *loose*, $(a,an,ev)$, about one transaction, or *placed*, $(\rho,an,ev)$, about an array of $R$ buckets. Each slot of a bucket is zero or a transaction, and $\rho$ is the array's extractable root under a third key.

The field $ev$ has room for the witnesses of just one bucket, the one at which that key is bound. It consists of $c_b$ states $`ev_1,\ldots,ev_{c_b}`$ of a value counter with $`n_{\mu}=|w|`$. The counter is taken over the secret of the top link of $\rho$'s key. So $\mathsf{Inc}$ can read the bucket $\mathsf{xt}(\rho)$ under encryption, and a stranger keeps the right witnesses without knowing which they are.

There is one base rule and there are three kinds of hop, in which primes mark the input. States that a rule does not name are free, and callers draw them from $\mathcal{W}$. Every state gets its own randomness.

- *Base.* The statement is loose, $\mathsf{Loc}(a,w)$ holds, $`0\le e_a\in\{e-1,e\}`$, the root $`rt_{e_a}`$ opens at $h_0$ to $ca$, and $ev_1=\mathsf{Enc}(w)$.
- *Place.* A loose statement becomes placed, with the same $an$. The array has $a$ in slot 1 of a bucket of the caller's choice and zeros elsewhere, $\rho$ is its root, and $`ev_1=\mathsf{Inc}(ev'_1)`$.
- *Lift.* The statement keeps its kind and its $a$ or $\rho$, and each $`ev_i=\mathsf{Inc}(ev'_i)`$. Either $e=e'$, the anchor's first root is kept, and its second equals or extends the old second. Or $e=e'+1\le E$ over the integers, and the first root equals or extends the old second. A lift that keeps $an$ is a rerandomization.
- *Merge.* All three statements are placed, with equal $an$. A batch proof under a string $\mathsf{crs}'$ shows, for each bucket index, that $\rho,\rho_1,\rho_2$ open there to buckets $`\mathcal{S},\mathcal{S}_1,\mathcal{S}_2`$, and that each nonzero slot of $\mathcal{S}$ equals a slot of $`\mathcal{S}_1`$ or $`\mathcal{S}_2`$. The state $ev_i$ is $\mathsf{Inc}$ from the state of the first slot of $\mathsf{xt}(\rho_1),\mathsf{xt}(\rho_2)$ that equals slot $i$ of $\mathsf{xt}(\rho)$, or from that of the very first slot if none does.

Cutting needs no rule of its own: merge an object with itself, and keep any subset.

**Acceptance.** A placed object is submitted with its sorted buckets. In epoch $\hat{e}$ the ledger accepts it if the following hold.

1. The object is valid, $\rho$ is the root of the buckets, and $`an=(e,rt_{e-1},rt_e)`$ was computed after an earlier block.
2. Every $a$ has $`0\le e_a\in\{e-1,e\}`$ and $`\hat{e}\in\{e_a,e_a+1\}`$, is unexpired, and has the ledger's tag, $`br=br^{*}`$.
3. The transparent part of every $a$ moves exactly $vb_a$, and its inputs sign $m_a$ and are consumed.
4. No nullifier repeats within the object, or occurs in the *window* $`NF_{\hat{e}-1}\cup NF_{\hat{e}}`$.

All of the object's nullifiers then join $`NF_{\hat{e}}`$, and its outputs are listed. Validators keep the frontiers of the trees, two nullifier sets and at most $2H$ anchors.

The tag $`br^{*}`$ names the rules. It is a branch identifier, with the length and $\mathsf{Hash}$ of a description of $`E,H,R,c_b,n_a,v_{\mathrm{max}}`$, the epoch schedule, the whole string, and all circuits and acceptance rules. Circuits read $br$ only as a field of $a$, so none depends on $`br^{*}`$. The tag is a constant of the ledger and need not be sent.

**Theorem 5 (completeness and size).** The following hold for every string. Honest bases are valid. An object at a ledger anchor lifts to any later one. Any $N$ loose objects at one anchor can be placed and merged into one. Placed objects at one anchor merge to any bucket-wise subset of their union that fits. If memo lengths and the depth of the note tree are $\mathrm{poly}(\lambda)$, then objects have $`\mathrm{poly}(\lambda,c_b,n_a,\log(RHEv_{\mathrm{max}}))`$ bits beside the buckets.

*Proof.* Use Theorem 2(a) and the completeness of trees and batch proofs. A later root extends an earlier one at the last old leaf (Lemma 5), and we cross one epoch per lift. To merge $N$ loose objects, place $c_b$ in each bucket. For the size, fix in turn the range systems, $|w|$, the value counter and the object system, and apply Lemma 8. ∎

### K. Ledger security

We prove supply integrity (no value is created), spend authority (only approved spends pass) and privacy. The adversary sees the string and submits objects to the ledger in any order. The first two theorems rest on Lemma 15, which reads a correct witness for any transaction in one chosen bucket.

Call a real spend item *true at $e$* if some $(\mathsf{cm},\mathsf{nid},e_0)$ is listed with $e_0\le e$, and $`\mathsf{nf}_{e'}\notin NF_{e'}`$ for $`e_0\le e'<e`$. By the time a label $e$ is accepted, those epochs are closed.

A second spend is either rejected or untrue. Say that the first is accepted in epoch 5, so that $`\mathsf{nf}_5`$ joins $NF_5$. A later spend with label 4 or 5 shows $`\mathsf{nf}_5`$ again while it is still in the window. With label 6 or more, the item is no longer true.

**Lemma 13 (window).** (a) Each $\mathsf{nid}$ is listed at most once. (b) Let two accepted pair positions hold pairs of one item listed at $e_0$, with labels $e_1,e_2\ge e_0$, and let the second be accepted no earlier than the first. Then the item is not true at $e_2$.

*Proof.* (a) Equal names from two acceptances have the same label and first nullifier. The epochs of acceptance then differ by at most 1, so the later one is rejected.

(b) Let the epochs of acceptance be $i_1\le i_2$. The first pair contains $`\mathsf{nf}_{i_1}`$, which joins $`NF_{i_1}`$, and $i_1\ge e_0$. If $i_1\ge e_2$, then $e_2\le i_1\le i_2\le e_2+1$. So the second pair also contains $`\mathsf{nf}_{i_1}`$, which repeats in the object or the window. Hence $`i_1<e_2`$, and the item is not true. ∎

**Switching groups on.** All parts of the string are independent and uniform. Our proofs turn on four groups of them, as needed.

| Group | What is turned on | What can then be read |
|-|-|-|
| Bucket, at $`t^{*}`$ | The key of $\rho$, bound at $`t^{*}`$; $\mathsf{crs}'$ from $`\mathsf{TGen}(t^{*})`$, with no secret kept; the value counter | The witnesses of bucket $`t^{*}`$ |
| Anchor, at $`h^{*}`$ | The key of $rt$, bound at $`h^{*}`$ | The anchor of block $`h^{*}`$ in an epoch |
| Range, at $`e^{*}`$ | The key of $er$, bound at $`e^{*}`$; $M_d$ | The root of $`NF_{e^{*}}`$, and a digest's nullifier for $`e^{*}`$ |
| Items | $M_x$ | The items of every transaction |

If an efficient event does not read a group's secrets, switching that group changes its probability by at most $sw=(3L_0+3)\varepsilon_F+\varepsilon_i$. To *split* an event on a position is to bound it separately for each value of the position, and add. Our unit of error is

```math
\varepsilon_L=\varepsilon_{*}+\varepsilon_f+sw+\varepsilon_{cr},
```

with $`\varepsilon_{*}`$ taken as the largest over the three systems. The next lemma gives $`\varepsilon_C\le\varepsilon_{ss}`$, and Section G takes $T\ge 14L_0+8$. So $\varepsilon_L$ is at most the $\varepsilon$ of the main theorem, with $T$ the largest of the three systems' values.

**What is bad.** We now complete the three descent systems. In the object and digest systems, a statement is bad if it is not good, $J$ is the first bad input, and $\preceq$ always holds.

For the object system, let the bucket group be on. The trapdoor holds that group's secrets and the value counter's secret point. It also holds $`h^{*}`$ and the anchor group's secret if that group is on, and $`h^{*}=\bot`$ otherwise. A placed statement is good if, for each nonzero slot $i$ of $\mathsf{xt}(\rho)$, holding $a$, the state $ev_i$ is latched or has a value $w$ such that:

- $\mathsf{Loc}(a,w)$ holds and $e_a\le e$;
- if $`h_0=h^{*}`$ and $e_a\ge e-1$, then $`ca=\mathsf{xt}(rt_{e_a})`$.

A loose statement is good if the same holds for $i=1$ and the $a$ that it shows.

For the digest system, let the range group be on. A statement is good if $\mathrm{ph}(dn)$ is within $`len\,\beta_0`$ of $`\frac{q}{2}\mathsf{nf}_{e^{*}}`$ when it covers, and of 0 when it does not.

For the service system, again with the range group on, we want something different: to extract the base at epoch $`e^{*}`$, with its proof of absence. The compiler finds bad bases, so we simply declare every covering statement bad, honest or not. A statement that does not cover is bad if $\mathrm{ph}(dn)$ is not within $`len\,\beta_0`$ of 0. Put $y'\preceq y$ if $y'$ does not cover, or if both cover, with equal $\mathsf{xt}(er)$ and with phases of $dn$ within $(len-len')\beta_0$. At a join, $J$ is a bad input that does not cover if there is one, otherwise an input that covers, and otherwise 1. At an extension, $J=1$.

**Lemma 14 (closure).** (a) In the object system, no base is bad and $`\varepsilon_C\le\varepsilon_{ss}`$. (b) In the digest system, no base is bad and $\varepsilon_C=0$. (c) In the service system, $\preceq$ is reflexive and transitive, $\varepsilon_C=0$, and every bad base covers.

*Proof.* (a) By Lemma 11(e), each state is latched or has the value put into it. A base is good by Lemma 5(a). After Place, $\mathsf{xt}(\rho)$ is the true bucket $`t^{*}`$, which is zero or has $a$ in slot 1.

At a lift, $ca$ is nonzero, so by Lemma 5(b) an extended root still has $\mathsf{xt}$ equal to $ca$. When $e$ rises, the condition for label $e'$ moves to the first root, it lapses for lower labels, and no label is $e$.

At a merge, if instance $`t^{*}`$ of the batch is satisfiable, then its buckets are the three values of $\mathsf{xt}$. So each nonzero slot takes the state of an equal slot, under the same $an$. Otherwise an unsatisfiable instance was accepted, which costs $`\varepsilon_{ss}`$.

(b) Bases are good by Lemma 3. At a join, at most one input covers, and the errors add.

(c) Transitivity adds the bounds. Take a bad join. If it has a bad input that does not cover, we are done. Otherwise $y$ covers, since the errors of two good inputs would add up to a good $y$. So one input covers, and the other moves the phase by at most its own $`len\,\beta_0`$. At an extension, a covering $y$ has $`e^{*}\le e_2-1\le f'`$, so Lemma 5(b) keeps $\mathsf{xt}(er)$. A base that does not cover is good by Lemma 3. ∎

**Lemma 15 (reading a witness).** Let the bucket group be on at $`t^{*}`$, let $M_x$ be off, or on with its secret public, and let all else be uniform. For each accepted $a$ in slot $i$ of bucket $`t^{*}`$, put $w=\mathsf{Read}(ev_i)$. Some such $w$ fails $\mathsf{Loc}$ with probability at most $`\varepsilon_{*}+\varepsilon_f`$. Let $\mathcal{F}$ be the event that some such $w$ fails $\mathsf{Loc}$ or has a real input that is not true at $e_a$. Then $\mathcal{F}$ has probability at most $\Delta=(H+2E+1)\varepsilon_L$.

*Proof.* By Lemma 5(a), $\mathsf{xt}(\rho)$ is the bucket that was shown. Every event below concerns the first offending transaction, and is decided from the bucket group's secrets and the chain, recomputed under the current string. When we apply Theorem 2(d), $\mathsf{aux}$ holds all other secrets and signing keys. There are four cases.

1. *The witness fails $\mathsf{Loc}$.* Then the state is latched, which costs $\varepsilon_f$ by Lemma 11(f), or the object is bad for $`h^{*}=\bot`$, which costs $`\varepsilon_{*}`$ by Theorem 2(d).
2. *The block anchor is wrong:* $ca$ is not the ledger's leaf $h_0$ under $`rt_{e_a}`$. Split on $`h_0=h^{*}`$ and switch the anchor group on. Then $`\mathsf{xt}(rt_{e_a})`$ is that leaf, so again the state is latched or the object is bad. This costs $H\varepsilon_L$.
3. *The block anchor is right, but opens wrongly:* $(nr,er)$ is not the ledger's, or the leaf of a real input is not listed. Unused leaves have $\mathsf{nid}=0$, so this is a collision. Cases 1 and 3 together cost $\varepsilon_L$.
4. *A note was already spent.* Now the leaf of each real input is listed, with $e_0\le e_a$. So the first untrue input has a least $`e^{*}\in[e_0,e_a)`$ with $`\mathsf{nf}_{e^{*}}\in NF_{e^{*}}`$.

In case 4, split on $`e^{*}`$ and switch the range group on. The input's digest object is bad with probability at most $`\varepsilon_{*}`$, so suppose that it is good. Its service object covers, and is therefore bad. By Theorem 2(d), at a further cost of $`\varepsilon_{*}`$, $`\mathsf{Ext}_1`$ gives a covering base, with a nullifier $\mathsf{nf}$ and a root $er_0$. Here $\mathsf{xt}(er_0)=\mathsf{xt}(er)$, which is the true root of $`NF_{e^{*}}`$.

The two objects share $dn$. Its phase is within $`E\beta_0<q/4`$ of both $\frac{q}{2}\mathsf{nf}$ and $`\frac{q}{2}\mathsf{nf}_{e^{*}}`$, so $`\mathsf{nf}=\mathsf{nf}_{e^{*}}`$. The base thus opens the true root to "absent" at a nullifier that is present, which is a collision. This costs $2\varepsilon_L$ for each $`e^{*}`$. ∎

**The supply game.** The adversary tries to end up with more than it deposited, counting both its withdrawals and the unspent notes that it can open. So at the end it may present a set $Un$ of real spend items, of total value $v(Un)$. They must have values in range, listed triples $(\mathsf{cm},\mathsf{nid},e_0)$ and distinct names, and none may have an accepted pair at a label $\ge e_0$. The adversary wins if $\sum_avb_a+v(Un)\ge 1$, where the sum is over all accepted $a$.

**Theorem 6 (supply integrity).** The adversary wins with probability at most $R(H+2E+3)\varepsilon_L$.

Lemma 15 sees one bucket at a time, while the balance is a sum over the whole chain. This is what $x_a$ is for: it lets the reduction audit every transaction and name one that is at fault.

*Proof.* Switch $M_x$ on and decrypt every $x_a$. Call $a$ *faulty* if an item is malformed or out of range, an output item does not open its $\mathsf{cm}$, a spend item does not open its $\mathsf{cm}$ and $\mathsf{pk}$ or does not give the pair at its position, a real one is not true at $e_a$, or inputs minus outputs is not $vb_a$.

Suppose that no transaction is faulty and no collision is in hand. Map each real spend and each member of $Un$ to the output with its name, which is unique by Lemma 13(a). Items with one $\mathsf{cm}$ agree, so the map preserves values. Two spends of one name contradict Lemma 13(b), and a spend cannot share a name with a member of $Un$. So the map is injective, and the adversary's sum is at most 0.

Hence, at cost $\varepsilon_L$, a win names a first faulty $a$. Split on its bucket and switch the bucket group on there. Outside $\mathcal{F}$, the items of $w$ are not faulty, and they are the decryption of $x_a$, a contradiction. The total is $\varepsilon_L+R(sw+\Delta)$. ∎

**The authority game.** There are $n_u$ honest signing keys. The adversary knows every $\mathsf{ak}$, $\mathsf{nk}$ and opening, as a hired prover would. A signer is given effects, the list hashed in their $\mathsf{ci}$, a spend item with its own $\mathsf{ak}$, and an opening of one $`\mathsf{ci}_j`$ to that item's $(\mathsf{cm},\mathsf{nid})$. It computes $m=\mathsf{Hash}(\mathsf{par},\text{effects})$ and signs $(m,\mathsf{cm},\mathsf{nid})$, which *approves* the effects for the item.

We want two things. A note is spent only as approved, and approved effects do spend the note.

**Theorem 7 (spend authority).**

- (a) The probability is at most $`R(\varepsilon_L+n_u\varepsilon_{euf})`$ that the adversary names an item with an honest $\mathsf{ak}$, and an accepted $a$ that lists one of the item's nullifiers, with effects not approved for its $(\mathsf{cm},\mathsf{nid})$.
- (b) The probability is at most $R(H+2E+2)\varepsilon_L$ that an accepted $a$ with effects approved for a real item lacks that item's pair at $e_a$, or that two acceptances have effects approved for one real $(\mathsf{cm},\mathsf{nid})$.

*Proof.* (a) Split on the bucket of $a$, switch the bucket group on, and get a witness of $\mathsf{Loc}$ from Lemma 15. Barring a collision, the input behind that nullifier has this $(\mathsf{cm},\mathsf{nid})$, and hence this $\mathsf{ak}$, and only an approval of these effects could have signed its triple. So its signature is a forgery under one of $n_u$ keys.

(b) Either the adversary's view shows a collision or, by Lemma 13(b), it names an accepted $a$ approved for an item whose pair is missing or which is untrue at $e_a$. Split on its bucket and switch. Outside $\mathcal{F}$ and collisions, $w$ has the signer's list, so input $j$ is that item, its pair is present and it is true. The total is $R(\varepsilon_L+\Delta)$. ∎

By part (b), a retry that shares a real input with the first attempt cannot pay twice. This is why the effects include $\mathsf{ci}$. Say that a wallet approves a payment from notes $`\{n_1,n_2\}`$, and then a retry from $`\{n_1,n_3\}`$, counting on $n_1$ to stop both from being accepted. Without $\mathsf{ci}$, a prover who is also the payee could swap a note of its own for $n_1$ in one of them, and collect twice.

Approvals are also tied to one set of rules. Signers may approve effects with any tag, so Theorem 7(a) covers an approval made for another rule set with the same $\mathsf{par}$, hash key and encoding of effects. It is not accepted here unless the two tags are equal, which is a collision. Without the tag, a holder of $\mathsf{nk}$ and the openings could re-prove the spend under the other rules. The tag adds no term to Theorems 5 to 8, since our reductions recompute acceptance under the current string.

A signature does not bind the label, the pairs or $x_a$. So a holder of $\mathsf{nk}$ and the openings can [re-prove an approved payment without a new signature](../../goals.md#r7), at any label before its expiry. The names of its outputs are therefore fixed only at acceptance.

**The privacy game.** We show that honest parties reveal only the following:

- of a transaction, its numbers of inputs and outputs, its label, its public effects, any outputs that are opened to the adversary, and whether its effects are reused;
- of an object, its anchor, its buckets, and whether it is loose or placed;
- which of the nullifiers shown come from the same tuple (key, $\mathsf{cm},\mathsf{nid},e$);
- whether a wallet refuses to pay.

In the *real* game, an efficient adversary runs the chain and commands honest parties, who hold secret keys and use fresh randomness. It refers to a note by its $\mathsf{nid}$, together with either an honest output or an opening to an honest address. There are four commands.

- $\mathsf{Addr}$ returns a new $\mathsf{pk}$ for a key.
- $\mathsf{Sync}$ shows $`\mathsf{nf}_e`$ of a note. The sync service needs no secret, so the adversary plays that role itself.
- $\mathsf{Pay}$ names inputs (notes, or dummies under fresh keys), outputs $(v,\mathsf{pk})$, which outputs to open, the other effects, a label, a ledger anchor and $h_0$. It may instead reuse the inputs and effects of an earlier payment, and then opens the same outputs. It may supply service objects, at a ledger $er$, for ranges whose nullifiers were all shown, and the wallet proves the other epochs from the chain. The wallet returns a loose object and the openings, or refuses if the witness that it builds fails $\mathsf{Base}$.
- $\mathsf{Relay}$ runs any valid hop of the object system.

The *ideal* game answers from the leak alone. It plants the object system's $`c^{*}`$, that is, it draws $`c^{*}`$ with a known $`\xi^{*}`$, and it draws objects from $\mathcal{W}$ and $\mathcal{D}$. Each $\mathsf{pk}$, $`\mathsf{ci}_j`$ and unopened $\mathsf{cm}$ is a uniform string, and $x_a$ is drawn from $`\mathcal{U}_{\ell}`$. The nullifier of a tuple (key, $\mathsf{cm},\mathsf{nid},e$) is drawn uniformly when first shown, and counts as absent before that. Refusal is decided by a list of tests. The label must be one of the anchor's two epochs, the anchor must include block $h_0$ of that epoch, and each real input must be listed by the end of that block. The other tests are the ranges of values, balance, absence, and the public checks on supplied objects (validity, range, root and $dn$).

**Theorem 8 (privacy).** Let there be $Q_0$ honest objects, $n_u$ keys including those of dummies, and $n_f$ accepted nullifiers, and let $n_s$ strings $`\mathsf{pk},\mathsf{cm},\mathsf{ci}_j,\mathsf{nf},x_a`$ be made or tested. Under a uniform string, the advantage in telling the real game from the ideal one is at most

```math
Q_0(\varepsilon_U+c_b(L_0+2)\eta)+(L+14+n_s)\eta+n_u\varepsilon_{prf}+n_sn_f2^{-\kappa}.
```

*Proof.* By Lemma 2(a), take the $L+13$ matrices that we use for masking to be good, and plant $`c^{*}`$. Completeness holds for every string and signatures are perfectly correct, so a real wallet refuses exactly when one of the listed tests fails on the real strings.

Replace the honest objects one at a time, by Lemma 11(a) and Theorem 2(a). No witness is now needed. Next replace each $x_a$, then each $`\mathsf{ci}_j`$ and unopened $\mathsf{cm}$, and then each $\mathsf{pk}$, in order of use. By its turn, each one's randomness is used nowhere else.

Each $\mathsf{nk}$ now only keys the PRF. Replace that by a random function, so that distinct tuples have independent randomness and their nullifiers become uniform. A nullifier that has not been shown is independent of the view until it hits an accepted one, which has probability at most $n_f2^{-\kappa}$. ∎

### L. Comparison, sizes and limits

**Comparison.** Two related constructions in these notes each do something that this one does not.

- [Self-incriminating recursion](../recursion/self-incriminating-recursion.md) assumes circular security, and covers maps that compute on hidden witnesses. For maps that copy, hide or drop items, Theorem 3 removes that assumption from parts 1 to 3 of its main theorem, and adds simulation extraction. Theorem 4 removes it from part 4, but only for adversaries without the extraction key.
- Theorem A1 of [proof-carrying data from LWE](../recursion/lwe-proof-carrying-data.md) uses another ranked compiler, and extracts one faulty step even against adversaries who hold the extraction key.

The size in Theorem 3 is polynomial in the relation's size $t$. Delegation removes most of this, by the argument of Corollary 1 of self-incriminating recursion. Let $|id|\le n_z$, and take a scheme with Property (P) of that page for the program that evaluates $\mathcal{R}$. Add its string to ours, extend each witness by a delegation proof that stays hidden, and check that proof in place of $\mathcal{R}$. Our maps only copy witnesses, so an object then has $`\mathrm{poly}(\lambda,n_z,\log t,K,k_{\mathrm{max}})`$ bits, and extraction adds the scheme's soundness error $\varepsilon_P$. The scheme built in Section H of that page encrypts no secret key, and the noise in its trees is polynomial, so LWE at a polynomial modulus suffices for it.

**Sizes.** [A script](../../code/systems/ranked-records-ledger/sizes.py) estimates lower bounds on our sizes, and they are loose. We pick lattice dimensions by the rough rule $\log_2^2(q/\sigma)\le 4n\log_2q\log_2\delta_0$, where $\delta_0$ is the root Hermite factor at BKZ block size 624, the figure for LWE in ML-DSA-65. We ignore what the reductions lose. We also take $L_0=2\lambda$, which needs an exponentially hard $f$, whereas the function of Lemma 1 has about 60,000 input bits.

Nesting makes the first key wide, $\ell_1\ge(L-1)c$, and decryption has a branching program of length $4^{d_0}\ge(nQ)^2$. The condition $q>4\ell B_0$ then needs a modulus of 204 bits at $\lambda=128$, and 210 at $\lambda=256$. Even a one-row link spends $c^2$ bits on each bit of its payload, and the payloads hold whole secret keys. The link that supplies a template's inputs reads those keys, so its bits are wires of $\Phi$. The outer proof squares the number of wires, and its verifier must fit in the array, so $T\ge N_Z^2$.

| Estimated lower bound on | $\lambda=128$ | $\lambda=256$ |
|-|-|-|
| Bits in a single one-row link from each $`\mathsf{ek}_i`$, in total | $2^{114}$ | $2^{118}$ |
| $T$ for lists | $2^{230}$ | $2^{237}$ |
| Bits in a list's object | $2^{272}$ | $2^{281}$ |
| The same, if the outer proof had linear size | $2^{156}$ | $2^{161}$ |
| $T$ for the ledger, and so bits in its object | $2^{1255}$ | $2^{1294}$ |

The ledger pays again because it compiles on top of compiled systems. Its witness has room for two objects per input, and the value counter that carries it has keys $`\mathsf{b}_j`$ of width $\ell\ge|w|c$. With one input per transaction, that width needs a modulus of 1,288 or 1,326 bits. For the table's last row we count as wires just one matrix, of over $(\ell Q)^2$ bits, from the last link of each of these $L_0$ keys.

The table leaves out that an array also holds the outer proof itself, at least $\lambda N_Z^2$ commitments of over $2^{14}$ bits each. That raises $T$ for lists to at least $2^{252}$ and $2^{260}$.

So neither value of $\lambda$ gives a usable instance. At both, one hop takes more than $2^{\lambda}$ steps, so the computational bounds are vacuous. The statistical term $LT\eta$ is at least $2^{6}$ and $2^{-241}$ for lists, and exceeds 1 for the ledger. Shrinking it would take more than our $8\lambda$ spare columns per matrix, which the table does not count.

The transactions themselves are far smaller. By the same rule, $\kappa$ bits come to 3.9 kB at $\lambda=128$, and 4.3 kB at $\lambda=256$. A transaction with two inputs and two outputs sends $x_a$ and seven such strings: four nullifiers, two commitments and $\mathsf{ci}$. That makes 86 or 93 kB in all, with no memo and with $\mathsf{ak}$ and $\mathsf{nk}$ counted as $2\lambda$ bits each.

The rule undersizes these instances. The [primal attack](../../conventions.md#the-two-formulas) needs block size only about 510 on the LWE instance behind the commitments, and 565 on $M_x$. Sized for that attack at block size 624, a transaction takes about 98 or 106 kB. At $\lambda=256$ and block size 863, the figure for ML-DSA-87, it takes about 144 kB.

**Loss.** At $R=H=2^{12}$, the factor in Theorem 6 costs 24.6 bits for $E=2^{10}$, and 33.0 bits for $E=2^{20}$. This comes on top of the factor $T$ inside $\varepsilon_L$, and the reductions replay the whole history.

**Limits of the compiler.** "Any depth" means any polynomial depth. By (D2) and (D3), $`\sum_{r\in P}2^r`$ rises at each unlatched hop, so every chain latches within $2^L$ hops (`Sys.unlatched_bound` in Lean).

The string has to be uniform. Whoever plants $`c^{*}`$ can forge, and in the ledger whoever plants $M_x$ can read the $\mathsf{nk}$ of every spender. Our theorems do not cover a string that is expanded from a seed by a hash.

For lists, a party needs to keep at most a PRF key. With seeded randomness, a second copy of that party at worst repeats an object, and unlinkability is computational (Lemma 12). An item's mask, its set of hidden positions, is public and could tell objects apart, so an application must fix one mask for all the objects that it releases. Rebuilding lost witnesses is also left to the application.

**Limits of the ledger.** Even asymptotically, the ledger has some costs and leaks of its own.

- *Buckets.* A merge proves $R$ instances. Two placed objects can clash, by overfilling a bucket between them, and the choice of buckets can show who did the placing.
- *Work.* Validators evaluate extractable roots for $\rho$, $rt$ and $er$, and build the note and nullifier trees. The prover takes two steps of the digest system for each epoch of a note's age, so the sync service spares it only the nullifier sets.
- *Timing.* Signing comes before proving, and fixes $vb_a$. A transaction is accepted only in epochs $e_a$ and $e_a+1$, so there is no use in lifting it further.
- *Dummies.* A payment whose inputs are all dummies can be mined again until it expires, unless its transparent inputs prevent that.
- *Restoring.* In our ledger, a restored wallet that syncs a spent note shows the sync service an accepted nullifier, which identifies the spend.
- *Forks.* Our nullifiers depend on $\mathsf{par}$ and not on the rule tag, so that they survive upgrades. In return, a note made before a fork shows equal $`\mathsf{nf}_e`$ on both branches, and epoch numbers must never be redefined under one $\mathsf{par}$.

The privacy game does not model the delivery of openings, payments with several payers, or hired provers. Nor does it let an honest key leak, since the ideal game draws addresses, nullifiers and unopened commitments with no opening to hand over. We leave open simulation extraction for the ledger, whether spending requires $\mathsf{nk}$, and security across an upgrade or between rule sets that differ in $\mathsf{par}$, hash key or encoding.

### M. Lean

[The Lean files](../../lean/systems/ranked-records-ledger/) contain proofs of the deterministic cores of Theorems 1 and 2. On the compiler side, this covers Lemmas 7 and 9, the completeness of Theorem 1(a), the extractor of Theorem 1(d) and the union bounds of Theorem 1(c) and (d). On the counter side, it covers Lemma 10, parts (b)–(e) of Lemma 11, the ordering of the keys, conditions (D2) and (D3), and the closure step and union bound of Theorem 2(c).

Inside the files the primitives are ideal. The files assume properties (E1) and (E3), the completeness of the tools, the lengths of ciphertexts and all error terms. They also assume extraction from the batch argument, instead of Lemma 5, and the bound on states with $\mathsf{Cur}$ or $\mathsf{Old}$. Consequently the union bounds only identify the events that the reductions must bound. Two definitions count their rounds, with the page's own limits: the extractor descends at most $L$ times, and array $i$ opens at most $i$ stages (Section E.3). Lean proves that these limits suffice. On a valid object with a bad statement, the extractor ends with a base witness or a break (`ext_ok`). For a merge under the hypotheses of Lemma 9, the array at the output's rank meets its constraints after that many stages (`con_out`, by the induction `stages`). On a witness for a merge, with the true table and a bad blamed input, a case occurs within the stages of every array (`out_stops`). Once a result is returned, higher limits leave it unchanged (`ext_more`, `unroll_more`).

Only small models are shown to meet the hypotheses. The compiler's table and (E1) hold for any ranked descent system in a model with symbolic ciphertexts and three wires, each of which carries a complete word. A root in this model is an entire array, and its verifier accepts any proof with a tag attached. The tools that Theorem 1(a) assumes exist in such a model and in another with 16 one-bit wires and one-bit roots. The counter instance uses two levels, with $q=128$. Dropping (D2) or (D3) breaks Lemma 9, and dropping $32\mid q$ breaks Lemma 10, as counterexamples demonstrate. Everything else, including Lemma 8, the reductions, privacy and the three applications, is proved on paper.

### N. Related work

**Ingredients.** We owe most to [Brakerski, Farber Brodsky, Paneth and Solomon](https://eprint.iacr.org/2026/678), from whom we take the choice of the first bad input, the binary counter and the definitions of Section I. Hashing an encrypted array and proving it gate by gate is due to [Jin, Kalai, Lombardi and Vaikuntanathan](https://doi.org/10.1145/3618260.3649770), and was extended by [Jin, Kalai, Lombardi and Mathialagan](https://eprint.iacr.org/2024/2015). The tournament of complaints is a predicate-extractable hash, as introduced by [Brakerski et al.](https://eprint.iacr.org/2023/1050) and developed by [Nassar, Waters and Wu](https://eprint.iacr.org/2023/1967) and by [Yang, Yu and Susilo](https://eprint.iacr.org/2026/1756). Nesting at rate 1 follows [Devadas, Goyal, Kalai and Vaikuntanathan](https://eprint.iacr.org/2022/1236), and [Paneth and Pass](https://eprint.iacr.org/2023/1394) also build recursion on rate-1 batch arguments. Our simulation trapdoor takes the statistical form of [Fischlin and Rohrbach](https://eprint.iacr.org/2020/1204).

The layers of our counter have relatives in the Onion ORAM of [Devadas et al.](https://eprint.iacr.org/2015/005) and the nested updatable encryption of [Boneh, Eskandarian, Kim and Shih](https://eprint.iacr.org/2020/222). [Çakan, Goyal and Yamakawa](https://eprint.iacr.org/2024/1822) rerandomize ciphertexts without a key cycle, at a subexponential ratio of modulus to noise.

**Merging at depth.** Brakerski, Farber Brodsky, Paneth and Solomon (their Theorem 3.4) and [Paneth and Pass](https://eprint.iacr.org/2026/662) merge proofs from LWE, at a size that grows with depth. [Afshar et al.](https://eprint.iacr.org/2024/1806) (their Section 5) evaluate any circuit on any valid proofs, unlinkably, from LWE with no key cycle and no bound on depth. Their unlinkability is computational, their statement is the composed circuit, and each evaluation adds $\mathrm{poly}(\lambda)$ bits.

Obfuscation gives merges that do not grow (Theorem 3.5 of Brakerski, Farber Brodsky, Paneth and Solomon), incrementally verifiable computation for NP ([Datta et al.](https://eprint.iacr.org/2025/1546)), succinct arguments for trapdoor languages ([Dujmovic, Hsieh, Jain and Quach](https://eprint.iacr.org/2026/1636)) and homomorphic signatures of any depth ([Gay and Ursu](https://eprint.iacr.org/2023/1818)). [Chakraborty et al.](https://eprint.iacr.org/2025/311) build malleable proofs from SNARKs, at any depth and with the depth hidden. Like us, they replace a public counter by an unlinkable one that anyone can advance without knowing the count. Theirs serves to end recursive extraction, and rests on a new assumption, adversarial one-way functions, with a candidate proved in the random-oracle model.

**The ledger.** Notes, nullifiers and anchors follow the Zerocash of [Ben-Sasson et al.](https://eprint.iacr.org/2014/349), and Zcash's Sapling and Orchard. Epoch nullifiers shown in pairs follow Tachyon ([Bowe and Miers](https://eprint.iacr.org/2025/2031)). Our cut is the subset mutation of [Goyal](https://eprint.iacr.org/2024/737), and Theorem 6 follows [Kosba et al.](https://eprint.iacr.org/2015/1093) in encrypting the witness. Among ledgers whose merged transactions grow linearly, balance is proved by [Fuchsbauer, Orrù and Seurin](https://eprint.iacr.org/2018/1039) for Mimblewimble, and by [Engelmann, Kerber, Kohlweiss and Volkhov](https://eprint.iacr.org/2022/1002) for Zswap.
