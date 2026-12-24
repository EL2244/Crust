# Self-incriminating recursion: proofs that merge at any depth, from circular LWE

In [Tachyon](../../01-tachyon.md), the proposed next protocol for Zcash, a proof passes from hand to hand. Recursion over elliptic curves lets strangers, who share no secret with the prover, merge and unmerge proofs. They can also *rerandomize* them, so that [a released proof cannot be linked](../../goals.md#r18) to the proofs it was made from. Can lattices do such a job, however many hands a proof passes through, without a random oracle or an assumed extractor?

This page builds a lattice argument whose proofs anyone can transform and merge, with sizes and security bounds that do not depend on the depth. The results are statistically unlinkable, and the reduction extracts a witness by decrypting. The idea is to make a forgery carry the evidence against itself. Every proof travels with an encrypted array, which has room for the record of one forged layer. An accepted proof with a wrong witness either is such a forged layer or carries the record of one.

We assume a circular form of LWE, and use three tools that are built from LWE. This is a feasibility result: at LWE dimension 1,023, the parameters that our correctness proof needs already make a proof with its array longer than $2^{148}$ bits (Section L).

## The idea

The usual way to merge proofs is to prove that one has seen accepted proofs. Soundness alone does little for this statement, because accepted proofs of false statements may well exist, and only be hard to find. So the reduction has to extract the inner proof, then the one inside that, and so on down to the layer that was forged. This takes an extractor for a succinct argument, which [is usually assumed](../../07-recursion.md), and its cost grows with the number of layers.

We extract by decryption instead. Call a proof with all that it carries an *object*. Call one merge or transformation a *hop*, and the objects that go into it its *children*. An object carries its witness under homomorphic encryption, and a hop computes the new encrypted witness from those of its children. In real use nobody can decrypt, since the public key is a uniform string with no secret behind it. The reduction swaps in a public key whose secret it knows. Under that key, an object is *good* if its ciphertext decrypts to a witness for its statement, and otherwise *bad*. We want to show that nobody can find a bad object that is accepted.

A hop can prove that it computed its ciphertext correctly, so that a bad result implies a bad child. That only moves the question down a layer. The hop could encrypt its children too, for the reduction to inspect, but they would contain their own children, and objects would grow at every hop. The way out is that the reduction wants only one layer of the history, and only a small part of that.

**A promise that refers to itself.** Give each object an encrypted array of $T$ bits, and let its proof make this promise:

> Either this object is good, or its array holds a record of someone breaking this same promise.

A *record* lists the values on all the wires of a circuit that checks the evidence of a broken promise, and accepts. This form keeps the evidence short. An array that is not a record is wrong at some wire, and at most three of its bits show it. The proof refers to the array only through a hash root. So the evidence consists of an accepted proof, its bad encrypted witness, and openings of three positions of its array. We call this a *one-layer break*. It leaves out the rest of the array, so the circuit that checks it grows only polynomially in $\log T$. For a large enough polynomial $T$, the wires of that circuit fit in $T$ bits.

**Keeping the promise.** An honest hop can keep the promise whatever accepted children it is given. If they are all good, so is the result. Otherwise the hop takes the first bad child and looks at its array. If the array is a record, the hop copies it. If not, that child has broken the promise, and the hop writes the record of this break. The hop does all this under encryption, and never learns which case applied. It decrypts its children homomorphically, using an encryption of the secret key under itself, which is why our assumption is circular.

Suppose that a forger has made an accepted object $o_0$ with a wrong witness and an array of encrypted zeros, and that honest parties then rerandomize it again and again. The wrong witness is passed along, so all of these objects are bad.

| Object | Made by | Its array decrypts to | The promise is |
|-|-|-|-|
| $o_0$ | the forger | zeros, which are not a record | broken |
| $o_1$ | a hop on $o_0$ | the record of $o_0$, newly written | kept |
| $o_2$ | a hop on $o_1$ | the record of $o_0$, copied | kept |
| $o_3$ | a hop on $o_2$ | the record of $o_0$, copied again | kept |

Now hand the reduction any accepted bad object, however it was made. It decrypts the array. If the array is a record, the reduction reads a one-layer break out of it. If not, the object itself supplies one. There is no history to walk, and so no induction on depth.

**Why a break is hard to find.** The hop proves its work by a *batch argument*, one short proof of many small statements, here one for each wire. When a child is bad, the statement for a wire forces the new array to be right at that wire. A break shows a wire at which it is wrong. So either the hash root has been opened in two ways, or the batch proof has vouched for a false statement. LWE gives hashes that bind a few hidden positions, and batch arguments that are sound at one hidden index. The reduction guesses the wire and aims both at it. It loses a factor $T$, once.

**Why hops are unlinkable.** A hop adds a fresh encryption of zero to every ciphertext that it publishes. Under a uniform public key, such an encryption is statistically close to uniform, and wipes out whatever it is added to. The batch proof and what it says about the children stay hidden inside a witness-indistinguishable *outer proof*.

## The result

The scheme works for any relation with *witness-preserving maps*. Such a map turns up to $K$ statements into one, and comes with a circuit that turns their witnesses into a witness for the result. Dropping an item from a list of proved facts is an example. An object is *valid* if the verifier accepts it.

**Main theorem.** Fix a relation circuit $R$ with $n_w$-bit witnesses and witness-preserving maps of arity $K$, all of size at most $t$. Take the LWE dimension $n$ and modulus $q$ of Section B.1 and the tools of Section B.2, and let $\eta=q^{-(n+1)/2}$. For every large enough security parameter $\lambda$ there is an argument with a uniform reference string and $T=\mathrm{poly}(\lambda,t,K)$, whose objects have about $T(n+1)\log_2q$ bits, and for which the following hold.

1. *Completeness.* Valid inputs always give valid outputs.
2. *Unlinkability.* For all but a $3\eta$ fraction of strings, the output on valid inputs, however those were made, is within statistical distance $(T+n_w+2LN^2)\eta$ of a distribution fixed by the string and the output's statement. Here $L$ and $N$ are polynomial, and the prover's randomness is uniform.
3. *Extraction.* There is a second setup, which comes with a decryption key and is told from the uniform one with advantage at most $`2\varepsilon_{cs}+2\eta`$. Under it, an adversary outputs a valid object that does not decrypt to a witness with probability at most $`\varepsilon_S=\varepsilon_{ci}+T(\varepsilon_h+\varepsilon_i+\varepsilon_{ss})`$. The number and pattern of hops enter only through the adversary's size.
4. *Trapdoor languages.* The same construction gives mergeable arguments for languages that a trapdoor decides, with the merge arity and all lengths bounded at setup. Here $t$ bounds the circuits that verify witnesses, merge instances and decide the language, and all proofs have one size, polynomial in $\lambda$, $t$ and $K$. Universal trapdoor extraction, defined in Section I, has error $\varepsilon_S$. The definition of a mergeable argument asks for deterministic algorithms, and with its randomness fixed our scheme is not hiding. With fresh randomness it is unlinkable, as in part 2.

Here $`\varepsilon_{cs}`$ is the advantage against circular LWE. The other errors belong to the three tools, which we take as given in the forms of Section B.2: a correlation-intractable hash ($`\varepsilon_{ci}`$), a somewhere-binding hash ($\varepsilon_h$) and a batch argument ($\varepsilon_i$ and $`\varepsilon_{ss}`$). The four parts are Theorems 1 to 4.

Part 4 is in the setting of the closest work, by [Brakerski, Farber Brodsky, Paneth and Solomon](https://eprint.iacr.org/2026/678), who also choose a bad input under encryption. From obfuscation they get proofs of size $\mathrm{poly}(\lambda)$. From plain LWE, their proofs for general merges grow linearly with the depth. Ours do not grow with the depth, but unlike theirs they grow with the circuit that decides the language.

What we extract is the one witness that an object carries, never the tree of proofs behind it, so an object is always longer than its witness. Joining lists of facts makes the witness grow, so the setup has to cap their length, and every object is sized for the cap. For independent facts, concatenating one-item objects also gives parts 1 to 3, with no cap but with sizes and distances that add up (Proposition 3). Only part 4, and maps that fold several witnesses into one of the same length, merge at a fixed size with no cap. We have not shown that Tachyon's own steps fit the scheme, as witness-preserving maps or as a trapdoor language.

The two setups also have a price. Under the uniform string, we get soundness for statements fixed in advance, and in games whose outcome can be decided efficiently without the decryption key. The scheme is zero knowledge, but its simulator needs a different string from the extractor's. So a reduction cannot extract while it simulates proofs, and we do not get simulation extractability (Section G). Finally, the string has to come from public randomness, since whoever chooses it can plant a secret that forges or decrypts, without being detected (Section K).

## A. Definitions and games

Circuits use NAND gates of fan-in two, and adversaries are non-uniform circuits. Two distributions are *within* $\varepsilon$ if their statistical distance is at most $\varepsilon$. We write $`[T]=\{0,\ldots,T-1\}`$, and $[E]$ for the bit that is 1 when the event $E$ holds.

**Relation and maps.** $R(x,w)$ is a circuit with $`x\in\{0,1\}^{n_x}`$ and $`w\in\{0,1\}^{n_w}`$. Fix an arity $K$. A family of maps is a pair of circuits, one for statements and one for witnesses:

```math
F_x(x_1,\ldots,x_K,\alpha)\in\{0,1\}^{n_x}\cup\{\bot\},\qquad F_w(x_1,\ldots,x_K,w_1,\ldots,w_K,\alpha)\in\{0,1\}^{n_w}.
```

The input $\alpha$ names the map, the number of active inputs and any new witness bits. The family is *witness-preserving* if $R(F_x,F_w)=1$ whenever $F_x\ne\bot$ and $R(x_j,w_j)=1$ for all $j$. A caller with fewer than $K$ inputs fills the other slots with copies of the first. Let $t$ bound the sizes of $R$, $F_x$ and $F_w$. The three circuits are fixed before the reference string is drawn, a condition that Corollary 2 removes.

**The list relation.** Our main example is a list of facts, each of which shows some of its bits and hides the rest. Fix a circuit $R_0(id,z)$ with $`z\in\{0,1\}^{n_z}`$, and a capacity $`k_{\mathrm{max}}`$. A statement is a list of $`k\le k_{\mathrm{max}}`$ items $`(id_i,\mathcal{M}_i,\bar{z}_i)`$, padded to a fixed length. The mask $`\mathcal{M}_i`$ is the set of hidden positions, and $`\bar{z}_i`$ holds the bits at the other positions. A witness is $(z_1,\ldots,z_k)$, padded. $R$ accepts if, for every $i\le k$, $z_i$ agrees with $`\bar{z}_i`$ outside $`\mathcal{M}_i`$ and $R_0(id_i,z_i)=1$.

Since $R$ is a conjunction of conditions on single items, these four maps preserve witnesses.

- *Rerandomize* keeps all items and witnesses.
- *Hide* enlarges some $`\mathcal{M}_i`$, erases those bits of $`\bar{z}_i`$ and keeps the witness. It only removes conditions.
- *Project* drops items and their witnesses.
- *AND* concatenates the active lists and witnesses, and returns $\bot$ above $`k_{\mathrm{max}}`$ items.

The order of the items would show how they were merged. So each map ends by sorting them by $`(id_i,\mathcal{M}_i,\bar{z}_i)`$, with ties in input order. The statements and $\alpha$ determine this permutation, and $F_w$ applies it to the witnesses. An application accepts only sorted statements, on which rerandomizing is the identity.

**Syntax.** A rerandomizable argument has a reference string $\mathsf{urs}$, which we call *the string*, and three algorithms. $\mathsf{Prove}(x,w)\to o$ makes a fresh object, $\mathsf{Maul}(o_1,\ldots,o_K,\alpha)\to o$ makes a hop, and the deterministic $\mathsf{Check}(o)$ verifies. Each object $o$ contains its statement $x(o)$, and is valid if $\mathsf{Check}(o)=1$. A *valid call for $x$* is either $\mathsf{Prove}(x,w)$ with $R(x,w)=1$, or $\mathsf{Maul}$ on valid objects with $F_x(x(o_1),\ldots,x(o_K),\alpha)=x\ne\bot$. Nothing is assumed about how those objects were made, so they may be forged, or crafted to be recognized later.

**Completeness.** For every $\mathsf{urs}$ and all randomness, a valid call for $x$ returns a valid object with statement $x$. All objects have one size, and none carries a count of its hops.

**Unlinkability game.** Draw $\mathsf{urs}$ uniformly, and a bit $b_0$. An unbounded adversary sees $\mathsf{urs}$ and makes $Q$ adaptive queries. Each query is a pair of valid calls for one statement, and is answered with the output of call number $b_0$. The advantage is the statistical distance between the adversary's views for the two bits.

**Zero-knowledge game.** A simulator outputs $`(\mathsf{urs},\rho^{*})`$ and answers each valid call for $x$ from $`(\mathsf{urs},\rho^{*},x)`$ alone. The advantage is the distance between this view and the real one. These two games are statistical forms of derivation privacy and strong derivation privacy, as defined by [Chase, Kohlweiss, Lysyanskaya and Meiklejohn](https://eprint.iacr.org/2012/012) (Definitions 2.4 and 2.5).

**Dual-mode knowledge soundness.** An object that hides its witness statistically has nothing in it to decrypt, so extraction uses a second setup. An algorithm $\mathsf{XSetup}$ outputs a string with an extraction key, $(\mathsf{urs},\mathsf{xk})$, and the extractor $\mathsf{Ext}(\mathsf{xk},o)$ is deterministic. The *switch error* $`\varepsilon_{sw}`$ is the advantage in telling this $\mathsf{urs}$ from uniform. The *extraction error* is the probability that an adversary given both $\mathsf{urs}$ and $\mathsf{xk}$ outputs a valid $o$ with $R(x(o),\mathsf{Ext}(\mathsf{xk},o))=0$. The game does not mention hops. The adversary may run $\mathsf{Prove}$ and $\mathsf{Maul}$ for itself in any pattern, cycles of statements included, as often as its size allows.

## B. Assumptions and tools

### B.1 Circular LWE

We encrypt with the homomorphic scheme of [Gentry, Sahai and Waters](https://eprint.iacr.org/2013/340). The assumption is that its public key looks uniform, even together with encryptions of the bits of its own secret key.

Let $q=2^a$, $m=3(n+1)a$ and $B=\sigma\sqrt{\lambda}$, where $\sigma$ is the width of the noise. Let $`G=I_{n+1}\otimes(1,2,\ldots,2^{3a-1})\in\mathbb{Z}_q^{(n+1)\times m}`$ be the gadget matrix, and let $G^{-1}$ be binary decomposition, so that $GG^{-1}(X)=X$. Let $\iota$ be the last unit vector of $`\mathbb{Z}_q^{n+1}`$.

Draw $`\bar{A}\in\mathbb{Z}_q^{n\times m}`$ uniformly. Draw $r\in\mathbb{Z}^n$ and $e\in\mathbb{Z}^m$ from the discrete Gaussian of width $\sigma$, truncated at $B$ (a larger sample is replaced by 0). The secret key is $s=(r,-1)$. The public key $A$ is $\bar{A}$ with the extra row $r^{\top}\bar{A}+e^{\top}$, so $s^{\top}A=-e^{\top}$. Let $\mathrm{bits}(s)$ list the $a$-bit binary forms of the entries of $s$ modulo $q$. Draw a uniform binary matrix $Y_S$ with $m$ rows and $(n+1)am$ columns, and encrypt the key as

```math
S=AY_S-\mathrm{bits}(s)\otimes G.
```

**Assumption.** $(A,S)$ is indistinguishable from uniform. We write $`\varepsilon_{cs}`$ for the advantage.

This is the circular small-secret LWE assumption of [Hsieh, Lin and Luo](https://eprint.iacr.org/2023/1716) (Assumption 1) with its extra samples dropped. In their notation it is $`\mathsf{csLWE}_{n,m,0,q,\sigma,0}`$, the case $m'=0$, which every instance with $m'>0$ implies. We use the parameters of their Section 2.4: $n$ is a fixed polynomial in $\lambda$, $\log_2q$ is an integer polynomial in $n$, and $q/(\sigma\sqrt{n})=\Omega(2^{n^{\theta}})$ for a constant $`0<\theta<1`$. Like them, we make the assumption for some fixed $(n,q,\sigma)$ in this range, which excludes a polynomial modulus. We do not reduce it to LWE without circular security.

Our proofs use the ratio $q/\sigma$ only through the noise condition of Section C. So all our results also hold with the assumption made at a quasi-polynomial ratio $2^{c\log^2\lambda}$, for a large enough constant $c$. Hsieh, Lin and Luo note this option and decline it, since it would leave their correctness error and security bound only quasi-polynomially small, whereas our decryption stays exact (Lemma 1).

### B.2 Tools from LWE

We take three tools as given, each in the form stated here. Their constructions rest on LWE, as stated by [Choudhuri, Jain and Jin](https://eprint.iacr.org/2021/808) (Definition 1) and by [Peikert and Shiehian](https://eprint.iacr.org/2019/158) (Section 5).

**(HT) Somewhere-binding hash.** A short root cannot determine a whole array, but it can determine a few positions, chosen in secret when the key is made. This idea is due to [Hubáček and Wichs](https://eprint.iacr.org/2014/669). We use it in the form of a somewhere extractable commitment, as Choudhuri, Jain and Jin do.

Fix a depth $\delta$, let $T=2^{\delta}$, and fix a length $\ell$. We take a commitment to $T\ell$ bits, with extraction sets of $3\ell$ bits and with its randomness fixed to zero. For an array of $T$ strings of $\ell$ bits, $\mathsf{HT}$ is its commitment under the key $\mathsf{hk}$, called the *root*. A root *opens at $p$ to $c$* with a path if the $\ell$ bit openings of position $p$ are accepted. Keys, roots, paths and the verifier have size $\mathrm{poly}(\lambda,\ell,\delta)$, and true openings are accepted for every key.

A key is *binding at* $P\subseteq[T]$ if no root opens at a position of $P$ to two different strings. For $|P|\le 3$ the trapdoor generator outputs a key that is binding at $P$. This is extraction correctness on the bits of those positions, with the set padded to $3\ell$ bits. We write $\varepsilon_h$ for the advantage in telling such a key from a uniform one.

**(BA) Batch argument.** An index batch argument, as built by Choudhuri, Jain and Jin, proves that the circuit $C(g;\cdot)$ is satisfiable for all $g\in[T]$, with a proof that grows only polynomially in $\log T$. Its soundness is for one index, which is hidden in its reference string $`\mathsf{crs}_B`$. We use the form in Definition 11 of [the page on fault extraction](fault-extracting-pcd.md).

The string, the proof and the verifier $`V_B(\mathsf{crs}_B,C,\pi_B)`$ have size $\mathrm{poly}(\lambda,|C|,\delta)$, and the prover takes time $\mathrm{poly}(\lambda,|C|,T)$. A generator $\mathsf{TGen}(g)$ makes a string aimed at an index $g$ that is chosen first, and $\varepsilon_i$ is the advantage in telling it from a uniform $`\mathsf{crs}_B`$. Under $\mathsf{TGen}(g)$, let $`\varepsilon_{ss}`$ be the probability that an adversary makes $V_B$ accept a circuit $C$, chosen after the string, for which $C(g;\cdot)$ is unsatisfiable.

We need the string to be uniform, and completeness to hold for every string. Our [direct batch argument from LWE](../short-proofs/coinless-lwe-batching.md) has both properties.

**Lemma (uniform batch argument).** Take the scheme of Theorem 1 of [the direct batch argument](../short-proofs/coinless-lwe-batching.md), for an index language with $l=\delta\ge 1$ and $k=2^{\delta}$, with dimensions and noise bound polynomial in $\lambda$ and $\delta$, and with all moduli powers of 2. It is an instance of (BA) whose string is uniform, whose prover is deterministic and which is complete for every string. With hats on the symbols of that theorem,

```math
\varepsilon_i\le\hat{\varepsilon}_U,\qquad\varepsilon_{ss}\le\hat{L}(\hat{t}\,\hat{\varepsilon}_H+2^{-\lambda})+2^{-\lambda}+\hat{\delta}_c.
```

Here $`\hat{\varepsilon}_U`$ and $`\hat{\varepsilon}_H`$ are LWE advantages, in the sense of Section A of that page, at moduli polynomial in $\lambda$ and $\delta$. The factors $\hat{L}$ and $\hat{t}$ are the logarithm of its modulus and the number of rows in its hash key, and $`\hat{\delta}_c`$ is the probability that its noise samples hold no coprime pair.

*Proof.* That scheme takes $C$ as a list of NAND gates. With an index bit $g_1$, the gates $\mathrm{NAND}(g_1,\mathrm{NAND}(g_1,g_1))$ and $\mathrm{NAND}(1,1)$ supply the constants, and two more gates make the output wire a gate. So the list has $O(|C|+\delta)$ wires and gates.

The scheme's string is uniform bits, its completeness means acceptance for every string, and its prover draws no randomness. Part (a) of the theorem gives completeness, the times, and the lengths, to which we pad proofs. For an index language the verifier runs in time $\mathrm{poly}(\lambda,|C|,\delta)$ on the string, the gate list and the proof. So it has a circuit of such a size whose wiring depends only on the lengths.

Index hiding there compares $\mathsf{TGen}(g)$ with the uniform string for $g$ fixed first, which is our $\varepsilon_i$. In its extraction game the circuit is chosen after the string, and if $C(g;\cdot)$ is unsatisfiable the extractor can return no witness. So $`\varepsilon_{ss}`$ is at most the extraction error of part (b). ∎

**(CI) Correlation-intractable hash.** A hash $H$ is correlation intractable for a function $f$ if it is hard to find an input on which the two agree. This makes Fiat–Shamir sound without an oracle, when $f$ computes the one challenge on which a prover could cheat. Peikert and Shiehian build such hashes from LWE.

We take $H$ to be total, with pseudorandom keys $k_H$, and correlation intractable for circuits $f$ of a preset polynomial size, which also bounds the depth. The output length of $H$ and $f$ is a polynomial $L=L(\lambda)\ge\lambda$, fixed first and independently of that size. The key length and evaluation time are polynomial in $\lambda$ and the size. Let $`\varepsilon_{ci}`$ be the probability that an adversary that knows $f$, given a uniform $k_H$, finds $\Gamma$ with $H(\Gamma)=f(\Gamma)$. This event is efficiently decidable, so $`\varepsilon_{ci}`$ is at most the key's pseudorandomness error plus the intractability error under the generator's keys.

One may instead draw $`\mathsf{crs}_B`$ and $k_H$ from the generators of the cited schemes. Every proof below then stands, with "uniform" and "every string" read over the outputs of those generators in those two parts of the string.

**Quantum attackers.** Every reduction on this page, like those for our direct batch argument, runs the adversary once and handles only its classical output. The bounds therefore hold against quantum adversaries when the errors in them are taken against such adversaries. The cited papers state their own theorems for classical ones.

## C. Cells and key-dependent evaluation

A hop computes on ciphertexts that a forger may have chosen, so we can assume nothing about their noise. We arrange that every string of the right length is a ciphertext with a definite plaintext, and that evaluation is exact on all of them. The method is to bootstrap at every gate: treat the input ciphertexts as public constants, and decrypt them homomorphically with the encrypted key. The noise of the result then has a bound that does not depend on those inputs.

A *cell* is a vector $`c\in\mathcal{C}=\mathbb{Z}_q^{n+1}`$, and it holds one bit. Since $q=2^a$, cells are exactly the strings of $(n+1)a$ bits. Define $\mathsf{Dec}(s,c)=1$ if $\langle s,c\rangle\bmod q\in[q/4,3q/4)$, and 0 otherwise. This one total function is used wherever a cell is read, and it acts cell by cell on tuples. A fresh encryption of a bit $\mu$ is $\mu\frac{q}{2}\iota+A\rho$, for uniform $`\rho\in\{0,1\}^m`$.

Section I also computes with a further secret $`\mathsf{td}\in\{0,1\}^{\ell_t}`$, fixed independently of $s$; everywhere else $\ell_t=0$. It is encrypted as $S'=AY'-\mathsf{td}\otimes G$, with $Y'$ uniform binary. The evaluation key is $\mathsf{ek}=(A,S,S')$, and the *key string* is $\kappa=(\mathrm{bits}(s),\mathsf{td})$. We call a pair $(\mathsf{ek},\kappa)$ of this form *keyed*. Let $S_i$ be the $m$ columns of $(S,S')$ that belong to the bit $\kappa_i$.

**Matrix evaluation.** Shallow circuits on $\kappa$ are evaluated on matrices. Represent a constant $x$ by $-xG$, key bit $i$ by $S_i$, and a NAND gate by $X_1,X_2\mapsto-G-X_1G^{-1}(-X_2)$. Let $u_0=G^{-1}(\frac{q}{2}\iota)$. This unit vector picks the column of a matrix that serves as a cell.

**Evaluation.** A *template* $\psi(\kappa;z)$ is a fixed circuit, of any depth, on the key string and public bits $z$. Its evaluation $`\mathsf{Ev}[\psi](z)`$ assigns a cell to each wire.

- A public or constant bit $x$ gets $x\frac{q}{2}\iota$.
- Key bit $i$ gets $S_iu_0$.
- A gate whose inputs have cells $c_1,c_2$ gets $Xu_0$. Here $X$ is the matrix evaluation of a fixed circuit for $s\mapsto\mathrm{NAND}(\mathsf{Dec}(s,c_1),\mathsf{Dec}(s,c_2))$, with the bits of $c_1,c_2$ as constants.

The output is the tuple of cells on the output wires. $\mathsf{Ev}[\psi]$ is a deterministic circuit in $(\mathsf{ek},z)$, of size $`|\psi|\,\mathrm{poly}(\lambda)`$, and it is defined for every $\mathsf{ek}$, keyed or not. To compute on a child's cells, a hop puts them among the public bits and lets the template decrypt them.

Only the fixed circuit for one gate lets noise grow. Let $d_0$ be its depth. An inner product modulo $2^a$ is a sum of $(n+1)a$ numbers of $a$ bits, each a constant times a key bit. Carry-save addition and one carry-lookahead addition give $d_0=O(\log(na))$. We need the noise condition

```math
Bm(m+1)^{d_0}+Bm<q/4.
```

The left side is $`\sigma\,2^{O(\log^2\lambda)}`$ and $q/\sigma=\Omega(2^{n^{\theta}})$, so the condition holds for all large $\lambda$, and we assume it from now on. The parameters $n,q,\sigma$ depend only on $\lambda$.

**Lemma 1 (exact decryption).** Let $(\mathsf{ek},\kappa)$ be keyed. For every template $\psi$, every $z$, every output bit $i$, every bit $\mu$ and every $`\rho\in\{0,1\}^m`$,

```math
\mathsf{Dec}(s,\mathsf{Ev}[\psi](z)_i+A\rho)=\psi(\kappa;z)_i\qquad\text{and}\qquad\mathsf{Dec}(s,\mu\tfrac{q}{2}\iota+A\rho)=\mu.
```

*Proof.* Say that $X$ encodes $x$ with norm $\varrho$ if $X=AY-xG$ for an integer matrix $Y$ whose columns have $\ell_1$-norm at most $\varrho$. Constants have norm 0, and the $S_i$ have norm $m$. If $X_j=AY_j-x_jG$, then

```math
X_1G^{-1}(-X_2)=AY_1G^{-1}(-X_2)+x_1X_2=A\,(Y_1G^{-1}(-X_2)+x_1Y_2)-x_1x_2G.
```

So on inputs of norm $\varrho$, the gate's output encodes $1-x_1x_2$ with norm $(m+1)\varrho$. After depth $d_0$ the norm is at most $\varrho_1=m(m+1)^{d_0}$. Then $Xu_0=AYu_0-x\frac{q}{2}\iota$ and $\langle s,Xu_0\rangle=x\frac{q}{2}-e^{\top}Yu_0$, with $|e^{\top}Yu_0|\le B\varrho_1$. Also $\langle s,x\frac{q}{2}\iota\rangle=x\frac{q}{2}$ modulo $q$.

By induction on the gates of $\psi$, the inner product of $s$ with each wire's cell is within $`B\varrho_1<q/4`$ of $\frac{q}{2}$ times the wire's value: the input cells of a gate decrypt to the right values, and the fixed circuit computes their NAND. Adding $A\rho$ adds $-e^{\top}\rho$, of size at most $Bm$. The total error is below $q/4$, so $\mathsf{Dec}$ returns the value. ∎

[A script](../../code/recursion/self-incriminating-recursion/signs.py) tests these signs on one gate, at a toy size.

So under a keyed pair, adding $A\rho$ to an evaluated cell leaves its bit alone. When $A$ is uniform, the same addition erases the cell, by the leftover hash lemma. Call a matrix $`A\in\mathbb{Z}_q^{(n+1)\times m}`$ *good* if $A\rho$, for uniform $`\rho\in\{0,1\}^m`$, is within $\eta=q^{-(n+1)/2}$ of uniform on $\mathcal{C}$.

**Lemma 2 (masking).** A uniform $A$ is good except with probability $\eta$. For good $A$, all but an $\eta$ fraction of $\mathcal{C}$ has the form $A\rho$ with $\rho$ binary.

*Proof.* For binary $\rho\ne\rho'$, the vector $\rho-\rho'$ has an entry $\pm 1$, so $A(\rho-\rho')$ is uniform. The collision probability $p_A$ of $A\rho$ thus has mean at most $2^{-m}+|\mathcal{C}|^{-1}$. By Cauchy–Schwarz, the distance from uniform is at most $\frac{1}{2}\sqrt{|\mathcal{C}|p_A-1}$. By Jensen's inequality, its mean is at most $\frac{1}{2}\sqrt{|\mathcal{C}|2^{-m}}=\frac{1}{2}q^{-(n+1)}=\eta^2/2$. Markov's inequality gives the first part. For the second, the uniform mass outside the support of $A\rho$ is at most the distance. ∎

## D. The outer proof

The outer proof is the only proof that an object shows. It has to hide its witness statistically under a uniform key, and give it up under a key with a secret. It does not have to be succinct, since the batch argument will already have made its statement small.

We follow [Canetti, Lombardi and Wichs](https://eprint.iacr.org/2018/1248) (Section 5), who apply Fiat–Shamir to the Hamiltonicity protocol of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010). The prover commits to a random cycle. On one challenge it shows that this is a cycle, and on the other that it lies inside a relabeled copy of the graph. The commitments are cells.

Fix the size of a circuit $\Phi$. The standard reduction maps $\Phi$ to a directed graph $`\mathcal{G}_{\Phi}`$ without loops on $N=\mathrm{poly}(|\Phi|)$ nodes, where $N$ depends only on the size. It maps satisfying inputs to Hamiltonian cycles and back, in polynomial time, and the second map inverts the first. The key is $(A_Z,k_H)$, with $`A_Z\in\mathbb{Z}_q^{(n+1)\times m}`$. The protocol is repeated $L$ times, once for each output bit of $H$.

**Prover** $`\mathsf{P}_Z(\Phi;wit)`$. Let $\mathcal{W}$ be the cycle for the witness $wit$.

1. For $i=1,\ldots,L$, draw a permutation $\varphi_i$ of the nodes, and let $M_i$ be the adjacency matrix of $\varphi_i(\mathcal{W})$.
2. Commit to each entry as $\Gamma_i[j,k]=A_Z\rho+M_i[j,k]\frac{q}{2}\iota$, with its own uniform binary $\rho$, which serves as its opening.
3. Compute the challenge $\epsilon=H(\Gamma_1,\ldots,\Gamma_L)$.
4. If $\epsilon_i=0$, the answer $\zeta_i^0$ is $M_i$ with all its openings. If $\epsilon_i=1$, the answer $\zeta_i^1$ is $\varphi_i$ with the openings of the entries $(\varphi_i(j),\varphi_i(k))$ for which $(j,k)$ is not an edge. Answers are padded with zeros to one length.

Every choice of randomness has to give a permutation, so we draw $\varphi_i$ without rejection. It comes from a Fisher–Yates shuffle whose $j$-th index, for $j\le N$, is a uniform integer of $(n+1)a+\lceil\log_2N\rceil$ bits reduced modulo $j$. Each index is within $2^{-(n+1)a}=\eta^2$ of uniform, so $\varphi_i$ is within $N\eta^2$ of uniform.

**Verifier** $`\mathsf{V}_Z`$. It recomputes $\epsilon$. For $\epsilon_i=0$ it checks all the openings, and that $M_i$ is a cycle through all $N$ nodes. For $\epsilon_i=1$ it checks that $\varphi_i$ is a permutation and that the listed entries open to 0. It accepts honest proofs for every key and all randomness.

**Lemma 3 (statistical witness indistinguishability).** For good $A_Z$, every $k_H$, every $\Phi$ and any two witnesses, the proofs are within $\varepsilon_W=2LN^2\eta$.

*Proof.* Change the witness in one repetition $i$ at a time, and fix the randomness of the others. Make $\varphi_i$ uniform on both sides, at cost $2N\eta^2$. The proof is then a function of $(\Gamma_i,\zeta_i^{\epsilon_i})$, and $\epsilon_i$ is a function of $\Gamma_i$.

The matrix $M_i$ is a uniform cycle for either witness, so $(\Gamma_i,\zeta_i^0)$ has the same distribution for both. Hence the two distributions of the proof agree on the set where $\epsilon_i=0$. On the set where $\epsilon_i=1$ they are restrictions of the two distributions of $(\Gamma_i,\zeta_i^1)$, so it suffices to compare those.

In $(\Gamma_i,\zeta_i^1)$ the permutation is uniform. The opened entries are commitments to 0, at positions fixed by $\varphi_i$ and the graph, and each other entry is independently within $\eta$ of uniform. The graph has no loop, so at most $N^2-N$ entries stay closed. Both distributions are thus within $(N^2-N)\eta$ of one that uses no witness. One step costs $2N\eta^2+2(N^2-N)\eta\le 2N^2\eta$, and there are $L$ steps. ∎

Under a key with a secret, the commitments decrypt. Unless it gives away a Hamiltonian cycle, a prover can then answer at most one challenge in each repetition: 0 if it committed to a cycle, and 1 otherwise. That is the function that $H$ must avoid.

**Lemma 4 (adaptive extraction).** Let $A_Z$ be drawn like $A$ in Section B.1, with its own secret $s_Z$. Let $`f(\Gamma)_i=[\mathsf{Dec}(s_Z,\Gamma_i)\text{ is not a cycle through all nodes}]`$. If $`\mathsf{V}_Z`$ accepts for $\Phi$ and $H(\Gamma)\ne f(\Gamma)$, then a satisfying input of $\Phi$ can be computed from the proof and $s_Z$. For uniform $k_H$, an adversary given $s_Z$ finds $\Gamma$ with $H(\Gamma)=f(\Gamma)$ with probability at most $`\varepsilon_{ci}`$.

*Proof.* As in Lemma 1, an entry that opens to $\mu$ decrypts to $\mu$. Take $i$ with $`\epsilon_i\ne f(\Gamma)_i`$. If $\epsilon_i=0$, the opened matrix is a cycle and equals the decrypted one, so $`f(\Gamma)_i=0`$, a contradiction. So $\epsilon_i=1$, and the decrypted matrix $M'$ is a cycle. It is 0 at the image of every non-edge, so $\varphi_i^{-1}(M')$ is a Hamiltonian cycle of $`\mathcal{G}_{\Phi}`$. The circuit $f$ depends only on $s_Z$, and not on $\Phi$ or $k_H$, so (CI) applies for each $s_Z$. ∎

## E. Construction

An object is $o=(\tau,D)$. The *array* $D\in\mathcal{C}^T$ is where a record can be kept. The *header* $\tau=(y,h,\pi)$ has three parts: the *payload* $y=(x,\mathsf{ct})$, which is a statement with an encrypted witness $\mathsf{ct}\in\mathcal{C}^{n_c}$; the root $h$ of the array; and an outer proof $\pi$.

The string is $`\mathsf{urs}=(\mathsf{ek},c^{*},\mathsf{hk},\mathsf{crs}_B,A_Z,k_H)`$. It holds the keys of all our tools, and one cell $`c^{*}\in\mathcal{C}`$ for the simulator. In the uniform setup its six parts are uniform and independent.

### E.1 Invariant systems

The recursion needs just one fact about payloads: fresh ones are good, and good children give a good result. We state this abstractly, because Section I uses another meaning of "good".

An *invariant system* has three circuits of size at most $t_0$. $\mathsf{Base}(y;\xi)$ checks that $y$ is a well-made fresh payload, and $\mathsf{Mrg}(y;y_1,\ldots,y_K,\xi)$ checks that $y$ was computed from $y_1,\ldots,y_K$. Both take a witness $\xi$, and may read $\mathsf{ek}$. $\mathsf{Good}(\kappa,y)$ decides, with the key string, whether $y$ is good. The system is *closed* at a keyed pair $(\mathsf{ek},\kappa)$ if

- $\mathsf{Base}(y;\xi)=1$ implies $\mathsf{Good}(\kappa,y)=1$, and
- $\mathsf{Mrg}(y;y_1,\ldots,y_K,\xi)=1$, with $\mathsf{Good}(\kappa,y_j)=1$ for all $j$, implies $\mathsf{Good}(\kappa,y)=1$.

The wiring of the three circuits is fixed before the string is drawn. They may have further public constants, whose values can depend on the string by an efficient computation. Closure is then required for every such value.

**The system for $R$.** Take $n_c=n_w$ and $\mathsf{Good}(\kappa,y)=R(x,\mathsf{Dec}(s,\mathsf{ct}))$. Let the template $\psi_w$ output $F_w$ applied to the $x_j$, the $`\mathsf{Dec}(s,\mathsf{ct}_j)`$ and $\alpha$. With all $\rho_i$ binary, the other two circuits are these.

- $\mathsf{Base}$ has $`\xi=(w,\rho_1,\ldots,\rho_{n_w})`$. It checks $R(x,w)=1$ and $`\mathsf{ct}_i=w_i\frac{q}{2}\iota+A\rho_i`$.
- $\mathsf{Mrg}$ has $`\xi=(\alpha,\rho_1,\ldots,\rho_{n_w})`$. It checks $x=F_x(x_1,\ldots,x_K,\alpha)\ne\bot$ and $`\mathsf{ct}_i=\mathsf{Ev}[\psi_w](y_1,\ldots,y_K,\alpha)_i+A\rho_i`$.

By Lemma 1, $\mathsf{ct}$ decrypts to $w$ in the first case, and to $F_w$ of the decrypted inputs in the second. Since the maps preserve witnesses, the system is closed at every keyed pair. Its size is $t_0=\mathrm{poly}(\lambda,t,K)$.

### E.2 Tables, claims and records

The circuit that checks a break has to test whether an array is wrong at some wire of that very circuit. It cannot hold its own description. So we describe it by a table, with one entry for each wire, and give the circuit the hash root $\gamma$ of this table as an input. Whoever points at a wire opens its entry.

**Entries.** An entry $\mathsf{e}=(type,out,u,v,op)$ has a type, a bit $out$ that marks an output wire, two input positions $u,v\in[T]$ and an operand $op\in[T]$. Cells and entries are padded to one length $\ell=\mathrm{poly}(\lambda,\delta)$, so that one hash serves for both, and every $\ell$-bit string parses as an entry.

The entry at index $g$ names three positions $(p_1,p_2,p_3)=(g,u,v)$, and constrains the bits $b_1,b_2,b_3$ found there. We set $\mathsf{Con}(\kappa,\gamma;\mathsf{e};b_1,b_2,b_3)=1$ if two things hold. First, $b_1=1$ if $out=1$. Second, $b_1$ is what the type asks for, where an index out of range reads 0:

| Type | $b_1$ must be |
|-|-|
| free | anything |
| constant | the lowest bit of $op$ |
| key | bit $op$ of $\kappa$ |
| digest | bit $op$ of $\gamma$ |
| gate | $\mathrm{NAND}(b_2,b_3)$ |

An entry is *canonical* if $op$ holds only what the type reads: $op=0$ at free and gate entries, $`op\in\{0,1\}`$ at constants, and an index in range at key and digest entries. Parsing reads an unused type code as free, keeps $out$, $u$ and $v$, and clears what the type does not read of $op$. It turns a key or digest entry whose index is out of range into the constant 0, and keeps the type otherwise. So its result is canonical, and it leaves a canonical entry unchanged. The entries in tables, claims and witnesses are canonical. A root opens to an entry or a cell if it opens to its bits, padded with zeros.

**Claims.** A *claim* $\nu$ accuses an encrypted array of failing one constraint. It consists of an index $g$, an entry $\mathsf{e}$, three cells $c_1,c_2,c_3$ and four paths. Claims have a fixed length of $`n_{\nu}`$ bits, and every string of that length parses as one. A claim is *violating* for the root $h$, written $\mathsf{Viol}(\kappa,\gamma;h,\nu)=1$, if the accusation is right: $\gamma$ opens at $g$ to $\mathsf{e}$, $h$ opens at $p_i$ to $c_i$ for $i=1,2,3$, and $\mathsf{Con}(\kappa,\gamma;\mathsf{e};\cdot)=0$ on $\mathsf{Dec}(s,c_1),\mathsf{Dec}(s,c_2),\mathsf{Dec}(s,c_3)$.

**The record circuit.** Let $V(\gamma,\tau)$ be the verifier of headers, which Section E.3 defines. Put

```math
\mathsf{Rec}_2(\kappa,\gamma;y,h,\nu)=[\mathsf{Good}(\kappa,y)=0]\wedge\mathsf{Viol}(\kappa,\gamma;h,\nu),
```

```math
\mathsf{Rec}(\kappa,\gamma;\tau,\nu)=V(\gamma,\tau)\wedge\mathsf{Rec}_2(\kappa,\gamma;y,h,\nu).
```

So $\mathsf{Rec}$ recognizes a one-layer break $(\tau,\nu)$: the header is accepted, its payload is bad, and its array fails a constraint.

A hop can run $V$ in the clear, but it can run $`\mathsf{Rec}_2`$ only under encryption, since $`\mathsf{Rec}_2`$ reads the key. We keep the two apart. The wires are numbered in $[T]$, each gate after its inputs, in three consecutive intervals.

- $U_0$ holds the inputs that both read: $y$ and $h$ on free wires, and $\gamma$ on digest wires.
- $U_2$ holds the rest of $`\mathsf{Rec}_2`$: all key wires, constants, $\nu$ on free wires, and its gates. These gates read only $U_0\cup U_2$.
- The last interval holds the rest of $V$: $\pi$ on free wires, constants, and its gates. It is padded with free wires.

Let $U_1=[T]\setminus U_2$, which contains $U_0$. Gates in $U_1$ read only $U_1$, and $U_1$ has no key wire.

Exactly two wires have $out=1$, the outputs of $`\mathsf{Rec}_2`$ and of $V$. Entries that are not gates have $u=v=g$. Every bit of $\mathsf{urs}$ enters through a constant wire. The table of entries is $\mathsf{Tab}$, and its root is $`\gamma^{*}=\mathsf{HT}(\mathsf{Tab})`$. Only the operands of constant wires depend on $\mathsf{urs}$, so the set $`P(g)=\{p_1,p_2,p_3\}`$ named by $\mathsf{Tab}[g]$ does not. This will let the reduction bind the hash at $P(g)$ before the string exists.

For $`\mathbf{b}\in\{0,1\}^T`$, *constraint* $g$ is $`\mathsf{Con}(\kappa,\gamma^{*};\mathsf{Tab}[g];\mathbf{b}[p_1],\mathbf{b}[p_2],\mathbf{b}[p_3])=1`$. A *record* is an array $\mathbf{b}$ that meets all $T$ constraints. Let $\tau(\mathbf{b})$ and $\nu(\mathbf{b})$ be the header and the claim on its free wires.

**Lemma 5 (records).** If $\mathbf{b}$ is a record, then $`\mathsf{Rec}(\kappa,\gamma^{*};\tau(\mathbf{b}),\nu(\mathbf{b}))=1`$.

*Proof.* The constraints fix the constant, key and digest wires, and fix each gate from earlier wires. So by induction on $g$, $\mathbf{b}[g]$ is the value of wire $g$ in the run on $`(\kappa,\gamma^{*},\tau(\mathbf{b}),\nu(\mathbf{b}))`$. The two output constraints say that both outputs are 1. ∎

In the model of Section M, Lean proves the lemma and, conversely, that the wires of an accepting run form a record (`tableau_iff`).

### E.3 The step circuit and the verifier

Let $`\chi=(y_j,h_j)_{j=1}^K`$ list the children's payloads and roots. Let $J=J(\kappa;\chi)$ be the first bad child: the least $j$ with $\mathsf{Good}(\kappa,y_j)=0$, or 1 if there is none.

Whether to copy the array of child $J$ or to write a new record depends on all $T$ constraints, yet the hop must prove its work in small pieces. So it decides by a knockout tournament. Each constraint enters a claim against child $J$, at a leaf of a binary tree, and each inner node passes on a violating claim if it is offered one. The winner $\nu_0$ is violating exactly when some leaf is, and then it is the claim that the new record needs.

The claims travel encrypted, as *blocks*: a block is an element of $`\mathcal{C}^{n_{\nu}}`$, and decrypts to a claim. Three templates do the work, with the parts of $\mathsf{urs}$ that they need among their public bits.

- $\mathsf{leaf}(\kappa;\chi,\nu_1,\ldots,\nu_K)$ is given a claim against each child, and outputs $\nu_J$.
- $\mathsf{node}(\kappa;\gamma,\chi,\Lambda,\Lambda')$ is given two blocks. It outputs $\mathsf{Dec}(s,\Lambda)$ if $\mathsf{Viol}(\kappa,\gamma;h_J,\mathsf{Dec}(s,\Lambda))=1$, and $\mathsf{Dec}(s,\Lambda')$ otherwise.
- $\mathsf{cell}(\kappa;\gamma,\chi,\Lambda_0,p,d_1,\ldots,d_K,\omega_1,\ldots,\omega_K)$ computes position $p$ of the new array. In an honest hop $\Lambda_0$ is the winning block, $d_j$ is the cell of child $j$ at $p$, and the bit $\omega_j$ is wire $p$ of the verifier's run on child $j$. The template sets $\nu_0=\mathsf{Dec}(s,\Lambda_0)$ and $f_0=\mathsf{Viol}(\kappa,\gamma;h_J,\nu_0)$, and takes the first of these cases that applies.

| Case | Output of $\mathsf{cell}$ | Meaning |
|-|-|-|
| $\mathsf{Good}(\kappa,y_J)=1$ | 0 | All children are good, so there is nothing to record |
| $f_0=0$ | $\mathsf{Dec}(s,d_J)$ | Copy the child's record |
| $f_0=1$ and $p\in U_1$ | $\omega_J$ | Record that the child was accepted |
| $f_0=1$ and $p\in U_2$ | wire $p$ of the run of $`\mathsf{Rec}_2(\kappa,\gamma;y_J,h_J,\nu_0)`$ | Record that it broke the promise |

**The step circuit $C[\gamma,h,\chi]$.** This is the circuit of the batch argument. Its instance $g$ checks the part of the work that bears on constraint $g$, which is one path of the tournament and three cells of the new array. Write $`g=g_1\cdots g_{\delta}`$ in binary. The witness has an entry $\mathsf{e}$ with positions $p_1,p_2,p_3$, cells $`d_{j,i}`$, bits $`\omega_{j,i}`$, sibling blocks $`\Lambda'_1,\ldots,\Lambda'_{\delta}`$, binary vectors $`\hat{\rho}_1,\hat{\rho}_2,\hat{\rho}_3`$ and hash paths.

- (O) *Openings.* Check that $\gamma$ opens at $g$ to $\mathsf{e}$, and that $h_j$ opens at $p_i$ to $`d_{j,i}`$ for all $j,i$. Let $\nu_j$ be the claim made of $g$, $\mathsf{e}$, $`d_{j,1},d_{j,2},d_{j,3}`$ and these paths.
- (A) *The tournament.* Compute $`\Lambda_{\delta}=\mathsf{Ev}[\mathsf{leaf}](\chi,\nu_1,\ldots,\nu_K)`$. For $d=\delta,\ldots,1$, compute $`\Lambda_{d-1}=\mathsf{Ev}[\mathsf{node}](\gamma,\chi,\cdot,\cdot)`$ on $`(\Lambda_d,\Lambda'_d)`$ if $g_d=0$, and on $`(\Lambda'_d,\Lambda_d)`$ if $g_d=1$.
- (B1) *One wire of each child's verifier.* If $g\in U_1$, check $`\mathsf{Con}(0,\gamma;\mathsf{e};\omega_{j,1},\omega_{j,2},\omega_{j,3})=1`$ for all $j$, with the all-zero key string.
- (B2) *The shared inputs.* For every $g$, all $j$ and each $p_i\in U_0$, check that $`\omega_{j,i}`$ is the bit of $(y_j,h_j,\gamma)$ at wire $p_i$.
- (C) *The new cells.* For $i=1,2,3$, check that $h$ opens at $p_i$ to $`c_i=\mathsf{Ev}[\mathsf{cell}](\gamma,\chi,\Lambda_0,p_i,(d_{j,i})_j,(\omega_{j,i})_j)+A\hat{\rho}_i`$.

No check compares the siblings, the bits $`\omega_{j,i}`$ or even the winning blocks of two instances, and none is needed. Take a keyed pair, a bad child, and the true root $`\gamma^{*}`$ and entry $\mathsf{Tab}[g]$. Then instance $g$ alone forces its three new cells to meet constraint $g$. If it copies, the child's cells must have met the constraint, for otherwise its own leaf would be violating, and (A) would carry a violating claim to the root whatever the siblings. If it writes a new record, (B1) vouches for the wires of $V$, exact decryption vouches for those of $`\mathsf{Rec}_2`$, and (B2) makes both read the same inputs. This is Lemma 7, and it is why soundness at one index is enough.

**The statement $\Phi[\gamma,y,h]$.** The outer proof is for a circuit that accepts three kinds of witness.

- (i) A fresh object: $\xi$ with $\mathsf{Base}(y;\xi)=1$.
- (ii) A hop: $(\chi,\xi,\pi_B)$ with $\mathsf{Mrg}(y;y_1,\ldots,y_K,\xi)=1$ and $`V_B(\mathsf{crs}_B,C[\gamma,h,\chi],\pi_B)=1`$.
- (iii) A binary $`\rho^{*}`$ with $`c^{*}=A\rho^{*}`$.

The verifier of headers is $`V(\gamma,(y,h,\pi))=\mathsf{V}_Z(\Phi[\gamma,y,h],\pi)`$.

The third kind is a *simulation trapdoor*, which lets a simulator prove anything. This is the technique of Feige, Lapidot and Shamir, in a lattice form that follows [Fischlin and Rohrbach](https://eprint.iacr.org/2020/1204). Nobody generates this secret in the uniform setup, where $`c^{*}`$ is just a public random cell, but whoever found a preimage $`\rho^{*}`$ could forge proofs. The extraction setup will close the branch by making $`c^{*}`$ an encryption of 1.

### E.4 Algorithms

All randomness is fresh, uniform and independent, for each cell and each proof. Lemma 9 treats randomness that is expanded from a key.

$\mathsf{Check}(o)$ accepts if $h=\mathsf{HT}(D)$ and $`V(\gamma^{*},\tau)=1`$.

$\mathsf{Prove}(x,w)$ forms $y$ and $\xi$ as in $\mathsf{Base}$, with uniform $\rho_i$. A fresh object has nothing to record, so it draws $D$ uniformly. It sets $h=\mathsf{HT}(D)$ and runs $`\mathsf{P}_Z`$ on witness (i).

$\mathsf{Maul}(o_1,\ldots,o_K,\alpha)$, with $o_j=(\tau_j,D_j)$, takes five steps.

1. Form $y$ and $\xi$ as in $\mathsf{Mrg}$, with uniform $\rho_i$.
2. Verify each child and keep the wires. Let $`W_j\in\{0,1\}^T`$ be the run of $`V(\gamma^{*},\tau_j)`$ on $U_1$, with 0 on the padding and on $U_2$.
3. Play the tournament. Let $`\nu_{j,g}`$ be the claim made of $g$, $\mathsf{Tab}[g]$, the cells $D_j[p_i]$ and true paths. Build a binary tree of blocks, whose leaf $g$ is $`\mathsf{Ev}[\mathsf{leaf}](\chi,\nu_{1,g},\ldots,\nu_{K,g})`$ and whose inner nodes are $`\mathsf{Ev}[\mathsf{node}](\gamma^{*},\chi,\cdot,\cdot)`$ of the left and right blocks below them. Its root is $\Lambda_0$.
4. Fill the array. Set $`D[p]=\mathsf{Ev}[\mathsf{cell}](\gamma^{*},\chi,\Lambda_0,p,(D_j[p])_j,(W_j[p])_j)+A\rho'_p`$ with uniform binary $`\rho'_p`$, and set $h=\mathsf{HT}(D)$.
5. Prove it. The witness for instance $g$ of $`C[\gamma^{*},h,\chi]`$ has $\mathsf{e}=\mathsf{Tab}[g]$, $`d_{j,i}=D_j[p_i]`$, $`\omega_{j,i}=W_j[p_i]`$, the true siblings as $`\Lambda'_d`$, $`\hat{\rho}_i=\rho'_{p_i}`$ and true paths. Compute the batch proof $\pi_B$ from these witnesses, and run $`\mathsf{P}_Z`$ on witness (ii).

These definitions may look circular, since the array has to hold a run of the verifier, which checks a proof about the array. Two things break the circle. The step circuit checks only one wire of $V$, whose entry it looks up under $\gamma$. And the size of $V$ grows only polynomially in $\delta=\log_2T$.

**Lemma 6 (no circularity; sizes).** The definitions are well founded, and one can take $T=\mathrm{poly}(\lambda,t_0,K)$. An object has $T(n+1)a+|\tau|$ bits, with $|\tau|\le T$. All algorithms, and the computation of $`\gamma^{*}`$, take time $\mathrm{poly}(\lambda,t_0,K)$.

*Proof.* Fix $\delta$. It fixes $\ell$, the hash verifier and $`n_{\nu}`$. These and $\mathsf{Good}$ define $`\mathsf{Rec}_2`$, hence the intervals $U_0$ and $U_2$. These in turn define the templates and $C$, which contains $`\mathsf{Rec}_2`$ but neither $V$ nor $\pi$. Then come $V_B$, $\Phi$, $N$, the size of $f$, $H$, $V$, $\mathsf{Tab}$ and $`\gamma^{*}`$, in this order. The root $\gamma$ is an input of $C$, $\Phi$ and $V$, so there is no fixed point to solve.

Each step is a polynomial blow-up, so $\mathsf{Rec}$ has at most $(\Theta\delta)^{\vartheta}$ wires, for $\Theta=\lambda t_0K$ and a constant $\vartheta$. Take $\delta=\lceil 2\vartheta\log_2\Theta\rceil$, which is at most $\Theta$ for large $\lambda$. Then $(\Theta\delta)^{\vartheta}\le\Theta^{2\vartheta}\le 2^{\delta}\le 2\Theta^{2\vartheta}$, so the wires fit in $[T]$ and $T$ is polynomial. The bits of $\tau$ are among the wires. $\mathsf{Maul}$ makes $2T-1$ block evaluations, $T$ cell evaluations, one batch proof over $T$ instances and one outer proof. $\mathsf{Check}$ hashes $T$ cells and runs $V$. ∎

## F. Completeness and unlinkability

Under the uniform string there is no key, and the cells mean nothing. The scheme works all the same, because a hop proves only that it ran $\mathsf{Ev}$ and the verifier as specified.

**Theorem 1 (completeness).** For every $\mathsf{urs}$ and all randomness, a valid call for $x$ returns a valid object with statement $x$.

*Proof.* In both algorithms $h=\mathsf{HT}(D)$, and the outer proof is complete, so it suffices that the witness satisfies $`\Phi[\gamma^{*},y,h]`$. By construction $\mathsf{Base}$ accepts in $\mathsf{Prove}$, and $\mathsf{Mrg}$ accepts in $\mathsf{Maul}$. The batch argument is complete for every string, so it remains to check each instance $g$ on the witness from step 5.

(O) holds since $h_j=\mathsf{HT}(D_j)$ and $`\gamma^{*}=\mathsf{HT}(\mathsf{Tab})`$. $\mathsf{Ev}$ is deterministic, so (A) recomputes a path of the tree and ends at its root. (B1) holds since, for $g\in U_1$, the entry is not of key type, its positions lie in $U_1$, $W_j$ is a true run and $`V(\gamma^{*},\tau_j)=1`$. (B2) holds since $W_j$ has $`(y_j,h_j,\gamma^{*})`$ on $U_0$. In (C), the cell $c_i$ is $D[p_i]$. ∎

Lean proves the second paragraph, that on valid children the witnesses from step 5 pass every instance (`one_inst_complete`).

For unlinkability, we compare every output with an object that has no history at all: random cells, with a proof made from the simulation trapdoor. For good $A$ and $`c^{*}\in A\{0,1\}^m`$, fix a binary $`\rho^{*}`$ with $`c^{*}=A\rho^{*}`$. Nobody needs to know it, since the comparison is statistical. Let $\mathcal{D}(x)$ be the distribution of the object with statement $x$, uniform $\mathsf{ct}$ and $D$, $h=\mathsf{HT}(D)$ and $`\pi\gets\mathsf{P}_Z(\Phi[\gamma^{*},y,h];\rho^{*})`$. Put

```math
\varepsilon_U=(T+n_w)\eta+\varepsilon_W=(T+n_w+2LN^2)\eta.
```

**Theorem 2 (unlinkability and zero knowledge).**

1. For all but a $3\eta$ fraction of $`(A,c^{*},A_Z)`$, for every value of the other parts of $\mathsf{urs}$ and every valid call for $x$, the output is within $\varepsilon_U$ of $\mathcal{D}(x)$.
2. If the matrices $A$ and $A_Z$ are good and everything else is arbitrary, two valid calls for $x$ have outputs within $`\varepsilon'_U=2(T+n_w)\eta+\varepsilon_W`$. The unlinkability advantage is at most $`2\eta+Q\varepsilon'_U`$.
3. The simulator that sets $`c^{*}=A\rho^{*}`$ for uniform binary $`\rho^{*}`$ and samples $\mathcal{D}(x)$ has advantage at most $3\eta+Q\varepsilon_U$.

*Proof.* By Lemma 2, $A$ and $A_Z$ are good and $`\rho^{*}`$ exists, except with probability $3\eta$. Fix a valid call. The public inputs of $\psi_w$, $\mathsf{leaf}$, $\mathsf{node}$ and $\mathsf{cell}$ come only from the string, the children and $\alpha$. So each cell of $\mathsf{ct}$ and $D$ either is uniform, or is a fixed cell plus $A\rho$ for its own uniform $\rho$. For good $A$, the pair $(\mathsf{ct},D)$ is therefore within $(T+n_w)\eta$ of uniform.

(1) Fix all randomness except that of $`\mathsf{P}_Z`$. The real witness satisfies $`\Phi[\gamma^{*},y,h]`$ by the proof of Theorem 1, and so does $`\rho^{*}`$. By Lemma 3, using $`\rho^{*}`$ instead costs $\varepsilon_W$. The output is now a fixed randomized function of $(x,\mathsf{ct},D)$, so making the cells uniform costs $(T+n_w)\eta$.

(2) The distributions of $(\mathsf{ct},D)$ in the two calls are within $2(T+n_w)\eta$ of each other. Given the cells, $\pi$ is a mixture of proofs of one statement from satisfying witnesses. By Lemma 3 and convexity, two such mixtures are within $\varepsilon_W$. Couple the cells optimally, and couple the proofs optimally when the cells agree. The outputs then differ with probability at most $`\varepsilon'_U`$. This holds for every pair of valid calls, and each call has fresh randomness, so a hybrid over the adaptive queries adds the errors.

(3) $(A,A_Z)$ has the same distribution in both games, and both matrices are good except with probability $2\eta$. Given that, planting $`c^{*}`$ costs $\eta$, and each query costs $\varepsilon_U$ by the proof of (1). ∎

None of these bounds depends on the history of the inputs, and they cover false statements too.

## G. Knowledge soundness

We now prove that a valid bad object is hard to find. When a child is bad, each instance of the step circuit forces the new array to be right at its wire (Lemma 7). So a one-layer break has to defeat one of our three tools (Lemma 8). And a valid bad object, at whatever depth, hands us such a break (Theorem 3).

**The extraction setup.** $\mathsf{XSetup}$ puts a secret behind each of the two public keys. It draws a keyed pair $(\mathsf{ek},\kappa)$, and draws $(A_Z,s_Z)$ as in Lemma 4. It closes the simulator's branch by making $`c^{*}=A\rho+\frac{q}{2}\iota`$ an encryption of 1, with uniform binary $\rho$. The other parts of the string are uniform. The extraction key is $\mathsf{xk}=(\kappa,s_Z)$, and the extractor just decrypts: $\mathsf{Ext}(\mathsf{xk},o)=\mathsf{Dec}(s,\mathsf{ct})$.

**Lemma 7 (local step).** Let $(\mathsf{ek},\kappa)$ be keyed, and let $\chi$ have a bad child, so that $\mathsf{Good}(\kappa,y_J)=0$. If a witness with $\mathsf{e}=\mathsf{Tab}[g]$ satisfies instance $g$ of $`C[\gamma^{*},h,\chi]`$, then $`\mathsf{Con}(\kappa,\gamma^{*};\mathsf{e};\cdot)=1`$ on the decryptions of the cells $c_1,c_2,c_3$ of (C). Consequently, if $\mathsf{hk}$ is binding at $P(g)$ and some claim $\nu$ with index $g$ has $`\mathsf{Viol}(\kappa,\gamma^{*};h,\nu)=1`$, then instance $g$ is unsatisfiable.

*Proof.* By Lemma 1, $b_i=\mathsf{Dec}(s,c_i)$ is the output of $\mathsf{cell}$ at $p_i$, and each block $\Lambda_d$ decrypts to the output of its template. The values $J$, $\nu_0$ and $f_0$ are the same for the three $i$. Since $y_J$ is bad, $\mathsf{cell}$ either copies or writes a new record.

*The hop copies: $f_0=0$.* Then $`b_i=\mathsf{Dec}(s,d_{J,i})`$. Call a block violating if it decrypts to a claim that is violating for $h_J$. Suppose that $\mathsf{Con}$ fails on the $b_i$. With the openings of (O) this gives $`\mathsf{Viol}(\kappa,\gamma^{*};h_J,\nu_J)=1`$, so the leaf $`\Lambda_{\delta}`$ is violating. If one input of $\mathsf{node}$ is violating then so is its output, whatever the other input is: it takes the left claim if that is violating, and otherwise the right one, which then is. So $\Lambda_0$ is violating and $f_0=1$, a contradiction.

*The hop writes a wire of the verifier: $f_0=1$ and $g\in U_1$.* All $p_i$ lie in $U_1$, so $`b_i=\omega_{J,i}`$. The entry is not of key type, so $\mathsf{Con}$ ignores the key string, and (B1) says that it holds.

*The hop writes a wire of $`\mathsf{Rec}_2`$: $f_0=1$ and $g\in U_2$.* All $p_i$ lie in $U_0\cup U_2$. For $p_i\in U_2$, the bit $b_i$ is wire $p_i$ of the run of $`\mathsf{Rec}_2(\kappa,\gamma^{*};y_J,h_J,\nu_0)`$. For $p_i\in U_0$, the bit $`b_i=\omega_{J,i}`$ is the same run's input bit, by (B2). So $b_1$ is what the type asks for. The run outputs 1, since $y_J$ is bad and $f_0=1$, so the condition on the output wire holds too.

For the consequence, suppose that instance $g$ has a witness. The root $`\gamma^{*}`$ opens at $g\in P(g)$ to $\mathsf{Tab}[g]$, to the witness's entry and to the entry of $\nu$. By binding all three are equal, so they name the same positions. The root $h$ opens at $p_i$ to $c_i$ and to the cell of $\nu$, so these are equal too. Then $\mathsf{Con}$ both holds and fails on the same bits. ∎

Lean proves both parts (`one_inst_local` and `one_inst_false`), taking Lemma 1 as a hypothesis.

**Remark (the invariant).** Lemma 7 also shows that honest hops keep the promise. Let the system be closed at a keyed pair, and run $\mathsf{Maul}$ on any valid children. If the new payload is bad, then so is some child. Lemma 7 then applies to the hop's own witness for every $g$, so $\mathsf{Dec}(s,D)$ meets all $T$ constraints and is a record. We did not assume that the children kept the promise, which is why there is no induction on depth. In Lean this is `hop_records`.

To use Lemma 7 against a forger, the reduction guesses the wire at which the break will occur, and aims the hash and the batch argument there. The forger cannot dodge the guess. With $\mathsf{xk}$ the reduction can see for itself whether a break occurred at that wire, so a forger that dodged would let it tell the aimed keys from uniform ones.

**Lemma 8 (one layer).** Let the system be closed at the keyed pairs of $\mathsf{XSetup}$. An adversary $\mathcal{X}$ that is given $(\mathsf{urs},\mathsf{xk})$ outputs a one-layer break, a pair $(\tau,\nu)$ with $`\mathsf{Rec}(\kappa,\gamma^{*};\tau,\nu)=1`$, with probability at most

```math
\varepsilon_S=\varepsilon_{ci}+T(\varepsilon_h+\varepsilon_i+\varepsilon_{ss}),
```

where the errors are for adversaries of size $|\mathcal{X}|+\mathrm{poly}(\lambda,t_0,K)$.

*Proof.* In a break, $`V(\gamma^{*},\tau)=1`$, the payload $y$ is bad, and $\nu$ is violating for $h$. We first open the outer proof. By Lemma 4, decrypting it with $s_Z$ gives a witness for $`\Phi[\gamma^{*},y,h]`$ except with probability $`\varepsilon_{ci}`$; the reduction for this step receives $k_H$ and samples the rest. The witness is not of kind (iii), since $`\mathsf{Dec}(s,c^{*})=1`$ and $`\mathsf{Dec}(s,A\rho^{*})=0`$ by Lemma 1. It is not of kind (i), since fresh payloads are good by closure. So it is a hop's witness $(\chi,\xi,\pi_B)$, and by closure again, $y_J$ is bad.

Let $`\mathsf{Win}_g`$ be the event that $\nu$ has index $g$ and is violating for $h$, and that the outer proof decrypts to $(\chi,\xi,\pi_B)$ with $y_J$ bad and $`V_B(\mathsf{crs}_B,C[\gamma^{*},h,\chi],\pi_B)=1`$. Then

```math
\Pr[\mathsf{Rec}=1]\le\varepsilon_{ci}+\sum_g\Pr[\mathsf{Win}_g]=\varepsilon_{ci}+T\,\bar{p},
```

where $\bar{p}$ is the probability of $`\mathsf{Win}_g`$ for a uniform $g$ that is drawn first. The event is decided in polynomial time from $g$, $\mathsf{urs}$, $\mathsf{xk}$ and the adversary's output, with $\mathsf{Tab}$ and $`\gamma^{*}`$ recomputed from the current string. It uses no trapdoor of $\mathsf{hk}$ or $`\mathsf{crs}_B`$.

Now replace $\mathsf{hk}$ by a key that is binding at $P(g)$, a set that is known before the key is drawn. This changes the probability by at most $\varepsilon_h$. Replace $`\mathsf{crs}_B`$ by $\mathsf{TGen}(g)$, at cost $\varepsilon_i$. In this game $`\mathsf{Win}_g`$ makes instance $g$ unsatisfiable by Lemma 7, and yet $V_B$ accepts. The reduction that outputs $`(C[\gamma^{*},h,\chi],\pi_B)`$ bounds this by $`\varepsilon_{ss}`$. So $`\bar{p}\le\varepsilon_h+\varepsilon_i+\varepsilon_{ss}`$. ∎

Lean proves this bound for the step circuit of Section E.3 (`one_layer_prob`). One hypothesis bounds the error of the outer proof, three more bound the other errors for each $g$, and a fifth says that the hash binds at $P(g)$ in the last game. That each of these events belongs to a tool's security game, at the stated size, is argued on paper only.

**Theorem 3 (knowledge soundness).** In parts 2 and 3, let the system be closed at the keyed pairs of $\mathsf{XSetup}$.

1. The switch error is $`\varepsilon_{sw}\le 2\varepsilon_{cs}+(\ell_tm+2)\eta`$, even for a distinguisher that knows $\mathsf{td}$.
2. Let an adversary get $(\mathsf{urs},\mathsf{xk})$ from $\mathsf{XSetup}$ and output any number of objects. The probability that one of them is valid and bad is at most $\varepsilon_S$, taken at the adversary's size plus $\mathrm{poly}(\lambda,t_0,K)$ per object. For the system for $R$, this bounds the extraction error.
3. Let an adversary get only $\mathsf{urs}$ and output any number of objects, and let $E$ be an event that is decided efficiently without $s$ and $s_Z$. Then $`\Pr_{\mathrm{unif}}[\text{all valid},E]\le\Pr_{\mathsf{XSetup}}[\text{all good},E]+\varepsilon_S+\varepsilon_{sw}`$. Here $\varepsilon_S$ is taken as in part 2, and $`\varepsilon_{sw}`$ at the adversary's size plus that of $\mathsf{Check}$ on its objects and of the test of $E$. In particular, for the system for $R$ under the uniform string, a false statement that is fixed in advance is accepted with probability at most $`\varepsilon_S+\varepsilon_{sw}`$.

*Proof.* (1) Given a challenge $(A,S)$, a reduction computes $S'$ and $`c^{*}`$ from $A$, $\mathsf{td}$ and its own randomness. So making $(A,S)$ uniform costs $`\varepsilon_{cs}`$. The matrix $A$ is then good except with probability $\eta$, and the $\ell_tm$ columns of $S'$ and the cell $`c^{*}`$ are each within $\eta$ of uniform. Making $A_Z$ uniform costs another $`\varepsilon_{cs}`$, by dropping $S$ from a second challenge.

(2) Let $\mathcal{X}$ run the adversary, use $\kappa$ to find the first object that is valid and bad, and decrypt its array to $\mathbf{b}=\mathsf{Dec}(s,D)$. If $\mathbf{b}$ is a record, $\mathcal{X}$ outputs $(\tau(\mathbf{b}),\nu(\mathbf{b}))$, which is a break by Lemma 5. Otherwise some constraint $g$ fails on $\mathbf{b}$. Then $\mathcal{X}$ outputs the object's own header, with the claim made of $g$, $\mathsf{Tab}[g]$, the cells $D[p_i]$ and true paths. Since $h=\mathsf{HT}(D)$, the openings are accepted, so the claim is violating and this too is a break. Apply Lemma 8.

(3) Validity and $E$ are decided without the secret keys, so switching the setup costs $`\varepsilon_{sw}`$. After the switch, either all the objects are good or (2) applies. For a fixed false statement $`x^{*}`$, let $E$ be the event $`x(o)=x^{*}`$, which no good object meets. ∎

The step in part 2 of this theorem, from a valid bad object to a one-layer break, has a Lean proof (`check_gives_record`, and `valid_bad_prob` for a list of objects).

Part 3 carries the result back to the uniform string, where there is no key and "good" has no meaning. To rule out an attack whose success can be checked efficiently without the secret keys, it is enough to rule it out for good objects under $\mathsf{XSetup}$. Proving a false statement that is chosen after the string is in general not such an attack, since falsity may be hard to check.

Theorems 1 to 3 and Lemma 6, for the system for $R$ with $\ell_t=0$, give parts 1 to 3 of the main theorem.

**Remark (two strings).** The simulator needs $`c^{*}=A\rho^{*}`$, which under a keyed pair decrypts to 0, while Lemma 8 needs $`c^{*}`$ to decrypt to 1. So simulation and extraction never share a string. The theorems do not cover a game in which the reduction must extract while it answers calls whose witnesses it lacks, and they give neither simulation extractability nor non-malleability.

## H. Size polylogarithmic in the relation's running time

So far $T$ grows with the size of the relation's circuit, because a record holds a whole run of it. For the list relation we can avoid this. Let each item's witness include a short proof that $R_0$ accepts it, and let the relation check that proof instead of running $R_0$. The four maps only move witnesses around, so a short proof that is made once, at the start, serves every later hop. Short proofs of deterministic computations are called *delegation* proofs, and we need them in the following form. The main theorem does not use it.

**Property (P).** Let $R_0$ be a fixed program whose length and running time have a preset polynomial bound $t_R$, and let $|id|\le n_z$. There is a delegation scheme for $R_0$ that has a deterministic prover and is complete for every string. Its uniform string $`\mathsf{crs}_P`$ and its verifier $V_P$ have size $\mathrm{poly}(\lambda,n_z,\log t_R)$. The verifier reads $(id,z)$ and a proof, and holds constants that are computed from $`\mathsf{crs}_P`$ and $R_0$ in time $\mathrm{poly}(\lambda,n_z,t_R)$, which also bounds the prover's time. The adaptive soundness error $\varepsilon_P$ is the probability that an adversary, given $`\mathsf{crs}_P`$, makes $V_P$ accept an input that $R_0$ rejects.

**Corollary 1 (long-running relations).** Under (P), for the list relation with the four maps of Section A, Theorems 1 to 3 hold with $`T=\mathrm{poly}(\lambda,K,k_{\mathrm{max}},n_z,\log t_R)`$ and with $\varepsilon_S+\varepsilon_P$ in place of $\varepsilon_S$, where an object is good if its extracted witness satisfies $R$. All errors are taken at the adversary's size plus $`\mathrm{poly}(\lambda,K,k_{\mathrm{max}},n_z,t_R)`$ per object.

*Proof.* Add $`\mathsf{crs}_P`$ to the string. It enters on constant wires, and so do the constants of $V_P$, as Section E.1 allows. Extend each item's witness by a delegation proof $\varsigma_i$, and let $\tilde{R}$ test $V_P((id_i,z_i),\varsigma_i)$ in place of $R_0(id_i,z_i)$. The four maps only copy, drop or reorder pairs $(z_i,\varsigma_i)$, so they preserve witnesses of $\tilde{R}$ for every $`\mathsf{crs}_P`$. $\mathsf{Prove}$ computes the $\varsigma_i$, so a witness for $R$ gives one for $\tilde{R}$. Apply the theorems to $\tilde{R}$, with $n_w$ counting the $\varsigma_i$, and let the extractor drop the $\varsigma_i$ from what it decrypts.

If the decrypted witness satisfies $\tilde{R}$ but not $R$, some item has an accepted proof for a rejected input. A reduction that receives $`\mathsf{crs}_P`$ and samples the rest finds it by decrypting each valid object and running $R_0$ on its items. It also computes the constants of $V_P$, and $`\gamma^{*}`$ from them. So under $\mathsf{XSetup}$ some valid object is bad for $R$ with probability at most $\varepsilon_S+\varepsilon_P$. This is Theorem 3(2) for $R$, and part 3 follows from it as before. ∎

The long computation is still paid for in time. $\mathsf{Prove}$ runs the delegation prover once per item, and computing $`\gamma^{*}`$ now also involves computing the constants of $V_P$.

Property (P) needs no new assumption. We build the scheme from our batch argument, as [Choudhuri, Jain and Jin](https://eprint.iacr.org/2021/808) build theirs. The soundness proof follows that of the delegation tool (P) in [proof-carrying data from LWE](lwe-proof-carrying-data.md), whose computations can also read a long hashed input.

### H.1 An extracting tree

The scheme needs a hash tree whose root can be decrypted to the leaf at one hidden position. As in the tree of [Hubáček and Wichs](https://eprint.iacr.org/2014/669), the key holds encrypted directions to that leaf, and each node follows them by selecting one of the two cells below it.

A key of depth $d\le m$ is any tuple $E=(E_1,\ldots,E_d)$ of matrices in $`\mathbb{Z}_q^{(n+1)\times m}`$. In the tree over an array of $2^d$ bits, a leaf that holds $x$ has the cell $x\frac{q}{2}\iota$. A node of height $j$, above the cells $c_0$ and $c_1$, has the cell

```math
c_0+E_jG^{-1}(c_1-c_0).
```

This is $c_0$ if $E_j=0$, and $c_1$ if $E_j=G$. An array of strings of one length is treated bit position by bit position, so its root is a tuple of cells. An opening at position $p$ lists the siblings, and is accepted if recomputing the path gives the root. True openings are accepted for every key.

Let $p_j$ be the bit that says which way the path to $p$ turns at height $j$. A key *bound at* $p$ has $E_j=A_XY_j+p_jG$. Here the $Y_j$ are uniform binary $m\times m$ matrices, and the key has its own pair $(A_X,s_X)$, drawn like $(A,s)$ in Section B.1.

**Lemma (extracting tree).**

- (a) For $p$ chosen first, a key bound at $p$ is told from a uniform key with advantage at most $`\varepsilon_X=\varepsilon_{cs}+(m^2+1)\eta`$.
- (b) Under a key bound at $p$, a root that opens at $p$ to $x$ decrypts to $x$ under $s_X$.
- (c) Let $\mathsf{h}$ map $`n_{\mathsf{h}}=2^d`$ bits to the root of their tree. Under a uniform key, a collision of $\mathsf{h}$ is found with probability at most $`\varepsilon_{col}=n_{\mathsf{h}}\varepsilon_X`$.

*Proof.* (a) Making $A_X$ uniform costs $`\varepsilon_{cs}`$, by dropping $S$ from the challenge. By Lemma 2 it is then good except with probability $\eta$, and each of the $dm\le m^2$ columns of the key is within $\eta$ of uniform.

(b) Let $s_X^{\top}A_X=-e^{\top}$. The inner product of $s_X$ with the cell of a node on the path is $`\langle s_X,c_{p_j}\rangle-e^{\top}Y_jG^{-1}(c_1-c_0)`$, whatever the sibling is. The last term is at most $Bm^2$ in size. The leaf gives $x\frac{q}{2}$, and the total noise is at most $`dBm^2\le Bm(m+1)^{d_0}<q/4`$, because $d\le m$ and $d_0\ge 2$.

(c) For each $p$, the event that the output is a collision whose two inputs differ at $p$ is decided efficiently. Under a key bound at $p$ it is impossible by (b), since the root would decrypt to both bits. Apply (a) and sum over $p$. ∎

### H.2 The delegation scheme

The prover evaluates $R_0$ one gate at a time, and writes each value into a memory that it keeps under a Merkle root. Each such *step* turns one root into the next, and a batch proof vouches for all the steps. That proof is sound at only one step at a time, so the reduction has to move along the computation without losing its place. For this the prover commits to the list of steps twice, under two extracting trees. The reduction then climbs hand over hand: one tree stays bound at a step while it moves the other.

**Gates and memory.** Write $R_0$ as a circuit on inputs $\chi_0=(id,z)$, padded to a fixed length $O(n_z)$. Its gates are numbered in $[N_0]$, where $N_0=\mathrm{poly}(t_R,n_z)\ge 2$ is a power of 2, and the last gate is the output. The *entry* of a gate names its two operands, each a constant, a bit of $\chi_0$ or an earlier gate. For $`-1\le j<N_0`$, the true memory $`\mathsf{M}_j\in\{0,1\}^{N_0}`$ holds the values of the gates $0,\ldots,j$ on input $\chi_0$, and zeros elsewhere.

Let $`n_{\mathsf{h}}`$ be the least power of 2 that is at least the length of two cells and at least that of an entry. For large $\lambda$, both $\log_2N_0$ and $`\log_2n_{\mathsf{h}}`$ are at most $m$. Write $\mathsf{MT}$ for the root of a Merkle tree of depth $\log_2N_0$ over the hash $\mathsf{h}$, in which each leaf string and each pair of sibling values is padded with zeros and hashed. A path that leads to the root of an array either shows the true leaf and the true siblings, or collides with the tree of that array.

**The string.** $`\mathsf{crs}_P`$ holds the key of $\mathsf{h}$, two tree keys $E^0,E^1$ of depth $\log_2N_0$, and a string $\mathsf{crs}'$ of (BA) for $N_0$ instances, all uniform and independent. The verifier's constants are two roots: $\mathsf{r}$, the value of $\mathsf{MT}$ on the entries, and $`\mathsf{MT}(\mathsf{M}_{-1})`$, that of the blank memory.

**Steps.** A step is a string of fixed length. It holds the memory roots $\mathsf{m}$ before and $\mathsf{m}'$ after, an entry, two operand bits with NAND value $v$, and paths. It is *valid at* $j$ for $\chi_0$ if five things hold.

1. The root $\mathsf{r}$ opens at $j$ to the entry.
2. Each operand bit is the named constant or bit of $\chi_0$, or $\mathsf{m}$ opens to it at the named gate.
3. One list of siblings leads, at position $j$, from 0 to $\mathsf{m}$ and from $v$ to $\mathsf{m}'$.
4. If $j=0$, then $`\mathsf{m}=\mathsf{MT}(\mathsf{M}_{-1})`$.
5. If $j=N_0-1$, then $v=1$.

**Proofs.** A proof is $(\mathsf{t}^0,\mathsf{t}^1,\pi')$, two roots of the list of steps and a batch proof. The verifier $V_P$ runs $V_B(\mathsf{crs}',C',\pi')$ for the circuit $C'=C'[\chi_0,\mathsf{t}^0,\mathsf{t}^1]$. Instance $j$ of $C'$ takes a step $\varpi$, the step $\varpi^{-}$ before it, and openings. It checks that $\varpi$ is valid at $j$, and that each $\mathsf{t}^b$ opens under $E^b$ at $j$ to $\varpi$. For $j\ge 1$ it also checks that each $\mathsf{t}^b$ opens at $j-1$ to $\varpi^{-}$, and that the field $\mathsf{m}'$ of $\varpi^{-}$ equals the field $\mathsf{m}$ of $\varpi$.

For step $j$ the honest prover takes the roots $`\mathsf{MT}(\mathsf{M}_{j-1})`$ and $`\mathsf{MT}(\mathsf{M}_j)`$, with the true entry, bits and paths. For $\mathsf{t}^b$ it takes the root of the array of steps under $E^b$.

**Lemma (delegation).** With the uniform batch argument of Section B.2, this scheme has property (P) with

```math
\varepsilon_P\le N_0(2\varepsilon_X+2\varepsilon_i+\varepsilon_{ss}+\varepsilon_{col})+\varepsilon_X,
```

where the errors are taken for $N_0$ instances and at the adversary's size plus $\mathrm{poly}(\lambda,n_z,t_R)$. The prover is deterministic and runs in time $\mathrm{poly}(\lambda,n_z,t_R)$. The wiring of $V_P$ depends only on the lengths, and its constants are computed from $`\mathsf{crs}_P`$ and $R_0$ in time $\mathrm{poly}(\lambda,n_z,t_R)$.

*Proof.* Let $R_0(\chi_0)=1$. The arrays $`\mathsf{M}_{j-1}`$ and $`\mathsf{M}_j`$ differ at most at position $j$, where the first holds 0, so the honest steps are valid. The trees, $\mathsf{h}$ and the batch argument are total and complete for every key, so the proof is accepted for every string. Keys, steps and roots have $\mathrm{poly}(\lambda,\log N_0)$ bits, so $C'$, $`\mathsf{crs}_P`$, the proof and $V_P$ have size $\mathrm{poly}(\lambda,n_z,\log t_R)$. The prover builds $N_0$ steps, two trees and one batch proof.

For soundness, let $\mathsf{Win}$ be the event that $V_P$ accepts and $R_0(\chi_0)=0$. We trace the lie backward from the last step. For $E^b$ bound at $j$, let $`\mathsf{Bad}_j^b`$ be the event that $\mathsf{Win}$ holds, and that either $j=N_0-1$ or $\mathsf{t}^b$ decrypts to a step whose field $\mathsf{m}'$ is not $`\mathsf{MT}(\mathsf{M}_j)`$. This event is decided from the output, the string and the secret of $E^b$. Let $`\mathsf{p}_j^b`$ be its probability when the other parts of the string are uniform, and put $`\mathsf{p}_{-1}^b=0`$. Binding $E^0$ at the last step gives $`\Pr[\mathsf{Win}]\le\mathsf{p}_{N_0-1}^0+\varepsilon_X`$.

To bound $`\mathsf{p}_j^b`$, bind the other key $E^{1-b}$ at $j-1$ if $j\ge 1$, and draw $\mathsf{crs}'$ from $\mathsf{TGen}(j)$, at cost $\varepsilon_X+\varepsilon_i$. Except with probability $`\varepsilon_{ss}`$, instance $j$ of an accepted $C'$ has a witness. Then $\mathsf{t}^b$ decrypts to its $\varpi$, which is valid at $j$, and for $j\ge 1$ the root $\mathsf{t}^{1-b}$ decrypts to its $\varpi^{-}$.

Suppose that $\varpi$ starts from the true memory, $`\mathsf{m}=\mathsf{MT}(\mathsf{M}_{j-1})`$, as it must for $j=0$. If no path of $\varpi$ collides with the trees of the entries and of $`\mathsf{M}_{j-1}`$, then its entry, operand bits and siblings are the true ones. So $v$ is the value of gate $j$ and $`\mathsf{m}'=\mathsf{MT}(\mathsf{M}_j)`$, and for $j=N_0-1$ validity gives $R_0(\chi_0)=1$. Either way $`\mathsf{Bad}_j^b`$ fails. A reduction that receives the key of $\mathsf{h}$, samples the rest and decrypts $\varpi$ therefore bounds this case by $`\varepsilon_{col}`$.

If $\varpi$ starts from a wrong root, then $j\ge 1$ and $\varpi^{-}$ ends in that root, so $`\mathsf{Bad}_{j-1}^{1-b}`$ holds. That event does not need the secret of $E^b$, so we can make $\mathsf{crs}'$ and $E^b$ uniform again, at cost $\varepsilon_i+\varepsilon_X$. Hence $`\mathsf{p}_j^b\le\mathsf{p}_{j-1}^{1-b}+2\varepsilon_X+2\varepsilon_i+\varepsilon_{ss}+\varepsilon_{col}`$, and $N_0$ such moves give the bound. ∎

## I. Mergeable arguments for trapdoor languages

Until now, every true statement has had a witness whose length is capped at setup. [Brakerski, Farber Brodsky, Paneth and Solomon](https://eprint.iacr.org/2026/678) merge proofs of statements whose only witness may be their whole history. They ask instead for a *trapdoor language*, one in which membership is easy to decide given a secret. Nobody needs this trapdoor to prove, merge or verify, and it is unrelated to our simulator's.

Their example is the language of pairs of homomorphic ciphertexts, under two public keys, that encrypt the same message. A fresh pair has a short witness, the message with the encryption randomness. Pairs are merged by applying the same operation under both keys. Whatever the history of a pair, the two secret keys decide whether it is in the language.

Our recursion suits this setting, since it only asks that "good" be decidable with the key string, hold for fresh payloads and be preserved by merges. We put the trapdoor into the key string, and change the meaning of "good".

**Definitions.** We follow Section 3 of their paper. There are two families of languages. The instances that can get a fresh proof form an NP language $`\mathcal{L}_{\beta}`$, with a public parameter $\beta$ and a verifier $`V_{\mathcal{L}}(\beta,x,w)`$. The trapdoor language $`\mathcal{L}_{\mathsf{td}}^{*}`$ is decided in polynomial time by $`D^{*}(\mathsf{td},x)`$. An *instance merger* $\mathsf{IM}(\beta,aux,x_1,\ldots,x_k)$, with $k\ge 1$, outputs an instance or $\bot$, where $aux$ is an auxiliary input, possibly empty.

A map $\beta\mapsto\mathsf{td}(\beta)$ gives each parameter its trapdoor. It is *sound for $\mathsf{IM}$* if merging members of $`\mathcal{L}_{\mathsf{td}(\beta)}^{*}`$ gives a member or $\bot$, for every $aux$. It is *sound for $\mathcal{L}$* if $`\mathcal{L}_{\beta}\subseteq\mathcal{L}_{\mathsf{td}(\beta)}^{*}`$. If only the first holds, honest merges can reach an instance outside the trapdoor language, but only by starting from a fresh instance outside it. We call such an instance with its witness a *culprit*: a pair $(x',w')$ with $`V_{\mathcal{L}}(\beta,x',w')=1`$ and $`D^{*}(\mathsf{td},x')=0`$.

In a *mergeable argument* the string does not depend on $\beta$. The prover, merger and verifier take $\beta$ as an input, and are deterministic. We want five properties.

- *Completeness and merge completeness.* Honest proofs are accepted, and merging accepted proofs gives an accepted proof of the merged instance, unless that is $\bot$.
- *Depth compactness.* A merged proof is no longer than the longest of its inputs.
- *Trapdoor hiding.* A second setup takes $\mathsf{td}$, and its strings are indistinguishable from normal ones.
- *Universal trapdoor extraction.* Let the map be sound for $\mathsf{IM}$. Under the string made from $\mathsf{td}(\beta)$, an adversary's accepted proof of an instance $`x\notin\mathcal{L}_{\mathsf{td}(\beta)}^{*}`$ yields a culprit in polynomial time.
- *Universal soundness.* Let the map be sound for both $\mathsf{IM}$ and $\mathcal{L}$. Under the normal string, it is hard to get such an $x$ accepted.

Here "universal" means that no polynomial bound is placed on the depth of the merges behind $x$. In both universal properties $\beta$ is fixed before the string is drawn, and $x$ is chosen after.

We fix the arity bound $K$ at setup, as their Remark 5.1 does. We pad instances and witnesses to $n_x$ and $n_w$ bits and $aux$ to a preset length, and let $\mathsf{IM}$ output $\bot$ on more than $K$ inputs or when the merged instance would be too long. Let $t$ bound the sizes of $`V_{\mathcal{L}}`$, $`D^{*}`$ and $\mathsf{IM}$, as circuits that take $\beta$ or $\mathsf{td}$ as an input.

**The system for $\beta$.** Membership in the trapdoor language will not do as the meaning of "good", because a fresh instance may lie outside it. So we let the encrypted witness hold a candidate culprit, with $n_c=n_x+n_w$. The key string includes $\mathsf{td}$, with $\ell_t=|\mathsf{td}|$. A payload is good if $`D^{*}(\mathsf{td},x)=1`$ or if $\mathsf{Dec}(s,\mathsf{ct})$ is a culprit.

A fresh proof names itself as the candidate, and a merge passes on the candidate of its first input outside the trapdoor language. That is, the template $\psi$ outputs $`\mathsf{Dec}(s,\mathsf{ct}_j)`$ for the least $j\le k$ with $`D^{*}(\mathsf{td},x_j)=0`$, or for $j=1$ if there is none. With all $\rho_i$ binary, the two checks are these.

- $\mathsf{Base}$ checks $`V_{\mathcal{L}}(\beta,x,w)=1`$ and $`\mathsf{ct}_i=\mu_i\frac{q}{2}\iota+A\rho_i`$, for $\mu=(x,w)$.
- $\mathsf{Mrg}$ takes $k$ and $aux$ from $\xi$. It checks $1\le k\le K$, $x=\mathsf{IM}(\beta,aux,x_1,\ldots,x_k)\ne\bot$ and $`\mathsf{ct}_i=\mathsf{Ev}[\psi](y_1,\ldots,y_K,k)_i+A\rho_i`$.

The bits of $\beta$ enter all circuits and templates as constants. So the table's root is $`\gamma^{*}=\gamma^{*}(\mathsf{urs},\beta)`$, and the verifier recomputes it. The proof of $x$ is the object without $x$.

**Theorem 4 (trapdoor languages).** With all randomness set to fixed values, this is a depth-compact mergeable argument whose string and proofs have size $\mathrm{poly}(\lambda,t,K)$. Trapdoor hiding has error $`\varepsilon_{sw}\le 2\varepsilon_{cs}+(\ell_tm+2)\eta`$, universal trapdoor extraction has error $\varepsilon_S$, and universal soundness has error $`\varepsilon_S+\varepsilon_{sw}`$. With fresh randomness, Theorem 2 holds with $n_c$ in place of $n_w$.

*Proof.* Theorem 1 holds for all randomness, and all it needs from the system is that $\mathsf{Base}$ or $\mathsf{Mrg}$ accepts. All proofs have one size, by Lemma 6, and the lengths in $\mathsf{urs}$ do not depend on the value of $\beta$. The normal string is uniform and the second setup is $\mathsf{XSetup}$ with $\mathsf{td}$, so trapdoor hiding is Theorem 3(1).

Let the map be sound for $\mathsf{IM}$, and put $\mathsf{td}=\mathsf{td}(\beta)$. We show that the system is closed. If $\mathsf{Base}$ accepts, then either $`x\in\mathcal{L}_{\mathsf{td}}^{*}`$, or the pair $(x,w)$ in $\mathsf{ct}$ is a culprit. Now let $\mathsf{Mrg}$ accept, with all $y_j$ good. If $x_1,\ldots,x_k$ are all in $`\mathcal{L}_{\mathsf{td}}^{*}`$, so is $x$. Otherwise the first child that is outside holds a culprit, since it is good, and by Lemma 1 $\mathsf{ct}$ decrypts to the same one.

By Theorem 3(2), with $(\beta,\mathsf{td})$ as advice, an accepted object is good except with probability $\varepsilon_S$. So if $`x\notin\mathcal{L}_{\mathsf{td}}^{*}`$, decryption gives a culprit. This uses no bound on the size or depth of the graph of merges. If the map is also sound for $\mathcal{L}$, there are no culprits, and Theorem 3(3) gives soundness, with $E$ the event $`D^{*}(\mathsf{td},x)=0`$. The proof of Theorem 2 uses only the form of the cells. ∎

Our proofs are succinct only in the size and depth of the graph of merges. Each is longer than $K$ instances, one witness and the circuit $`D^{*}`$. The theorem gives some culprit, and does not say that it is a leaf of that graph. And the deterministic form hides nothing: once the $\rho_i$ are known, the cells $`\mathsf{ct}_i-A\rho_i`$ of a fresh proof spell out $(x,w)$.

## J. Other one-layer arguments

We began by saying that soundness alone does little for a recursive proof. For an invariant that a key decides, records make it enough. The batch argument and the outer proof together prove one layer, and a succinct argument that is adaptively sound for that layer can take their place. It needs no extractor.

Take an invariant system that is closed at the keyed pairs. For given $`(\mathsf{ek},c^{*},\mathsf{hk})`$, let $\mathcal{K}$ be the set of statements $(\gamma,y,h)$ that have a witness of one of three kinds. They are those of $\Phi$, with the batch proof replaced by what it proves.

- (i) $\xi$ with $\mathsf{Base}(y;\xi)=1$.
- (ii) $(\chi,\xi)$ with $\mathsf{Mrg}=1$, together with witnesses for all $T$ instances of $C[\gamma,h,\chi]$.
- (iii) A binary $`\rho^{*}`$ with $`c^{*}=A\rho^{*}`$.

Let $\Pi$ be a one-message argument for this relation with an efficient prover, complete for every string and all randomness. Its verifier must be a deterministic circuit, with no oracle, of size $\mathrm{poly}(\lambda,t_0,K,\delta)$. We use this verifier as $V$, let the uniform string of $\Pi$ replace $`(\mathsf{crs}_B,A_Z,k_H)`$, and put $\mathsf{xk}=\kappa$.

The soundness error $`\varepsilon_{snd}`$ is the probability that an adversary, given $\mathsf{urs}$ and $\kappa$, makes $V$ accept a statement outside $\mathcal{K}$. In this game $\mathsf{ek}$ and $`c^{*}`$ are drawn as in $\mathsf{XSetup}$, and $\mathsf{hk}$ is binding at $P(g)$ for a uniform $g$ that the adversary knows.

**Theorem 5 (soundness of one layer suffices).** With $\Pi$ in place, Theorem 1 holds, and Lemma 8 and Theorem 3(2) hold with $`\varepsilon_S=T(\varepsilon_h+\varepsilon_{snd})`$. For the systems of Sections E.1 and I, privacy follows from that of $\Pi$.

- Suppose that, for all but an $\eta$ fraction of the strings of $\Pi$, proofs from any two witnesses of any statement are within $\varepsilon_W$. Then Theorem 2 holds, with $n_c$ in place of $n_w$ and with these strings in place of good $A_Z$.
- Suppose instead that $\Pi$ is computationally witness indistinguishable with error $`\varepsilon_{WI}`$, for statements and witnesses chosen after its string. Then the simulator's advantage against efficient adversaries is at most $`2\eta+Q(\varepsilon_{WI}+(T+n_c)\eta)`$.

*Proof.* The proof of Theorem 1 exhibits a witness for $\mathcal{K}$. For soundness, draw $g$ uniformly, and let $`\mathsf{Win}_g`$ be the event that $\mathsf{Rec}=1$ and $\nu$ has index $g$. It is decided with $\kappa$, so binding $\mathsf{hk}$ at $P(g)$ costs $\varepsilon_h$. After that, $`\mathsf{Win}_g`$ puts the statement $`(\gamma^{*},y,h)`$ outside $\mathcal{K}$, although $V$ accepts it. Closure rules out a witness of kind (i), and Lemma 1 one of kind (iii). For kind (ii), closure makes $y_J$ bad, and Lemma 7 makes instance $g$ unsatisfiable.

The statistical case repeats the proof of Theorem 2. In the computational case, plant $`c^{*}=A\rho^{*}`$ with $A$ good, at cost $2\eta$. For each query the reduction knows both witnesses, so swapping to $`\rho^{*}`$ costs $`\varepsilon_{WI}`$, and Lemma 2 then applies to each cell. ∎

Lean proves the soundness bound for the same step circuit, with the two errors and the binding of the hash as hypotheses for each $g$ (`false_record_prob`). The statements on privacy are on paper only.

If LWE is subexponentially hard, our batch argument gives a $\Pi$ with negligible $`\varepsilon_{snd}`$, by the complexity leveraging of [Bradley, Waters and Wu](https://eprint.iacr.org/2023/1938) (Theorem 5.4). The prover sends the witness of $\Phi$ in the clear, so this $\Pi$ hides nothing. If a proof is accepted for a statement outside $\mathcal{K}$, then $V_B$ accepts although some instance of $C$ is unsatisfiable. The reduction guesses which one, and checks its guess by trying every witness. So $`\varepsilon_{snd}\le T(\varepsilon_i+\varepsilon_{ss})`$, with $\varepsilon_i$ taken at the adversary's size plus $`2^{|C|}\,\mathrm{poly}(\lambda,t_0,K)`$. To withstand that size, we run (BA) with a large enough power of $\lambda+|C|$ as its security parameter. The verifier is still small enough, because $C$ is fixed before $V_B$ (Lemma 6).

We know of no such $\Pi$ from the polynomial hardness of standard assumptions. Lemma 8 gets by with polynomial hardness because, once the hash binds, a break names its false instance, with evidence that the reduction can check by decrypting (Lemma 7). With a hash-based $\Pi$, the table holds the circuit of the hash function, so [the hash cannot be modeled as an oracle](../../07-recursion.md). And the theorem covers only invariants that a key decides in size $t_0$, so it does not give proof-carrying data for arbitrary distributed computations.

## K. Limits and conditions of use

### K.1 Capacity

An object is sized for the longest witness that it may carry. For some relations, a cost of this kind is forced on every scheme that extracts efficiently from an object and a key alone. To yield $k$ hash preimages, an object needs room for the bits that the hashes leave undetermined.

**Proposition 1 (capacity).** Let $\mathsf{h}$ hash $n_1$ bits to $`n_2<n_1`$ bits, with a key independent of the setup and with collision error $`\varepsilon_{cr}`$. Consider statements $(\mathsf{h}(w_1),\ldots,\mathsf{h}(w_k))$, with witness $w=(w_1,\ldots,w_k)$. Take any scheme that is complete under $\mathsf{XSetup}$ and has extraction error $`\varepsilon<1-\varepsilon_{cr}`$, in the sense of Section A and averaged over the hash key. Both errors are taken at the size of the scheme's setup, prover and extractor, plus $k$ runs of $\mathsf{h}$. Beside the statement, its objects have at least $`k(n_1-n_2)+\log_2(1-\varepsilon-\varepsilon_{cr})`$ bits.

*Proof.* Draw $w$ uniformly and make the object honestly. The extracted $w'$ is a witness except with probability $\varepsilon$, and a witness $w'\ne w$ gives a collision to a reduction that runs the setup. So $w'=w$ with probability at least $`1-\varepsilon-\varepsilon_{cr}`$. Let objects have $n_o$ bits beside the statement. For a fixed setup and hash key, $\mathsf{Ext}$ has at most $2^{kn_2+n_o}$ outputs. Since $w$ is uniform on $kn_1$ bits, the same probability is at most $2^{kn_2+n_o-kn_1}$. ∎

The bound also covers a randomized extractor, since the count holds for each value of its randomness. It says nothing about extractors that read the prover's code or its oracle queries.

### K.2 The string must come from public randomness

A party that is allowed to choose our string can plant a secret in it, and the string will still look uniform. Fixing $`c^{*}`$ to a public constant does not help, since the matrices can be rigged as well.

**Proposition 2 (planted strings).** Change a uniform string in one of the following ways, where $`\rho^{*}`$ and $\rho'$ are uniform binary vectors, and $A'$ and $`A'_Z`$ are the matrices without their last columns.

- (a) Set $`c^{*}=A\rho^{*}`$.
- (b) For a given $`c^{*}`$, set the last column of $A$ to $`c^{*}-A'\rho'`$.
- (c) Set the last column of $A_Z$ to $`A'_Z\rho'+\frac{q}{2}\iota`$.

The result is within $2\eta$ of uniform, and lets its maker produce a valid object for every $x$.

*Proof.* For (a), the distance is bounded by Lemma 2. For (b) and (c), the proof of that lemma with $m-1$ columns bounds it by $\eta^2$. In (a) and (b) the maker knows a witness of kind (iii), namely $`\rho^{*}`$ or $(\rho',1)$. In (c) the last column is a commitment that opens to 0 with $(0,\ldots,0,1)$ and to 1 with $(\rho',0)$. A prover that uses it for every entry can answer both challenges for every graph. ∎

Privacy asks less of the string. By Theorem 2(2), it needs only that the matrices $A$ and $A_Z$ are good. But the maker of a string could put a secret key behind either one, which can be noticed with advantage at most $`\varepsilon_{cs}`$, and either key defeats privacy.

With the secret $s$ behind $\mathsf{ek}$, the maker decrypts the witness of every honestly derived object, by Lemma 1. After a hop on good children the array decrypts to zeros, which shows that there was a hop but names no child. The holder of $s$ can also recompute the evaluations of a candidate call. For the true call, each published cell differs from the recomputed one by some $A\rho$, with $|\langle s,A\rho\rangle|\le Bm$. We conjecture that this test tells the true call from other candidates.

With the secret $s_Z$ alone, the maker reads the witness of an honest outer proof. Any repetition with $\epsilon_i=1$ shows $\varphi_i$, and $\mathsf{Dec}(s_Z,\Gamma_i)=M_i$. There is such a repetition except with probability $`\varepsilon_{ci}`$, since $f(\Gamma)$ is all zero for an honest proof. The witness holds $w$ for a fresh object, and for a hop it holds $\alpha$ and every child's $(y_j,h_j)$.

Our theorems take the whole string to be truly random, and do not cover one that a hash expands from a short seed.

### K.3 Joining lists by concatenation

To join independent facts, we do not need a hop with several children. Keep one object for each item, and rerandomize them all whenever the list changes hands.

Precisely, take the scheme for the list relation with $K=1$, $`k_{\mathrm{max}}=1`$ and the maps rerandomize and hide, with its errors $\varepsilon_U$ and $\varepsilon_S$. A *list object* is a tuple $(o_1,\ldots,o_k)$, where $o_i$ has the one-item statement $x_i$, and it is valid if all the $o_i$ are. $\mathsf{Prove}$ proves each item. Each of the four maps collects the items of its inputs, drops those that are projected away, runs $\mathsf{Maul}$ once on each other item with fresh randomness, and sorts.

**Proposition 3 (AND needs no arity).** For list objects, with no cap on $k$ or on the number of inputs, valid calls give valid outputs. For all but a $3\eta$ fraction of strings, the output of every valid call is within $k\varepsilon_U$ of $\mathcal{D}(x_1)\times\cdots\times\mathcal{D}(x_k)$. The extraction error is $\varepsilon_S$, and the size is $k$ times that of one object.

*Proof.* $R$ is a conjunction over items, so a valid call splits into $k$ valid one-item calls, and Theorem 1 applies to each. Given the inputs, the $k$ outputs are independent, and each is within $\varepsilon_U$ of $\mathcal{D}(x_i)$ by Theorem 2(1), so the distances add. The product distribution and the length depend only on the string and the statement. If the decrypted list is not a witness, some $o_i$ is valid and bad, so Theorem 3(2) applies once. ∎

Asymptotically this is also the smaller form. A single object for the whole list has $`T\ge N^2\ge(k_{\mathrm{max}}n_z)^2`$, when the reduction to Hamiltonicity spends a node on each input wire of $\Phi$. So it grows faster in the capacity than a list object does in its length, though we do not know which is smaller for a moderate number of items. Arity above 1 earns its place in Theorem 4, and for maps that fold $K$ witnesses into one of $n_w$ bits.

### K.4 Repeated randomness

A wallet that is restored from a backup, or cloned, may use the same randomness twice. In our scheme this can reveal witnesses.

**Proposition 4 (repeated randomness).** Fix any string.

- (a) Two calls of $\mathsf{Prove}$ with the same randomness and witnesses $w,w'$ share their array $D$, and show $w\oplus w'$.
- (b) Two runs of $`\mathsf{P}_Z`$ with the same randomness and challenges $\epsilon\ne\epsilon'$ show both of their witnesses.

*Proof.* (a) $D$ is part of the randomness, and $`\mathsf{ct}_i-\mathsf{ct}'_i=(w_i-w'_i)\frac{q}{2}\iota`$.

(b) Say $\epsilon_i=0$ and $`\epsilon'_i=1`$. The first proof shows $M_i$, and the second shows the common permutation $\varphi_i$. The entries of $`\Gamma_i-\Gamma'_i`$ are $`(M_i[j,k]-M'_i[j,k])\frac{q}{2}\iota`$, which gives $`M'_i`$. Applying $\varphi_i^{-1}$ gives both cycles, and hence both witnesses. ∎

[A script](../../code/recursion/self-incriminating-recursion/repeated_coins.py) runs the attack in (b) at a toy size.

One hop uses more than $Tm$ random bits, so a caller would expand them from a key in any case. The remedy is to put the whole call into that expansion, so that the randomness repeats only when everything else does. The *context* of a call is an injective encoding of

- the string and the numbers $K$ and $T$;
- the circuits of the invariant system with all their constants, which include $\beta$ in Section I and Corollary 2;
- a name for the software build;
- the algorithm's name and all its inputs.

Let $\mathsf{PRF}$ be a pseudorandom function that maps a key, a nonce and a context to all the randomness of the call. Let $`\varepsilon_{prf}`$ be its error against adversaries that also run the following game, in which chosen nonces and shared keys model rollback, restores and clones.

**Game with seeded randomness.** Draw $\mathsf{urs}$, the bit $b_0$ and $n_k$ secret uniform keys. An efficient adversary makes $Q$ queries. Each query has two sides, and each side is a triple (key index, nonce, valid call), with both calls for one statement. The answer is the output of side $b_0$, run with randomness from $\mathsf{PRF}$. A repeated triple gives a repeated answer, so both sides must repeat in the same pattern: a query is refused unless, for every earlier query, the two triples on side 0 are equal exactly when those on side 1 are. The adversary may also see $\mathsf{PRF}$, under any of the keys, on any context with another string, other numbers, other circuits or constants, or another build.

**Lemma 9 (seeded randomness).** In this game, the adversary's output probabilities for the two bits differ by at most $`2n_k\varepsilon_{prf}+2\eta+Q\varepsilon'_U`$. Theorems 1 and 3 are unchanged.

*Proof.* For each bit, replace the $n_k$ keyed functions by independent random functions, at cost $`n_k\varepsilon_{prf}`$. The reduction can run the game, since the validity of calls and refusal are decided efficiently. Now a new triple gets fresh uniform randomness, and the extra values that the adversary sees are independent of it. A repeated triple returns the earlier object, and by the refusal rule it repeats the same earlier queries on both sides. So an adversary for the unlinkability game of Section A simulates both cases, by storing answers and sampling the extra values. Apply Theorem 2(2). Theorem 1 holds for all randomness, and Theorem 3 does not refer to that of honest parties. ∎

For the list objects of Proposition 3, the context must hold the whole call on lists, and one output of $\mathsf{PRF}$ supplies the randomness for all items. The same proof applies, with $Q$ counting items.

The algorithms now keep only a key, and a rollback or a clone can at worst repeat a call and emit the same object twice. The price is that privacy is computational: whoever learns the key and the nonce can test a candidate call. A wallet may derive the key from its seed, provided that the key stays pseudorandom given all witnesses, so no witness may hold the seed.

### K.5 Relations chosen after the string

We fixed the relation before drawing the string, but an application will want to change its relation and keep the string. Universal circuits allow this, because the reduction needs to know only the wiring in advance.

**Corollary 2 (relations chosen after the string).** Let $R,F_x,F_w$ be universal circuits for size $t$, with a description $\beta$ that enters all circuits and templates as constants, so that $`\gamma^{*}=\gamma^{*}(\mathsf{urs},\beta)`$. Theorems 1 and 2 hold for every $\beta$, with one exceptional set of strings. An adversary given $(\mathsf{urs},\mathsf{xk})$ outputs a witness-preserving $\beta$, and an object that is valid and bad for $\beta$, with probability at most $\varepsilon_S$. Theorem 3(3) holds if $E$ implies that $\beta$ is witness-preserving.

*Proof.* Universal circuits have size $\mathrm{poly}(t)$, so Lemma 6 holds, and the wiring, $T$, $N$, $|C|$ and $P(g)$ do not depend on $\beta$. Theorems 1 and 2 do not use closure, and the exceptional set depends only on $`(A,c^{*},A_Z)`$.

In Lemma 8, let $\mathcal{X}$ also output $\beta$, and bound the event that $\mathsf{Rec}=1$ and $\beta$ is witness-preserving. Closure holds on this event, and is used only to place it inside the event $H(\Gamma)=f(\Gamma)$ or some $`\mathsf{Win}_g`$. Those are decided efficiently for any $\beta$. The circuit $f$ ignores $\Phi$, binding holds for every root, Lemma 7 holds for every $\beta$, and $`\varepsilon_{ss}`$ allows $C$ to be chosen after the string. The proofs of Theorem 3(2) and (3) then go through as before. ∎

All the children of a hop must be valid for the hop's own $\beta$, so this does not carry objects from one relation to another.

### K.6 What is left to the application

Statements stay public. Sorting removes the order in which items were merged, but a choice of mask could still mark an object, so consensus must fix one mask for released objects. Then only the public bits and the number of items show. If two items must share a hidden value, $R$ needs a clause that compares them, which Proposition 3 does not cover.

The network's name must be a constant of the circuits or part of $x$, or objects can be replayed across networks. An object that is kept off chain and lost can be rebuilt only if its witness or its children can.

Finally, soundness is only computational. Under almost every uniform string, valid objects for false statements exist, by witness (iii). By Theorem 1, anyone who came by one could continue it through any number of hops.

## L. How large an object is

The noise condition in our proof of correctness already puts the scheme far out of practical reach. Take $n+1\ge 2^{10}$, as a placeholder rather than a security estimate. The circuit for one gate in Section C reads all $na$ bits of $r$, so its depth is $d_0\ge\log_2(na)$. The noise condition then forces $a-2>\log_2(na)\log_2(m+1)$, which means that the modulus has $a\ge 376$ bits.

The encrypted key $S$ has $3((n+1)a)^3$ bits. Only a third of the columns of $G$ are nonzero modulo $q$, and $\mathsf{Ev}$ needs only the matching third of $S$, so we count just that third. From there the sizes multiply, as sizes.py in [the page's code](../../code/recursion/self-incriminating-recursion/) computes ([output](../../code/recursion/self-incriminating-recursion/sizes.out)).

| Quantity | Why | More than |
|-|-|-|
| A cell | It has $(n+1)a$ bits | $2^{18.5}$ bits |
| The string | It holds those $((n+1)a)^3$ bits of $S$ | $2^{55.6}$ bits |
| The graph's size $N$ | Those bits are wires of $\Phi$, and the reduction to Hamiltonicity spends at least one node per wire | $2^{55.6}$ nodes |
| The array's length $T$ | A record has a wire for each bit of an outer proof, which has $N^2$ cells per repetition | $2^{129.8}$ cells |
| An object | It carries all $T$ cells | $2^{148.4}$ bits |

This ignores the batch argument, the hash and the $L$ repetitions, so the true sizes are far larger. An outer proof that committed to $N$ cells in place of $N^2$ would still leave $T>2^{74}$ and objects above $2^{92}$ bits. An object must carry its whole array, because the proof of Theorem 3(2) decrypts it.

Security asks for more again. At $n=1023$ the noise condition forces $q/\sigma>2^{375}$, and a larger ratio as $a$ grows. By [the formula for the primal attack](../../conventions.md#the-two-formulas), block size 50 then recovers $r$ from $A$ for every $a\le 3000$, so the parameters of the table, with $a=376$, are not secure. For that attack to need block size 624, as it does for ML-DSA-65, a cell must have more than $2^{24.5}$ bits, whatever $n$ is. The same count then gives $T>2^{171}$ and objects above $2^{196}$ bits.

To guarantee an extraction error of $2^{-128}$, our bound also needs each of $\varepsilon_h$, $\varepsilon_i$ and $`\varepsilon_{ss}`$ to be smaller than that by the factor $T$, against adversaries larger than $T$. Even an honest prover takes more than $2^{128}$ steps, so the theorems are to be read asymptotically. With true randomness the privacy error is no obstacle, since $\eta\le 2^{-192512}$ already at the parameters of the table.

By contrast, the prototype of our [hash-based recursion](../zero-knowledge/unlinkable-reproofs.md) makes proofs of 109 kB for a toy application. But its recursive soundness is unproved, and a condition on its circuit that its unlinkability needs is only tested.

## M. The Lean model

[The Lean files](../../lean/recursion/self-incriminating-recursion/) model the tables, claims and records of Section E.2, the three templates, an instance of the step circuit with the checks (O) to (C), and steps 2 to 5 of $\mathsf{Maul}$. Decryption, the hash, the verifier $V$ and the three circuits of the invariant system are abstract. So are the evaluations of the templates, which are functions of the public bits alone, and Lemma 1 is the hypothesis that they decrypt to the templates' outputs. Three more facts are hypotheses: true openings are accepted, the wires are laid out as in Section E.2, and the two output wires compute $V$ and $`\mathsf{Rec}_2`$. The entries in the model are the canonical ones. Lean proves that a claim on any five fields, opened to their canonical form, is violating if and only if the model's claim is (`viol_canon`).

In this model Lean proves Lemma 5, Lemma 7, the completeness of the instances in Theorem 1, the invariant of Section G, the step in Theorem 3(2), the closure of the system for $R$, and the bounds of Lemma 8 and Theorem 5 from the errors of the tools. The one instance that is shown to meet the hypotheses is a toy, with 128 wires and a one-bit key. In it the second part of Lemma 7 fails if the hash does not bind, or if no child is bad. The other results, the reductions to the tools and all running times are on paper only.

## N. Related work

**Merging from LWE.** Several schemes avoid our circular assumption, at the price of proofs that grow with the depth. [Devadas, Goyal, Kalai and Vaikuntanathan](https://eprint.iacr.org/2022/1236) merge batch arguments for NP, adding $\mathrm{poly}(\lambda)$ bits at each hop (their Theorem 1.3). [Paneth and Pass](https://eprint.iacr.org/2026/662) merge proofs of deterministic computations, with size linear in the depth. [Brakerski, Farber Brodsky, Paneth and Solomon](https://eprint.iacr.org/2026/678) do the same for trapdoor languages, and reach polylogarithmic size for chains (their Theorem 1.7). Their reduction follows the first input outside the trapdoor language, chosen under encryption (their Section 1.2.1), as our hops follow the first bad child. [Afshar et al.](https://eprint.iacr.org/2024/1806) build homomorphic proofs that are unlinkable, and grow with each evaluation. The notion is due to [Ananth, Deshpande, Kalai and Lysyanskaya](https://eprint.iacr.org/2019/732), who build such proofs from pairings.

**Merging from stronger tools.** From obfuscation, Brakerski, Farber Brodsky, Paneth and Solomon get proofs whose size does not depend on the depth, and [Datta et al.](https://eprint.iacr.org/2025/1546) and [Jain, Mathialagan and Waters](https://eprint.iacr.org/2026/2219) get short proofs for long chains of steps, which in the last paper are deterministic. [Chakraborty et al.](https://eprint.iacr.org/2025/311) start from SNARKs and a new kind of one-way function, and build proofs that can be transformed to any depth without growing. Theorems 1 to 4 use neither obfuscation nor SNARKs.

**Ingredients.** Hashing an encrypted array and batch-proving it gate by gate is the "encrypt-hash-and-BARG" paradigm of [Jin, Kalai, Lombardi and Vaikuntanathan](https://doi.org/10.1145/3618260.3649770), which [Jin, Kalai, Lombardi and Mathialagan](https://eprint.iacr.org/2024/2015) describe (Section 2.1) and extend. Homomorphic evaluation that is exact on arbitrary ciphertexts follows [Hubáček and Wichs](https://eprint.iacr.org/2014/669) and [Micciancio](https://eprint.iacr.org/2024/1545), who calls it fully composable.

Our tournament is a *predicate-extractable hash*, one from whose root a trapdoor recovers an entry that a hidden predicate selects. The notion comes from the batch arguments for monotone policies that [Brakerski et al.](https://eprint.iacr.org/2023/1050) built in 2023. Forms of it are developed by [Nassar, Waters and Wu](https://eprint.iacr.org/2023/1967), by [Farber Brodsky, Choudhuri, Jain and Paneth](https://eprint.iacr.org/2024/899), by [Yang, Yu and Susilo](https://eprint.iacr.org/2026/1756), and by [Brakerski, Farber Brodsky, Paneth and Solomon](https://eprint.iacr.org/2026/678) (Appendix A.1).

**Barriers.** The barriers of [Gentry and Wichs](https://eprint.iacr.org/2010/610) and of [Chen and Jin](https://eprint.iacr.org/2026/1144) concern short proofs and short reference strings. They do not apply here, since our proof and our string are each longer than an instance, a witness and a trapdoor. Our own [barriers for rerandomizing proofs](../zero-knowledge/rerandomising-proof-barriers.md) do not exclude the scheme either, since it simulates and extracts under planted strings. For such a scheme, Theorem 4 of that page derives only public-key encryption, which LWE gives.

**In these notes.** [Ranked records](../systems/ranked-records-ledger.md) rerandomize without circular security. They cover maps that copy, hide or drop items, though not maps that compute on hidden witnesses. They also give the merges of Theorem 4, against adversaries without the extraction key.

Two more pages extract one faulty step from a distributed computation. Given an index batch argument, Theorem 18 and Corollary 20 of [the page on fault extraction](fault-extracting-pcd.md) give merges like those of Theorem 4, with proofs that are only polylogarithmic in the size of $`D^{*}`$, from a trusted setup and another circular assumption. Theorems A1 and A2 of [proof-carrying data from LWE](lwe-proof-carrying-data.md), given the tools cited there, extract such a step without circular security.
