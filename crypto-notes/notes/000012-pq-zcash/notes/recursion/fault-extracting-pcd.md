# Proof-carrying data from lattices, by extracting a single fault

Can proofs be merged again and again without growing, under lattice assumptions and with no random oracle? The usual security argument for recursive proofs recovers the whole history below a proof, and practical systems assume that this can be done. We ask for much less. If a history ends in a false claim, then somewhere in it a single step took true claims to a false one. We call that step a *fault*. A short proof has no room for a history, but it has room for one step, and provers can pass that step along under homomorphic encryption without needing to know which step it is.

The main result (Theorem 18) is a system whose proofs have a fixed length at any depth, and whose security proof uses a trapdoor to turn a proof of a false claim into a fault. It rests on learning with errors (LWE) and a circular form of it. The price is that truth must be decided by a circuit of bounded size, fixed before a trusted setup, though that circuit may hold secrets that no prover or verifier knows. Two further systems do without the circular assumption, at a depth fixed at setup, and [a companion page](lwe-proof-carrying-data.md) does without it at any depth, with larger polynomials. The three systems here show their last step in the clear. All of these are feasibility results, far from practical (Section 9), and none of [our designs for a shielded ledger](../../11-designs.md) uses them.

## 1. The merging problem

In [Tachyon](../../01-tachyon.md), the proposed next protocol of Zcash, wallets make proofs. Strangers, who share no secret with the wallets, then merge those proofs into one by recursion over curves. [The chapter on recursion](../../07-recursion.md) describes this job. Its general form is *proof-carrying data* (PCD), which [Chiesa and Tromer](https://conference.iiis.tsinghua.edu.cn/ICS2010/content/papers/25.html) (2010) introduced and [Bitansky, Canetti, Chiesa and Tromer](https://eprint.iacr.org/2012/095) built from recursive proofs. A computation is spread over many parties. In each *step*, a party receives some messages with their proofs, computes a new message, and sends it on with a short proof. A fixed *predicate* says which steps are legal, and nobody stores the whole computation.

Our prototypes that merge [with hashes](../systems/recursive-design.md) and [with lattices](../systems/lattice-folding-build.md) compute their challenge hash inside a circuit. That takes them out of the random-oracle model, so they assume that witnesses can be extracted from their proofs. Here we see what can be proved without such an assumption.

### One step is enough

Divide the messages into *good* and *bad*, and suppose that a circuit, the *decider*, tells them apart. What we want to learn from a proof is that its message is good.

For a toy example, let the messages be integers modulo a product $N$ of two primes. A party may start from a square whose root it knows, or multiply two messages that it has received. The good messages are the squares. The decider recognizes them with the factors of $N$, which provers and verifiers are not given.

A *fault* is a legal step whose output is bad and whose inputs, if it has any, are all good. Every history of a bad message contains one: start at that message, and walk back along bad inputs until there are none. The toy example has no faults at all, since a product of squares is a square.

The property that we prove is *fault extraction* (Definition 5), modeled on the trapdoor extraction of [Brakerski, Farber Brodsky, Paneth and Solomon](https://eprint.iacr.org/2026/678). Given the decider, one can make parameters that look like the real ones and come with a trapdoor. If an efficient adversary then proves a bad message, the trapdoor finds a fault in the proof, even if the adversary holds the trapdoor too. So if faults do not exist, or are hard to find even with the decider in hand, then proofs of bad messages are hard to find (Lemma 6).

### Carrying the step along

We want every proof of a bad message to contain a fault. To see how, imagine first that everyone could run the decider. A verifier could then simply test the message, but we will arrange the proof in a way that still works once the decider is encrypted.

A proof consists of two *records*. A record describes one step, and gives the step's output and each of its inputs a bit, the *flag*, which means "something went wrong before this message". The first record describes the step just taken. The second is kept as evidence of what went wrong. The verifier checks that the step just taken is legal, and that its output's flag meets two conditions:

1. If the step has inputs, the flag is 1 exactly when some input is bad or has flag 1.
2. The flag is 1 exactly when the second record is a *violation*: a record of a legal step that meets condition 1, whose output is bad and yet has flag 0.

Now take a proof of a bad message. If its flag is 0, then its first record is a violation. If its flag is 1, then its second record is a violation, by condition 2. And a violation has only good inputs, by condition 1, so its step is a fault. We have found a fault by reading two records, however deep the history was.

An honest prover can always meet both conditions. An input's proof contains a violation exactly when that input is bad or has flag 1. So the prover looks through the records in its inputs' proofs, and keeps as its evidence the first violation, or any of these records if there is none.

Since the decider may be secret, all of this has to move under homomorphic encryption. The flags and the second record become ciphertexts. The parameters hold an encrypted string of zeros, which the security proof replaces by an encrypted description of the decider. They also hold the secret key, encrypted under its own public key, because testing an encrypted record means decrypting the flag inside it while still under encryption. This is where the circular assumption enters.

Each of the two conditions now gives a way to compute the flag under encryption. The two results are in general different strings, and the verifier cannot see that their plaintexts agree. So it checks condition 2 by recomputing the flag, and the prover adds to its record a short proof of condition 1. That proof comes from a *batch argument*, which proves many small statements at once and can be built from LWE. A violation then shows a fault, unless it holds a proof of a false statement.

There seems to be a loop here. The circuit that recognizes violations must verify this short proof, and the proof is made from evaluations of that same circuit. The loop closes because the proof's verifier is only polylogarithmic in the size of the circuit, and so fits inside it.

The ingredients draw on the work of Brakerski, Farber Brodsky, Paneth and Solomon, of [Yang, Yu and Susilo](https://eprint.iacr.org/2026/1756), and of [Brakerski et al.](https://eprint.iacr.org/2023/1050), as Sections 5 and 9 describe.

### Three systems

In all three systems a prover succeeds on any accepting proofs of its inputs, whoever made them, which is what merging by strangers needs.

- **Any depth, from circular LWE** (Theorem 18, with the encryption scheme of Theorem 49). This is the system just described. It serves every predicate, and deciders up to a size fixed at setup. A history may be any directed acyclic graph with a bounded number of inputs to each step. Proofs grow with the data of one step, and not with the depth.
- **A depth fixed at setup, from LWE** (Theorem 34 and Corollary 35). Each secret key is encrypted under the next key of a chain. Every message shows a *height* of at most $D$, which rises at each step, and each height uses a further block of keys. For security parameter $\lambda$, proofs have length $\operatorname{poly}(\lambda,\log D)$ and parameters have length $D\cdot\operatorname{poly}(\lambda,\log D)$. These polynomials depend on the predicate and on the size of the decider.
- **Algorithms that do not depend on the decider** (Theorem 38 and Corollary 39). In the first two systems, provers and verifiers evaluate a circuit at least as large as the decider under encryption. The third covers deciders of every polynomial size with the same algorithms, for steps with at most two inputs and a depth fixed at setup. It assumes a *rate-1* batch argument (Definition 36), whose proof for two statements is about as long as one witness, plus a fixed overhead. Its proofs grow with the bound on the depth, and its extraction is weaker (Definition 7). For messages of height up to $\bar{h}$, the probability of finding a fault may fall by a factor $2^{\bar{h}}$, which is polynomial only at logarithmic height.

On this page *LWE* means Assumption 41, and *circular LWE* means Assumption 42, the quadratic circular form of decision LWE from [Micciancio and Vaikuntanathan](https://doi.org/10.1007/978-3-031-57728-4_10) (2024). Roughly, it says that LWE stays hard given encryptions, under the secret, of the pairwise products of the secret's own bits. Both are stated in dimension $\lambda$, with modulus $q=O(\lambda^3\log^3\lambda)$, for one efficiently samplable error distribution bounded by $2\lambda$ (Definition 40). Each is taken together with LWE at the parameters that the batch argument of Theorem 12 needs, which is a separate assumption.

The proofs are written for classical adversaries. Every reduction runs the adversary once, so the results also hold against quantum adversaries when the assumptions and the batch arguments do (Proposition 51).

## 2. Definitions

The security parameter is an integer $\lambda\ge 2$, which all algorithms receive in unary and which we usually omit. Lengths, arities, sizes of circuits and bounds on depths and heights are polynomially bounded functions of $\lambda$. Those on which an algorithm depends are computable in polynomial time from $1^{\lambda}$ (for the lengths in Definition 11, from $1^{\lambda}$, $1^M$ and $1^S$). Adversaries are non-uniform families of probabilistic circuits of polynomial size, and two distributions are *indistinguishable* if every adversary tells them apart with only negligible advantage. Statements are asymptotic where no error term is written out, and $\log$ is the logarithm to base $2$.

A *gate* is any function $`g:\{0,1\}^2\to\{0,1\}`$. Besides $\mathrm{AND}$, $\mathrm{OR}$ and $\mathrm{XOR}$ we use the projection $`\mathrm{pr}_1:(v,v')\mapsto v`$. A *circuit* consists of input wires and of gates, each with two ordered operand wires, which may coincide. Constants are gates too. The *size* of a circuit is the number of its wires, and the *depth* of a wire is the largest number of gates on a path that ends in it. The families of circuits in our constructions are generated by polynomial-time algorithms. An algorithm that is defined on bits or on single strings is applied to tuples componentwise, and $X[p]$ is the $p$-th component of $X$.

### Steps, histories and proofs

Formally, a legal step is a tuple that the predicate accepts, and a history is a graph of such steps.

**Definition 1 (compliance predicate).** A *compliance predicate* $\mathbb{C}$ has a message length $`n_{\mathrm{z}}`$, an *arity* $r\ge 1$, a local-data length $`n_{\mathrm{w}}`$ and an index length $`n_{\beta}`$. It is a family of circuits of size at most $|\mathbb{C}|$ that decides, for an *index* $`\beta\in\{0,1\}^{n_{\beta}}`$, which of the tuples

```math
\nu=(z;\,z_1,\ldots,z_m;\,w),\qquad 0\le m\le r,\quad z,z_1,\ldots,z_m\in\{0,1\}^{n_{\mathrm{z}}},\quad w\in\{0,1\}^{n_{\mathrm{w}}},
```

are *compliant tuples* of $`\mathbb{C}_{\beta}`$. The circuits also read the number $m$, and zeros in place of missing inputs. The strings in $`\{0,1\}^{n_{\mathrm{z}}}`$ are called *messages*. We call $z$ the *output* of $\nu$, $z_1,\ldots,z_m$ its *inputs*, and $w$ its *local data*. A compliant tuple without inputs is a *source*.

The index holds data that are fixed before the public parameters are generated, such as public keys. In the toy example the index is the modulus $N$, and the local data of a source is a square root.

**Definition 2 (transcripts).** A *transcript* of $`\mathbb{C}_{\beta}`$ is a finite directed acyclic graph with labeled vertices. The label of a vertex $v$ consists of a message $z_v$, a string $w_v$ and an ordered list $v_1,\ldots,v_m$ of the predecessors of $v$, where $m\ge 0$ and each predecessor occurs at least once. The tuple $`(z_v;z_{v_1},\ldots,z_{v_m};w_v)`$ must be a compliant tuple of $`\mathbb{C}_{\beta}`$. The graph is a transcript *of* each $z_v$.

The *depth* of a vertex is $`\operatorname{dp}(v)=\max\{0,1+\operatorname{dp}(v_1),\ldots,1+\operatorname{dp}(v_m)\}`$. Its *tree size* is $\operatorname{ts}(v)=1+\operatorname{ts}(v_1)+\ldots+\operatorname{ts}(v_m)$, the number of vertices of the tree into which the transcript unrolls from $v$. The depth and the tree size of a transcript are the largest values for its vertices.

The tree size can be exponential in the number of steps, as when every step uses the previous message twice.

**Definition 3 (PCD system).** A *PCD system* for $\mathbb{C}$ consists of three polynomial-time algorithms:

- a probabilistic *generator* $\mathbb{G}(1^{\lambda})$, which outputs *public parameters* $\mathsf{pp}$;
- a deterministic *prover* $\mathbb{P}(\beta,\mathsf{pp},\nu,(\Pi_1,\ldots,\Pi_m))\to\Pi$;
- a deterministic *verifier* $`\mathbb{V}(\beta,\mathsf{pp},z,\Pi)\in\{0,1\}`$.

A string $\Pi$ with $\mathbb{V}(\beta,\mathsf{pp},z,\Pi)=1$ is an *accepting proof* for $z$. We require one condition.

- **(Completeness)** For every $\beta$, all $\mathsf{pp}$ in the support of $\mathbb{G}$, every compliant tuple $\nu=(z;z_1,\ldots,z_m;w)$ of $`\mathbb{C}_{\beta}`$ and *all* accepting proofs $\Pi_i$ for $z_i$, $i\le m$, the string $\mathbb{P}(\beta,\mathsf{pp},\nu,(\Pi_1,\ldots,\Pi_m))$ is an accepting proof for $z$.

The system has *fixed proof length* $`n_{\Pi}(\lambda)`$ if all accepting proofs have $`n_{\Pi}(\lambda)`$ bits.

A system is for one predicate, with a fixed arity and fixed lengths. The definition asks for neither knowledge soundness nor fast verification. Nor does it ask for zero knowledge, and our systems have none (Section 9). We state the proof length for each system, and our notion of security is fault extraction.

With a fixed proof length, a merged proof is no longer than the proofs that went into it. Brakerski, Farber Brodsky, Paneth and Solomon call this *depth-compactness* (their Definition 3.3). We may then assume that $\mathbb{P}$ never outputs more than $`n_{\Pi}`$ bits, since a longer output is not an accepting proof and can be truncated. So polynomially many nested applications of $\mathbb{P}$ take polynomial time on all inputs. If a bound on the depth is fixed at setup, then even proofs that grow with the depth can be padded to a fixed length, and what matters is how $`n_{\Pi}`$ depends on that bound.

### Faults and their extraction

**Definition 4 (good messages and faults).** A *decider* is a circuit $G$ with $`n_{\mathrm{z}}`$ input wires and one output wire. A message $z$ is *good* if $G(z)=1$, and *bad* otherwise. A *fault*, or $G$-fault, of $`\mathbb{C}_{\beta}`$ is a compliant tuple of $`\mathbb{C}_{\beta}`$ whose inputs are all good and whose output is bad.

Every transcript of a bad message contains a fault, at any vertex of least depth among those with a bad message (compare Section 2.1 of [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646)). So if there are no faults, every message in every transcript is good. We assume no relation between $G$ and $\mathbb{C}$, however, so that the definitions also serve predicates whose faults exist but are hard to find.

The decider is not an algorithm of the system, and the generator, the prover and the verifier never receive it. It appears only in the analysis, where a second generator hides it in the parameters.

**Definition 5 (fault extraction).** A PCD system for $\mathbb{C}$ has *fault extraction* for deciders of size at most $\bar{s}$ if it has two further polynomial-time algorithms. One is a probabilistic *trapdoor generator* $`\mathbb{G}_{\mathrm{td}}(1^{\lambda},G)\to(\mathsf{pp},\mathsf{td})`$, where the *extraction trapdoor* $\mathsf{td}$ contains $\mathsf{pp}$ and $G$. The other is a deterministic *extractor* $\mathbb{E}$. For all sequences of deciders $G$ of size at most $\bar{s}(\lambda)$ and of indices $\beta$, they must meet two conditions.

- **(Trapdoor hiding)** The public parameters $\mathsf{pp}$ output by $\mathbb{G}$ and by $`\mathbb{G}_{\mathrm{td}}(G)`$ are indistinguishable.
- **(Extraction)** Every adversary that receives $`(\mathsf{pp},\mathsf{td})\gets\mathbb{G}_{\mathrm{td}}(G)`$ has only a negligible probability of outputting a bad message $z$ with an accepting proof $\Pi$ such that $\mathbb{E}(\beta,\mathsf{td},z,\Pi)$ is not a fault of $`\mathbb{C}_{\beta}`$.

The order of choices matters: in this definition the index and the decider come first, and cannot depend on the parameters. Together, the two conditions give soundness under the real parameters.

**Lemma 6 (soundness with respect to a decider).** Let a PCD system have fault extraction for deciders of size at most $\bar{s}$. Let a pair $(\beta,G)$ of an index and such a decider be drawn from a distribution under which faults are hard to find: every adversary that receives $(\beta,G)$ outputs a $G$-fault of $`\mathbb{C}_{\beta}`$ with only negligible probability. Then every adversary that receives $(\beta,G)$ and $\mathsf{pp}\gets\mathbb{G}$ outputs a bad message with an accepting proof with only negligible probability.

*Proof.* Let $\mathcal{A}$ be such an adversary, and fix $(\beta,G)$. A circuit of polynomial size can tell, from $\mathsf{pp}$ and the output of $\mathcal{A}$, whether $\mathcal{A}$ has produced a bad message with an accepting proof. So by trapdoor hiding, the probability of this event changes by a negligible amount if $\mathsf{pp}$ comes from $`\mathbb{G}_{\mathrm{td}}(G)`$. By extraction, applied to the adversary that ignores $\mathsf{td}$, the extractor then outputs a fault, except with negligible probability. Both negligible bounds hold for the pairs $(\beta,G)$ that maximize the respective quantity for each $\lambda$, and hence uniformly for all pairs.

Now consider the adversary that, given $(\beta,G)$, draws $`(\mathsf{pp},\mathsf{td})\gets\mathbb{G}_{\mathrm{td}}(G)`$, runs $\mathcal{A}$ and outputs $\mathbb{E}(\beta,\mathsf{td},z,\Pi)$. Up to a negligible amount, it finds a fault at least as often as $\mathcal{A}$ succeeds. ∎

The adversary in this lemma has no oracle, and knows nothing of the generator's randomness. In Definition 5 extraction holds against a holder of $\mathsf{td}$, but trapdoor hiding does not. So under the real parameters of our systems we prove nothing against a party that kept a secret key, or the randomness of the batch argument's setup. Lemma 5 of our [directed transitive signatures](../signing/directed-transitive-signatures.md) adds an oracle, which runs from further data drawn before $\mathsf{pp}$. In that form one setup serves $k$ pairs $(\beta,G)$ that are drawn before it, at a loss of a factor $k$, if each pair's faults are hard to find given all the pairs.

In our systems only the decider has to come first. Their parameters do not depend on $\beta$, and the reductions in Theorems 18, 34 and 38 use $\beta$ only to compute on the adversary's output. So these theorems also hold if the adversary names $\beta$ together with its proof. Where the lemma applies to these systems, it then holds for such an adversary too, provided that a $G$-fault is hard to find for an index of the finder's own choice.

Our third system meets a weaker notion, in which the extractor need only succeed in a fraction of the cases where the adversary does.

**Definition 7 (extraction loss).** Let $\mathcal{X}$ be a polynomial-time decidable set of messages. A PCD system for $\mathbb{C}$ has *fault extraction with loss* $\rho\ge 1$ for deciders of size at most $\bar{s}$ on $\mathcal{X}$ if there are algorithms $`\mathbb{G}_{\mathrm{td}}`$ and $\mathbb{E}$ with the syntax of Definition 5, which may depend on $\mathcal{X}$, such that the following holds. For all sequences of such deciders $G$ and of indices $\beta$, and for every adversary, there is a negligible function $\varepsilon$ with

```math
\Pr_{\mathsf{pp}\gets\mathbb{G}}[\,Q\,]\le\rho\cdot\Big(\Pr_{(\mathsf{pp},\mathsf{td})\gets\mathbb{G}_{\mathrm{td}}(G)}\big[\,Q\;\text{ and }\;\mathbb{E}(\beta,\mathsf{td},z,\Pi)\;\text{ is a fault of }\;\mathbb{C}_{\beta}\,\big]+\varepsilon\Big),
```

where $Q$ is the event that the adversary, given $\mathsf{pp}$, outputs a bad message $z\in\mathcal{X}$ with an accepting proof $\Pi$.

Here the adversary does not receive $\mathsf{td}$, and trapdoor hiding is not required. The proof of Lemma 6 shows that fault extraction implies fault extraction with loss $1$. It also shows that a polynomially bounded loss on $\mathcal{X}$ is enough for Lemma 6 to hold for the messages in $\mathcal{X}$. At the other extreme the condition is vacuous: if $1/\rho$ is negligible, every PCD system meets it, with $\varepsilon=1/\rho$.

The loss $\rho$ compares the adversary's success with the extractor's. It differs from the security loss of the reduction to the underlying assumptions, whose polynomial factors enter $\varepsilon$.

### Bounding the depth

Two of our systems fix a bound $D$ on the depth at setup. They enforce it by attaching a counter to each message.

**Definition 8 (heights).** Let $\mathbb{C}$ be a compliance predicate and $D\ge 0$. We define two predicates whose messages are pairs $(h,z)$ of a *height* $`h\in\{0,\ldots,D\}`$ and a message $z$ of $\mathbb{C}$. For each compliant tuple $(z;z_1,\ldots,z_m;w)$ of $`\mathbb{C}_{\beta}`$,

- the *layered predicate* $\mathbb{C}[D]$ has the compliant tuples $\big((h,z);(h-1,z_1),\ldots,(h-1,z_m);w\big)$;
- the predicate $\mathbb{C}^{\le D}$ has the compliant tuples $\big((h,z);(h_1,z_1),\ldots,(h_m,z_m);w\big)$ with $`h_1,\ldots,h_m<h`$.

They have no others. In both, a source can have any height, and a vertex of height $h$ has depth at most $h$.

### Where the definitions come from

Definitions 1 to 3 follow Chiesa and Tromer (2010), [Bitansky, Canetti, Chiesa and Tromer](https://eprint.iacr.org/2012/095), and [Bünz, Chiesa, Mishra and Spooner](https://eprint.iacr.org/2020/499). In our version transcripts are compliant by definition, messages label vertices, a predicate has an index, and the prover has no oracle. Completeness for all accepting proofs is treated by Bünz, Chiesa, Mishra and Spooner, by Chiesa, Guan, Samocha and Yogev, by [Paneth and Pass](https://eprint.iacr.org/2026/662), and by [Brakerski, Farber Brodsky, Paneth and Solomon](https://eprint.iacr.org/2026/678).

From Brakerski, Farber Brodsky, Paneth and Solomon we take the word *decider* (their Section 4.1), and the two conditions of Definition 5 are modeled on their trapdoor hiding and universal trapdoor extraction (their Definition 3.6). Adversaries that receive the trapdoor appear in their Definitions 4.7 and A.1, and in Definition 3.1 of Paneth and Pass.

## 3. Tools: homomorphic encryption and batch arguments

### Encryption that is correct on every string

A homomorphic encryption scheme usually promises correct results only for honestly made ciphertexts. Our verifier will compute on ciphertexts that an adversary chose, and it cannot check that they are well formed. So we ask for a scheme in which nothing is malformed. Every string of the right length decrypts to some bit, and evaluating a gate on any two strings gives an encryption of the gate's value on their two bits.

We also need a public, fixed encryption of each bit, called *trivial*. Trivial encryptions hide nothing. They let a prover feed known data into an encrypted computation, in a way that a verifier can repeat exactly.

**Definition 9 (circular-secure fully composable homomorphic encryption).** Such a scheme $\mathsf{E}$ has ciphertexts of length $\kappa$ and secret keys of length $`n_{\mathrm{s}}`$. It consists of two *trivial encryptions* $`[\![0]\!],[\![1]\!]\in\{0,1\}^{\kappa}`$, which can be computed from $1^{\lambda}$ in polynomial time, and of the following polynomial-time algorithms.

- $\mathsf{KG}(1^{\lambda})\to(\mathsf{pk},\mathsf{sk},\mathsf{ek})$ is probabilistic. The secret key is $`\mathsf{sk}\in\{0,1\}^{n_{\mathrm{s}}}`$, and the *evaluation key* $\mathsf{ek}$ contains a tuple $`\widehat{\mathsf{sk}}\in(\{0,1\}^{\kappa})^{n_{\mathrm{s}}}`$. The lengths of $\mathsf{pk}$ and $\mathsf{ek}$ depend only on $\lambda$.
- $`\mathsf{Enc}(\mathsf{pk},b;\rho)\in\{0,1\}^{\kappa}`$ encrypts a bit $b$ with randomness $\rho$, whose length depends only on $\lambda$.
- $`\mathsf{Dec}(\mathsf{sk},c)\in\{0,1\}`$ and $`\mathsf{Eval}_g(\mathsf{ek},c,c')\in\{0,1\}^{\kappa}`$ are deterministic, and are defined for *all* strings $`c,c'\in\{0,1\}^{\kappa}`$ and every gate $g$.

We require three conditions. The first two must hold for every output of $\mathsf{KG}$, all gates $g$, all strings $`c,c'\in\{0,1\}^{\kappa}`$, all bits $a,b$ and all randomness $\rho$.

- **(Decryption correctness)** $`\mathsf{Dec}(\mathsf{sk},\mathsf{Enc}(\mathsf{pk},b;\rho))=\mathsf{Dec}(\mathsf{sk},[\![b]\!])=b`$ and $\mathsf{Dec}(\mathsf{sk},\widehat{\mathsf{sk}})=\mathsf{sk}$.
- **(Full composability)** $`\mathsf{Dec}(\mathsf{sk},\mathsf{Eval}_g(\mathsf{ek},c,c'))=g(\mathsf{Dec}(\mathsf{sk},c),\mathsf{Dec}(\mathsf{sk},c'))`$ and $`\mathsf{Eval}_g(\mathsf{ek},[\![a]\!],[\![b]\!])=[\![g(a,b)]\!]`$.
- **(IND-CPA security)** Every adversary that receives $\mathsf{pk}$ and $\mathsf{ek}$ and submits two bits distinguishes encryptions of the two with only negligible advantage.

The last condition is a form of *circular security*, because $\mathsf{ek}$ contains $\widehat{\mathsf{sk}}$, an encryption of the secret key under itself. The second equality in full composability costs nothing, since we can always redefine $`\mathsf{Eval}_g`$ on trivial encryptions. The first is the one that soundness needs. Theorem 49 gives such a scheme under circular LWE. It obtains that equality by applying [Gentry](https://doi.org/10.1145/1536414.1536440)'s bootstrapping (2009) at every gate, so that each operand is decrypted under encryption before it is used.

Full composability is due to [Micciancio](https://eprint.iacr.org/2024/1545) (Definition 6). We ask in addition that every string of length $\kappa$ decrypts to a bit, that evaluation is deterministic, that there are trivial encryptions, and that security holds in the presence of $\widehat{\mathsf{sk}}$. Close relatives are the multi-hop encryption of [Gentry, Halevi and Vaikuntanathan](https://eprint.iacr.org/2010/145) and the strong evaluation correctness of [Yang, Yu and Susilo](https://eprint.iacr.org/2026/1756). The latter also treat adversarial ciphertexts in trees of homomorphic evaluations, as do [Hubáček and Wichs](https://eprint.iacr.org/2014/669) and [Brakerski et al.](https://eprint.iacr.org/2023/1050)

### Evaluating circuits, and selecting

Fix an output of $\mathsf{KG}$, and call all strings $`c\in\{0,1\}^{\kappa}`$ *ciphertexts*. The *plaintext* of $c$ is $\operatorname{pt}(c)=\mathsf{Dec}(\mathsf{sk},c)$, and we write $`\mathsf{Eval}_g(c,c')`$ for $`\mathsf{Eval}_g(\mathsf{ek},c,c')`$.

Let $F$ be a circuit with $n$ input wires and $Y$ a tuple of $n$ ciphertexts. The *homomorphic evaluation* of $F$ on $Y$ assigns a ciphertext to every wire. The $p$-th input wire gets $Y[p]$, and the output wire of a gate $g$ gets $`\mathsf{Eval}_g(c,c')`$, where $c$ and $c'$ are the ciphertexts on its first and second operands. We write $\hat{F}(Y)$ for the tuple of ciphertexts on the output wires.

**Lemma 10 (homomorphic evaluation).** Consider the homomorphic evaluation of a circuit $F$ on $Y$.

- (a) The ciphertext on a wire decrypts to the value of this wire in $F(\operatorname{pt}(Y))$. In particular, $\operatorname{pt}(\hat{F}(Y))=F(\operatorname{pt}(Y))$.
- (b) A wire that depends only on input wires that are assigned trivial encryptions is assigned the trivial encryption of its value.
- (c) On a subcircuit of $F$, the assignment is the homomorphic evaluation of this subcircuit on the ciphertexts assigned to its input wires.

*Proof.* The first two parts follow from full composability, by induction along the circuit. The third holds by definition. ∎

A prover will have to pick the first marked item from a list when the marks are encrypted. The circuit for this is built from the *multiplexer* $\operatorname{mux}(b;u,u')$, which is $u$ if $b=1$ and $u'$ if $b=0$. It is computed in depth $2$, as $\mathrm{OR}(\mathrm{AND}(b,u),g(b,u'))$ with $g(b,u')=\neg b\wedge u'$. For $n\ge 1$ let

```math
\operatorname{mux}_n(b_1,\ldots,b_n;u_1,\ldots,u_n)=\operatorname{mux}(b_1;u_1,\operatorname{mux}(b_2;u_2,\ldots\operatorname{mux}(b_{n-1};u_{n-1},u_n)\ldots)),
```

a circuit of depth $2n-2$. It returns the first marked item, or the last item if none is marked. To say this in symbols, let $\operatorname{first}(b)$ be the least $j$ with $b_j=1$, and let $\operatorname{first}(0^n)=n$. Then for all $`b\in\{0,1\}^n`$ we have $`\operatorname{mux}_n(b;u)=u_{\operatorname{first}(b)}`$ and $`b_{\operatorname{first}(b)}=b_1\vee\ldots\vee b_n`$.

For tuples $\sigma,c$ of $n$ ciphertexts, let $`\mathsf{Mux}(\sigma;c)=\widehat{\operatorname{mux}_n}(\sigma,c)`$. For tuples $K_1,\ldots,K_n$ of equally many ciphertexts, let $\mathsf{Mux}(\sigma;K_1,\ldots,K_n)$ be formed componentwise. By Lemma 10(a),

```math
\operatorname{pt}\big(\mathsf{Mux}(\sigma;K_1,\ldots,K_n)\big)=\operatorname{pt}\big(K_j\big)\quad\text{for }\;j=\operatorname{first}(\operatorname{pt}(\sigma)).\qquad\text{(1)}
```

### Batch arguments

A batch argument proves $M$ statements with a proof whose length is polynomial in the size of one statement's circuit and in $\log M$. In an *index* batch argument the statements differ only in a counter $t$, which we call the *position*: statement $t$ says that $C(t,w)=1$ for some witness $w$. The verifier then has just one circuit to read in place of $M$ statements, so it too can be polylogarithmic in $M$.

Soundness is promised at one position at a time. The reference string can be secretly aimed at any position, and under an aimed string an adversary cannot prove a batch whose statement at that position is false.

**Definition 11 (index batch argument).** An *index batch argument* consists of probabilistic polynomial-time algorithms $\mathsf{B}.\mathsf{Gen}(1^M,1^S)\to\mathsf{crs}$, $\mathsf{B}.\mathsf{TGen}(1^M,1^S,t)\to\mathsf{crs}$ and $`\mathsf{B}.\mathsf{P}(\mathsf{crs},C,(w_t)_{t<M})\to\pi`$, and of a deterministic polynomial-time algorithm $`\mathsf{B}.\mathsf{V}(\mathsf{crs},C,\pi)\in\{0,1\}`$. Here $\mathsf{crs}$ is the common reference string, and $C$ is a circuit of size $S$, given by the list of its gates. It takes a position $`t\in\{0,\ldots,M-1\}`$, written with $\lceil\log M\rceil$ bits, and a witness. We require four conditions.

- **(Batch completeness)** If $C(t,w_t)=1$ for all $`t<M`$, then $`\mathsf{B}.\mathsf{V}(\mathsf{crs},C,\mathsf{B}.\mathsf{P}(\mathsf{crs},C,(w_t)_t))=1`$, for every $\mathsf{crs}$ in the support of $\mathsf{B}.\mathsf{Gen}(1^M,1^S)$ and all randomness of $\mathsf{B}.\mathsf{P}$.
- **(Succinctness)** The lengths of $\mathsf{crs}$ and $\pi$ depend only on $(\lambda,M,S)$. They and the size of a circuit for $\mathsf{B}.\mathsf{V}$ are at most $\operatorname{poly}(\lambda,\log M,S)$.
- **(CRS indistinguishability)** For all polynomially bounded $M,S$ and $`t<M`$, the outputs of $\mathsf{B}.\mathsf{Gen}(1^M,1^S)$ and $\mathsf{B}.\mathsf{TGen}(1^M,1^S,t)$ are indistinguishable.
- **(Semi-adaptive somewhere soundness)** For all polynomially bounded $M,S$ and $`t<M`$, every adversary that receives $\mathsf{crs}\gets\mathsf{B}.\mathsf{TGen}(1^M,1^S,t)$ has only a negligible probability of outputting a pair $(C,\pi)$ such that $\mathsf{B}.\mathsf{V}(\mathsf{crs},C,\pi)=1$ while $C(t,w)=0$ for every $w$.

The definition follows Sections 4.1 and 4.3 of [Choudhuri, Jain and Jin](https://eprint.iacr.org/2021/808), whose Theorem 7 constructs such an argument against classical adversaries.

**Theorem 12 (Choudhuri, Jain and Jin).** Under LWE, at the parameters of their construction, there is an index batch argument.

They state completeness with probability $1$ for every fixed $`(C,(w_t)_t)`$. As the probability space is discrete, this gives batch completeness in our form, also for circuits that depend on $\mathsf{crs}$. Their verifier is deterministic, and $\mathsf{crs}$ and $\pi$ can be padded to lengths that depend only on $(\lambda,M,S)$. They describe their reference string as uniform (their Section 1.1).

These notes contain a second instance, whose reference string is also uniform, for powers of two $M\ge 2$. It is Theorem 1 of [our batch arguments from LWE](../short-proofs/coinless-lwe-batching.md), under LWE in the form of Section A there. The lemma on the uniform batch argument in [self-incriminating recursion](self-incriminating-recursion.md) shows that it meets Definition 11.

## 4. Any depth, with a circular key

We now build the system that Section 1 sketched. Throughout this section, $\mathsf{E}$ is an encryption scheme as in Definition 9, an index batch argument (Definition 11) is given, $\mathbb{C}$ is a compliance predicate with $`n_{\mathrm{z}},r,n_{\mathrm{w}},n_{\beta}`$ as in Definition 1, and $\bar{s}$ is a polynomial that bounds the size of the decider.

### The selection argument

Suppose that a prover holds $n$ encrypted *candidates* $K_1,\ldots,K_n$, and wants to keep the first on which a circuit $\Psi$ outputs $1$. It evaluates $\Psi$ homomorphically on each, and gets encrypted marks $\sigma=(\sigma_1,\ldots,\sigma_n)$. It selects $\mathsf{Mux}(\sigma;K_1,\ldots,K_n)$. Then it evaluates $\Psi$ once more, on the selection, and gets a ciphertext $f$.

If some candidate passes, the selected one passes. If none does, the selected one fails too. So by (1) and Lemma 10(a),

```math
\operatorname{pt}(f)=\operatorname{pt}(\sigma_1)\vee\ldots\vee\operatorname{pt}(\sigma_n).
```

The prover knows that this equality holds, although it cannot decrypt either side. The *selection argument* is a short proof of it, which can be verified without $\Psi$ and without the candidates. In the statement, $Y$ holds further inputs of $\Psi$ that are the same in every evaluation.

**Proposition 13 (selection argument).** For all polynomially bounded $n\ge 1$ and $M$ there are a probabilistic polynomial-time algorithm $\mathsf{SGen}\to\mathsf{crs}$, a deterministic polynomial-time algorithm $\mathsf{SProve}$ and circuits $\mathsf{SVerify}$ with the two properties below. The circuits have size at most $p(\lambda,n,\log M)$, for a polynomial $p$ that depends only on $\mathsf{E}$ and the batch argument.

- **(Selection completeness)** Let $(\mathsf{pk},\mathsf{sk},\mathsf{ek})$ be an output of $\mathsf{KG}$, and $\mathsf{crs}$ an output of $\mathsf{SGen}$. Let $\Psi$ be a circuit with at most $M$ wires and one output wire, and let $K_1,\ldots,K_n,Y$ be tuples of ciphertexts such that $\Psi$ can be evaluated on each $(K_j,Y)$. Put $\sigma_j=\hat{\Psi}(K_j,Y)$, $\sigma=(\sigma_1,\ldots,\sigma_n)$ and $f=\hat{\Psi}\big(\mathsf{Mux}(\sigma;K_1,\ldots,K_n),Y\big)$. Then

  ```math
  \mathsf{SVerify}(\mathsf{crs},\mathsf{ek},\sigma,f,\pi)=1\qquad\text{with }\;\pi=\mathsf{SProve}(\mathsf{crs},\mathsf{ek},\Psi,(K_1,\ldots,K_n),Y).
  ```

- **(Selection soundness)** Every adversary that receives $\mathsf{crs}\gets\mathsf{SGen}$ and independent keys $(\mathsf{pk},\mathsf{sk},\mathsf{ek})\gets\mathsf{KG}$ has only a negligible probability of outputting a triple $(\sigma,f,\pi)$ with $\mathsf{SVerify}(\mathsf{crs},\mathsf{ek},\sigma,f,\pi)=1$ and $\operatorname{pt}(f)\ne\operatorname{pt}(\sigma_1)\vee\ldots\vee\operatorname{pt}(\sigma_n)$.

Section 5 gives the proof. Two features matter here. Soundness promises only an equality of plaintexts, which the secret key can check, and we never need to extract the candidates. And the size of $\mathsf{SVerify}$ depends on $M$ only through $\log M$, so $\Psi$ has room to contain $\mathsf{SVerify}$, with $\mathsf{crs}$ as a constant.

### Flags, records and violations

The decider will enter the parameters as encrypted data, so we need a universal circuit $\mathsf{U}(\tau,z)$ to run it. Every decider $G$ of size at most $\bar{s}$ has a description $`\langle G\rangle\in\{0,1\}^{n_{\mathrm{t}}}`$, with $`n_{\mathrm{t}}\le\operatorname{poly}(\bar{s})`$, such that $\mathsf{U}(\langle G\rangle,z)=G(z)$ for all messages $z$.

The *public parameters* are tuples $\mathsf{pp}=(\mathsf{pk},\mathsf{ek},T,\mathsf{crs})$. Here $`T\in(\{0,1\}^{\kappa})^{n_{\mathrm{t}}}`$, and $\mathsf{crs}$ is an output of $\mathsf{SGen}$ for $n=2r$ candidates, two from each input, and for a number $M$ that we fix in the proof of Theorem 18. In the real system, $T$ consists of encryptions of zeros. In the analysis $\operatorname{pt}(T)=\langle G\rangle$, and we then say that $\mathsf{pp}$ *encrypts* $G$. In that case anyone can compute a ciphertext with plaintext $G(z)$ from $z$, $T$ and $\mathsf{ek}$.

The first thing to recognize is a bad message whose flag decrypts to $0$.

**Definition 14 (flags).** In a pair $(z,f)$ of a message and a ciphertext, $f$ is called the *flag*. Let

```math
\Phi(z,f;\xi,\tau)=\neg\,\mathsf{U}(\tau,z)\wedge\neg\,\mathsf{Dec}(\xi,f),\qquad\tilde{\Phi}(z,f)=\mathsf{Eval}_{\mathrm{AND}}\big([\![1]\!],\;\hat{\Phi}([\![z]\!],[\![f]\!],\widehat{\mathsf{sk}},T)\big).
```

Given the two secrets $\xi=\mathsf{sk}$ and $\tau=\langle G\rangle$, the circuit $\Phi$ decides whether $z$ is bad and $\operatorname{pt}(f)=0$. The ciphertext $\tilde{\Phi}(z,f)$ comes from running the same circuit under encryption, and can be computed from $(z,f)$ and $\mathsf{pp}$ alone. It treats the flag as plain data: $`[\![f]\!]`$ consists of trivial encryptions of the $\kappa$ bits of $f$. The conjunction with $`[\![1]\!]`$ does not change the plaintext, and is there to make Lemma 16(a) an equality of strings.

**Definition 15 (records, violations, proofs).** Fix an index $\beta$ and public parameters $\mathsf{pp}$. A *record* is a string

```math
R=\big(m,z,f,w,(z_j,f_j)_{j\le r},\pi\big)\in\{0,1\}^{n_{\mathrm{R}}}
```

that consists of a number $m$, a message with a flag, local data, $r$ further messages with flags, and a string $\pi$ of the length that $\mathsf{SVerify}$ reads. If $m\le r$, the step that it describes is $\nu(R)=(z;z_1,\ldots,z_m;w)$.

A record is *accepted* if $\mathsf{Acc}(R)=1$. The circuit $\mathsf{Acc}$ contains the bits of $\beta$ and $\mathsf{pp}$ as constants, and tests two conditions.

- **(Compliance)** We have $m\le r$, and $\nu(R)$ is a compliant tuple of $`\mathbb{C}_{\beta}`$.
- **(Selection proof)** If $m\ge 1$, then $\mathsf{SVerify}(\mathsf{crs},\mathsf{ek},\sigma,f,\pi)=1$, where $`\sigma_{2j-1}=\tilde{\Phi}(z_j,f_j)`$ and $`\sigma_{2j}=f_j`$ for $j\le r$.

For a decider $G$, a *violation* is an accepted record such that $z$ is bad and $\operatorname{pt}(f)=0$. The *violation predicate* is the circuit

```math
\Psi(R;\xi,\tau)=\mathrm{AND}\big(\mathsf{Acc}(R),\;\Phi(z,f;\xi,\tau)\big),
```

and its evaluation under encryption is $\mathsf{Test}(e)=\hat{\Psi}(e,\widehat{\mathsf{sk}},T)$, for $`e\in(\{0,1\}^{\kappa})^{n_{\mathrm{R}}}`$.

A *proof* for $z$ is a pair $(R,e)$ of a record with message $z$, written without the component $z$, and a tuple $`e\in(\{0,1\}^{\kappa})^{n_{\mathrm{R}}}`$, the *encrypted record*. It is *accepting* if $R$ is accepted and $f=\mathsf{Test}(e)$, as strings.

The selection proof stands for condition 1 of Section 1, and the equation $f=\mathsf{Test}(e)$ for condition 2. The definitions do not refer to themselves: $\mathsf{SVerify}$ depends only on $r$ and $M$, and then $\tilde{\Phi}$, $\mathsf{Acc}$ and $\Psi$ are defined in this order. All that remains of the loop is an inequality. Since $\pi$ will be made from evaluations of $\Psi$, the number $M$ must be at least the number of wires of $\Psi$.

A record holds its inputs' messages and flags, but not their proofs, and this is why proofs do not grow. Yet the marks $\sigma_j$ are meant to be the results of testing the two records in each input's proof. For the encrypted record, that result is the input's flag. Part (a) of the next lemma says that for the other record, too, the result depends only on the input's message and flag.

**Lemma 16 (properties of $\mathsf{Test}$).**

- (a) If $R$ is an accepted record with message $z$ and flag $f$, then $`\mathsf{Test}([\![R]\!])=\tilde{\Phi}(z,f)`$, as strings.

If $\mathsf{pp}$ encrypts a decider $G$, then the following also hold.

- (b) For all messages $z$ and ciphertexts $f$, we have $\operatorname{pt}(\tilde{\Phi}(z,f))=1$ if and only if $z$ is bad and $\operatorname{pt}(f)=0$. In particular, $\operatorname{pt}(\tilde{\Phi}(z,f))\vee\operatorname{pt}(f)=1$ if $z$ is bad.
- (c) For every $`e\in(\{0,1\}^{\kappa})^{n_{\mathrm{R}}}`$ with $\operatorname{pt}(\mathsf{Test}(e))=1$, the record $\operatorname{pt}(e)$ is a violation.
- (d) If $R$ is a violation and $\nu(R)$ is not a $G$-fault, then $m\ge 1$ and $\operatorname{pt}(f)\ne\bigvee_j\operatorname{pt}(\sigma_j)$ for the ciphertexts $\sigma_j$ of its selection proof.

*Proof.* (a) All wires of $\mathsf{Acc}$, constants included, depend only on the bits of $R$. So in $`\mathsf{Test}([\![R]\!])`$ the output wire of $\mathsf{Acc}$ is assigned $`[\![\mathsf{Acc}(R)]\!]=[\![1]\!]`$, by Lemma 10(b). The wires of $\Phi$ are assigned the same ciphertexts as in $\tilde{\Phi}(z,f)$, by Lemma 10(c).

(b), (c) Decryption correctness gives $\operatorname{pt}(\widehat{\mathsf{sk}})=\mathsf{sk}$, and $\Phi(z,f;\mathsf{sk},\langle G\rangle)=\neg G(z)\wedge\neg\operatorname{pt}(f)$. Both parts now follow from Lemma 10(a).

(d) As $R$ is a violation, $\nu(R)$ is a compliant tuple of $`\mathbb{C}_{\beta}`$, $z$ is bad and $\operatorname{pt}(f)=0$. Since $\nu(R)$ is not a fault, one of its inputs $z_j$, $j\le m$, is bad. Then $`\operatorname{pt}(\sigma_{2j-1})\vee\operatorname{pt}(\sigma_{2j})=1`$ by (b). ∎

### The system

**Construction 17 (the PCD system).**

- *Generators.* $\mathbb{G}$ runs $\mathsf{KG}$ and $\mathsf{SGen}$, and draws $`T\gets\mathsf{Enc}(\mathsf{pk},0^{n_{\mathrm{t}}})`$. The trapdoor generator $`\mathbb{G}_{\mathrm{td}}(G)`$ draws $T\gets\mathsf{Enc}(\mathsf{pk},\langle G\rangle)$ instead, and sets $\mathsf{td}=(\mathsf{pp},G,\mathsf{sk})$.

- *Verifier.* $\mathbb{V}(\beta,\mathsf{pp},z,(R,e))=1$ if and only if $\mathsf{Acc}(R)=1$ and $f=\mathsf{Test}(e)$.

- *Prover, at a source* $`(z;\,;w)`$. There is no evidence to carry yet, so $\mathbb{P}$ outputs $(R,e)$ with $`e=[\![0^{n_{\mathrm{R}}}]\!]`$, $f=\mathsf{Test}(e)$ and $R=(0,z,f,w,0,\ldots,0)$.

- *Prover, at a step with inputs.* Let $(z;z_1,\ldots,z_m;w)$ be a compliant tuple with $m\ge 1$, and for $j\le m$ let $(R_j,e_j)$ be an accepting proof for $z_j$, with flag $f_j$. Pad the list by repeating the last input: $(z_j,f_j,R_j,e_j)=(z_m,f_m,R_m,e_m)$ for $`m<j\le r`$. Each input $j\le r$ supplies two candidates with their marks,

  ```math
  K_{2j-1}=[\![R_j]\!],\quad\sigma_{2j-1}=\tilde{\Phi}(z_j,f_j),\qquad K_{2j}=e_j,\quad\sigma_{2j}=f_j.
  ```

  The prover selects among them, computes the new flag, and proves the selection:

  ```math
  e=\mathsf{Mux}(\sigma;K_1,\ldots,K_{2r}),\qquad f=\mathsf{Test}(e),
  ```

  ```math
  \pi=\mathsf{SProve}\big(\mathsf{crs},\mathsf{ek},\Psi,(K_1,\ldots,K_{2r}),(\widehat{\mathsf{sk}},T)\big).
  ```

  It outputs $(R,e)$ with $`R=(m,z,f,w,(z_j,f_j)_{j\le r},\pi)`$.

- *Extractor.* $\mathbb{E}$ outputs $\nu(R)$ if $\operatorname{pt}(f)=0$, and otherwise $\nu(\operatorname{pt}(e))$.

To see the system work, let $\mathsf{pp}$ encrypt a decider, and follow honest provers along a path of messages $z_0,z_1,z_2,z_3$ with proofs $(R_i,e_i)$ and flags $f_i$. Only the source's message $z_0$ is good, so the step from $z_0$ to $z_1$ is a fault. We suppose that the zero string is not a violation.

| Message | $e_i$ decrypts to | $f_i$ decrypts to | Is $R_i$ a violation? |
|-|-|-|-|
| $z_0$, good | the zero string | $0$ | No, its message is good |
| $z_1$, bad | the zero string | $0$ | Yes |
| $z_2$, bad | $R_1$ | $1$ | No, its flag decrypts to $1$ |
| $z_3$, bad | $R_1$ | $1$ | No, its flag decrypts to $1$ |

The prover of $z_1$ has no violation among its candidates, so its flag decrypts to $0$, and that makes its own record a violation. At the next step, the mark $\tilde{\Phi}(z_1,f_1)$ encrypts $1$, so $R_1$ is selected and the flag turns to $1$. From then on, every prover selects the encrypted record that it received. However long the path grows, its last proof holds $R_1$, and with it the fault.

An adversary need not follow any such path. The theorem below uses only what the verifier checks.

**Theorem 18 (PCD with fault extraction and fixed proof length).** Let a circular-secure fully composable homomorphic encryption scheme $\mathsf{E}$ (Definition 9) and an index batch argument be given. For every compliance predicate $\mathbb{C}$, with $`n_{\mathrm{z}},r,n_{\mathrm{w}},n_{\beta}`$ as in Definition 1, and every polynomial $\bar{s}$, there is a polynomially bounded $M$ such that Construction 17 is a PCD system for $\mathbb{C}$ with fault extraction for deciders of size at most $\bar{s}$, and with fixed proof length at most

```math
(r\,n_{\mathrm{z}}+n_{\mathrm{w}})\,p_1(\lambda)+p_2\big(\lambda,r,\log(\bar{s}+|\mathbb{C}|)\big).
```

The polynomials $p_1$ and $p_2$ depend only on $\mathsf{E}$ and the batch argument.

*Proof.* We first choose $M$ so that $\Psi$ fits, and then check the three conditions of Definitions 3 and 5.

*Lengths.* By Proposition 13, the size of $\mathsf{SVerify}$ and the length of $\pi$ are at most $p(\lambda,2r,\log M)$. Besides $\mathsf{SVerify}$, the circuit $\mathsf{Acc}$ contains $\mathbb{C}$ and the computation of $r$ ciphertexts $\tilde{\Phi}(z_j,f_j)$. Each of these takes one application of $\mathsf{Eval}$ for every gate of $\Phi$, and one more. So $\Psi$ has at most $W_0+2p(\lambda,2r,\log M)$ wires, where

```math
W_0=O(|\mathbb{C}|)+r\,|\Phi|\operatorname{poly}(\lambda),\qquad|\Phi|\le\operatorname{poly}(\lambda,\bar{s},n_{\mathrm{z}}),\qquad n_{\mathrm{z}}\le|\mathbb{C}|.
```

This count grows only polylogarithmically with $M$, so $M$ overtakes it. Let $M$ be the least power of $2$ with $M\ge W_0+2p(\lambda,2r,\log M)$. Then $\log M=O(\log(\lambda+r+\bar{s}+|\mathbb{C}|))$. A record has $`n_{\mathrm{R}}=(r+1)(n_{\mathrm{z}}+\kappa)+n_{\mathrm{w}}+\lceil\log(r+1)\rceil+|\pi|`$ bits, and a proof has $`n_{\mathrm{R}}-n_{\mathrm{z}}+\kappa n_{\mathrm{R}}`$.

*Completeness.* This holds for arbitrary $T$. In both of the prover's cases $f=\mathsf{Test}(e)$ by construction, so we need only show that the record is accepted. A source needs no selection proof. For a compliant tuple with inputs, Lemma 16(a) and the acceptance of $(R_j,e_j)$ give $`\mathsf{Test}(K_{2j-1})=\sigma_{2j-1}`$ and $`\mathsf{Test}(K_{2j})=\sigma_{2j}`$ for all $j\le r$. So $\mathsf{SVerify}$ accepts $\pi$, by selection completeness with $Y=(\widehat{\mathsf{sk}},T)$.

*Trapdoor hiding.* The two distributions of $\mathsf{pp}$ differ only in the plaintexts of $T$. They are indistinguishable by IND-CPA security and a hybrid argument over the $`n_{\mathrm{t}}`$ components of $T$.

*Extraction.* Let $\mathsf{pp}$ be generated by $`\mathbb{G}_{\mathrm{td}}(G)`$. By decryption correctness, it encrypts $G$. Let $(R,e)$ be an accepting proof for a bad message $z$. If $\operatorname{pt}(f)=0$, then $R'=R$ is a violation. Otherwise $\operatorname{pt}(\mathsf{Test}(e))=\operatorname{pt}(f)=1$, and $R'=\operatorname{pt}(e)$ is a violation by Lemma 16(c). In both cases the extractor outputs $\nu(R')$.

Suppose that this is not a fault. Then by Lemma 16(d), the violation $R'$ contains a string that $\mathsf{SVerify}$ accepts for ciphertexts $\sigma,f'$ with $\operatorname{pt}(f')\ne\bigvee_j\operatorname{pt}(\sigma_j)$. An adversary against selection soundness receives all keys and $\mathsf{crs}$. So it can draw $T$, run the given adversary on $(\mathsf{pp},\mathsf{td})$, compute $R'$, and output $\sigma$, $f'$ and this string. Hence the extractor fails with only negligible probability. ∎

With the encryption scheme of Theorem 49 and the batch argument of Theorem 12, such a system exists under circular LWE. The depth played no part in the analysis, and the system serves all directed acyclic graphs of in-degree at most $r$. Its public parameters have length $`\operatorname{poly}(\lambda)+n_{\mathrm{t}}\kappa+\operatorname{poly}(\lambda,r,\log M)`$. The three terms are the keys, $T$ and $\mathsf{crs}$, and the last follows from succinctness, since Section 5 uses the batch argument with $S\le\operatorname{poly}(\lambda,r,\log M)$.

The extraction loss (Definition 7) is $1$. The reduction to the batch argument runs the adversary once and loses a factor $M$: the probability in the extraction condition is at most $M$ times the sum of the advantage against CRS indistinguishability and the probability of breaking semi-adaptive somewhere soundness (Section 5).

Under the real parameters, as in Lemma 6, a bad message is therefore proved with probability at most $`\varepsilon_{\mathrm{f}}+n_{\mathrm{t}}\varepsilon_{\mathrm{cpa}}+M(\varepsilon_{\mathrm{ind}}+\varepsilon_{\mathrm{ss}})`$. The terms bound the probability of finding a fault, the advantage against IND-CPA security, and the two quantities above. For the scheme of Theorem 49, the second term can be replaced by $`2\varepsilon_C+2n_{\mathrm{t}}2^{-\kappa}`$: in each world, make the public key uniform once by Lemma 50(d), and then apply Lemma 47 to each component of $T$.

The second term is taken at the adversary's size plus that of $\mathbb{V}$, which the reduction for trapdoor hiding runs. Section 9 shows how large this addition is.

On honestly made proofs the extractor never fails. Suppose that $\mathbb{P}$ proves a bad message along a transcript of any depth, under parameters from $`\mathbb{G}_{\mathrm{td}}(G)`$. The violation $R'$ is then the zero string or a record made by $\mathbb{P}$. So it has no inputs or a true selection statement, and by Lemma 16(d) it describes a fault.

### Merging proofs for trapdoor languages

The toy example of Section 1 belongs to a natural class. The messages are instances of an NP language, a source supplies a witness, and every other step combines instances in a way that preserves truth. If a trapdoor decides which instances are true, as the factors of $N$ did, then it gives us a decider. Merging instances in this way is studied by [Paneth and Pass](https://eprint.iacr.org/2026/662) (Section 4), for languages decided without witnesses, and by [Brakerski, Farber Brodsky, Paneth and Solomon](https://eprint.iacr.org/2026/678) (Section 3), for languages with a trapdoor.

**Example 19 (languages with an instance merger).** Let $V_L(\beta,x,w)$ verify witnesses for a family of NP languages $`L_{\beta}`$. An *instance merger* $\mathsf{IM}(\beta,u,(x_1,\ldots,x_m))$ outputs an instance or $\bot$, where $u$ specifies an operation. Let instances have a fixed length, and let at most $r$ be merged at a time. The associated predicate has two kinds of compliant tuples:

- the sources $`(x;\,;w)`$ with $V_L(\beta,x,w)=1$;
- the merges $(x;x_1,\ldots,x_m;u)$ with $m\ge 1$ and $x=\mathsf{IM}(\beta,u,(x_1,\ldots,x_m))\ne\bot$.

Suppose that a PCD system for this predicate is sound in the sense of Lemma 6, for given sets of good instances that contain $`L_{\beta}`$ and are closed under $\mathsf{IM}$. Suppose also that a merged proof is at most $`|(u,x_1,\ldots,x_m)|\,\operatorname{poly}(\lambda)`$ bits longer than the longest of the given proofs. Then the system is a *mergeable argument* for this use of $\mathsf{IM}$, as in Definition 3.3 and Remark 3.2 of Brakerski, Farber Brodsky, Paneth and Solomon (compare Definition 4.5 of Paneth and Pass).

**Corollary 20 (trapdoor languages).** In Example 19, let at most $r$ instances be merged at a time, and let instances, witnesses and strings $u$ have polynomially bounded lengths. Let $\theta$ be a trapdoor that is sampled together with $\beta$, and let $`L_{\theta}^{*}`$ be sets that are decided by circuits of size at most $\bar{s}$. Suppose that $`\mathsf{IM}(\beta,u,(x_1,\ldots,x_m))\in L_{\theta}^{*}\cup\{\bot\}`$ for all $u$ and all $`x_1,\ldots,x_m\in L_{\theta}^{*}`$. Under circular LWE, the predicate of Example 19 has a PCD system with fixed proof length $\operatorname{poly}(\lambda)$ and with fault extraction for the sets $`L_{\theta}^{*}`$ of good instances. Every fault is a source $`(x;\,;w)`$ with $V_L(\beta,x,w)=1$ and $`x\notin L_{\theta}^{*}`$.

*Proof.* No compliant tuple with inputs is a fault, since $`L_{\theta}^{*}`$ is closed under merging. Apply Theorem 18 with Theorem 49 and Theorem 12. ∎

Soundness refers to the set $`L_{\theta}^{*}`$ that the trapdoor decides, which may differ from $`L_{\beta}`$. If $`L_{\beta}\subseteq L_{\theta}^{*}`$, there are no faults, and the system is sound by Lemma 6. The trapdoor languages of [Campanelli, Ganesh, Khoshakhlagh and Siim](https://eprint.iacr.org/2022/638) (Definition 7) are the case $`L_{\theta}^{*}=L_{\beta}`$.

In the terms of Brakerski, Farber Brodsky, Paneth and Solomon, the corollary gives a depth-compact mergeable argument with trapdoor hiding and universal trapdoor extraction (their Definitions 3.3 and 3.6). It is for merges of at most $r$ instances, and does not need the weight function of their Definition 3.1, which rises with every merge. Their own depth-compact argument (their Theorems 1.3 and 3.5) rests on indistinguishability obfuscation and subexponential hardness.

### Other routes in these notes

Several other pages reach merges of fixed length under different assumptions, each given the tools that it names.

- Theorem A1 of [the companion page](lwe-proof-carrying-data.md) extracts a fault at any depth without circular security, also against adversaries that hold the trapdoor.
- Theorem 4 of [self-incriminating recursion](self-incriminating-recursion.md) has the form of Corollary 20, with a uniform string as its parameters and under another circular assumption.
- Theorem 4 of [the page on ranked records](../systems/ranked-records-ledger.md) has that form with a uniform string and without circular security, for adversaries that do not hold the extraction trapdoor. Here and in the previous item, the uniform string rests on the second batch argument of Section 3.
- Theorem 4 of [merged sentinels](merged-sentinels.md) merges at a fixed size, with a security loss that is linear in a cap on the weight, which bounds the depth.

The definitions and systems of this page are also the basis of our [directed transitive signatures](../signing/directed-transitive-signatures.md), and of a study of [what extraction from a deep proof must lose](free-wiring-price.md).

## 5. The selection argument

We now prove Proposition 13. The prover has evaluated a circuit $\Psi$ under encryption on $n$ candidates, and once more on its selection. It must show that the last result, $f$, encrypts the disjunction of the first $n$ results, the marks $\sigma$. The verifier sees none of the candidates, and has no room to read $\Psi$.

### The idea

Write the $n+1$ evaluations as a table of ciphertexts, with a row for each evaluation and a column for each wire. For a small case, let $\Psi$ be the single gate $v\wedge\neg v'$, and take three candidates of two bits each. The table might decrypt as follows.

| Evaluation on | Input $v$ | Input $v'$ | Output $v\wedge\neg v'$ |
|-|-|-|-|
| $K_1$ | $1$ | $1$ | $\operatorname{pt}(\sigma_1)=0$ |
| $K_2$ | $1$ | $0$ | $\operatorname{pt}(\sigma_2)=1$ |
| $K_3$ | $0$ | $0$ | $\operatorname{pt}(\sigma_3)=0$ |
| the selection | $1$ | $0$ | $\operatorname{pt}(f)=1$ |

The marks select $K_2$, and so the last row repeats the second. Call a column *correct* if its last entry has the same plaintext as its entry in the row that the marks select. The final column is $(\sigma,f)$, and the claim to be proved is exactly that this column is correct.

Correctness spreads from left to right. The input columns are correct because of the way the selection was made. And if we apply one gate to every row of two correct columns, we get another correct column, whichever gate and columns we take. This is why the verifier need not know $\Psi$. It is enough that $(\sigma,f)$ comes from such input columns by *some* sequence of gates.

That is a list of small claims, one for each column, which suits a batch argument. The prover commits to the table, and statement $t$ says that column $t$ is an input column, or comes by a gate from two earlier ones. But a batch argument is sound at only one position at a time, so the analysis must name a position at which a lie has to show. The natural choice is the first incorrect column. It cannot be an input column, and it cannot come from the correct columns before it.

An ordinary Merkle root would not tell us where that column is. So the prover commits with a tree of ciphertexts in place of a tree of hashes. Each leaf encrypts whether its column is incorrect. Each inner vertex encrypts whether there is an incorrect column below it, and if so, the position of the first. The reduction decrypts the root and learns where to look.

This tree follows the predicate-extractable hash of [Brakerski et al.](https://eprint.iacr.org/2023/1050) and the predicate-extractable commitment of [Yang, Yu and Susilo](https://eprint.iacr.org/2026/1756), in a form that has a single key and no tags or hash values. The way we combine it with a batch argument follows the succinct argument of Yang, Yu and Susilo, and the *one-hop* argument of [Brakerski, Farber Brodsky, Paneth and Solomon](https://eprint.iacr.org/2026/678), which covers many merges made by one party.

### Columns

Fix an output of $\mathsf{KG}$ and a tuple $\sigma=(\sigma_1,\ldots,\sigma_n)$ of ciphertexts. Of the encryption scheme we will use only Lemma 10(a) and equation (1). The secrecy of plaintexts plays no part, which is why the adversary in Proposition 13 may hold the secret key.

**Definition 21 (columns).** A *column* is a tuple $`x=(c^1,\ldots,c^n,c^{*})`$ of ciphertexts.

- It is *correct* if $`\operatorname{pt}(c^{*})=\operatorname{pt}(c^j)`$ for $j=\operatorname{first}(\operatorname{pt}(\sigma))$, and *incorrect* otherwise.
- It is *initial* if $`c^{*}=\mathsf{Mux}(\sigma;c^1,\ldots,c^n)`$, or if $`c^1=\ldots=c^n=c^{*}`$.
- It is *obtained by the gate* $g$ from columns $`x'=(c'{}^{\,j})_j`$ and $`x''=(c''{}^{\,j})_j`$ if $`c^j=\mathsf{Eval}_g(c'{}^{\,j},c''{}^{\,j})`$ for all $`j\in\{1,\ldots,n,*\}`$.

Let $`\mathsf{Err}(x)=\mathsf{Eval}_{\mathrm{XOR}}\big(\mathsf{Mux}(\sigma;c^1,\ldots,c^n),\,c^{*}\big)`$.

The two kinds of initial column belong to the two kinds of input wire: those that read a candidate, and those that read the common inputs $Y$. Anyone can check that a column is initial, or that it is obtained by a gate, since these are equalities of strings. Correctness is a matter of plaintexts. Still, anyone can compute the ciphertext $\mathsf{Err}(x)$, which encrypts whether $x$ is incorrect.

**Lemma 22 (correct columns).**

- (a) A column $x$ is correct if and only if $\operatorname{pt}(\mathsf{Err}(x))=0$. The column $(\sigma,f)=(\sigma_1,\ldots,\sigma_n,f)$ is correct if and only if $\operatorname{pt}(f)=\operatorname{pt}(\sigma_1)\vee\ldots\vee\operatorname{pt}(\sigma_n)$.
- (b) Initial columns are correct, and so is every column that is obtained by a gate from two correct columns.
- (c) Let $\Psi,K_1,\ldots,K_n,Y$, $\sigma$ and $f$ be as in selection completeness. Let the column of a wire of $\Psi$ consist of the ciphertexts assigned to it in the homomorphic evaluations of $\Psi$ on $(K_1,Y),\ldots,(K_n,Y)$ and on $(\mathsf{Mux}(\sigma;K_1,\ldots,K_n),Y)$. Then the columns of the input wires are initial, the column of a gate's output wire is obtained by that gate from the columns of its operands, and the column of the output wire of $\Psi$ is $(\sigma,f)$.

*Proof.* Let $j=\operatorname{first}(\operatorname{pt}(\sigma))$ be the selected row.

(a) By (1), $`\operatorname{pt}(\mathsf{Err}(x))=\operatorname{pt}(c^j)\oplus\operatorname{pt}(c^{*})`$. For the second claim, recall that $\operatorname{pt}(\sigma_j)$ is the disjunction of all the bits of $\operatorname{pt}(\sigma)$.

(b) An initial column of the first kind is correct by (1), and one of the second kind because all its entries are equal. If $x$ is obtained by $g$ from two correct columns, then $`\operatorname{pt}(c^{*})`$ and $\operatorname{pt}(c^j)$ are the values of $g$ on the same pair of bits.

(c) The column of an input wire either is $(K_1[p],\ldots,K_n[p],\mathsf{Mux}(\sigma;K_1[p],\ldots,K_n[p]))$, or repeats one component of $Y$ in every row. The rest is the definition of homomorphic evaluation. ∎

### A tree that finds the first incorrect column

Let $M=2^{\mu}$, and number the leaves of a complete binary tree of depth $\mu$ by the positions $`t\in\{0,\ldots,M-1\}`$. We write $`t_1,\ldots,t_{\mu}`$ for the bits of $t$, least significant first. So $t_l$ says whether the $l$-th edge on the way up from leaf $t$ comes from a left child ($t_l=0$) or a right child ($t_l=1$).

Each vertex will carry an encrypted bit $\vartheta$, which says that there is an incorrect column below it, and encrypted bits $\zeta$, which give the position of the first one within its subtree. A parent takes its left child's position if there is one, and otherwise its right child's. It adds one more bit to say which it took.

**Definition 23 (labels, commitments, openings).** A *label* of length $l+1$, for $0\le l\le\mu$, is a tuple $\Xi=(\vartheta,\zeta_1,\ldots,\zeta_l)$ of $l+1$ ciphertexts. Its *extracted position* $`\operatorname{pos}(\Xi)\in\{0,\ldots,2^l-1\}\cup\{\infty\}`$ is $\infty$ if $\operatorname{pt}(\vartheta)=0$. Otherwise it is the integer with the bits $\operatorname{pt}(\zeta_1),\ldots,\operatorname{pt}(\zeta_l)$, least significant first.

Two labels $\Xi'=(\vartheta',\zeta')$ and $\Xi''=(\vartheta'',\zeta'')$ of length $l+1$, with $`l<\mu`$, give a label $`\mathsf{Join}(\Xi',\Xi'')=(\vartheta,\zeta_1,\ldots,\zeta_{l+1})`$ of length $l+2$. It is the result of evaluating the following circuit, of depth at most $2$, homomorphically on $(\Xi',\Xi'')$:

```math
\vartheta=\vartheta'\vee\vartheta'',\qquad\zeta_q=\operatorname{mux}(\vartheta';\zeta'_q,\zeta''_q)\;\;(q\le l),\qquad\zeta_{l+1}=\neg\vartheta'.
```

A *commitment* $\bar{\Xi}$ is a label of length $\mu+1$. An *opening* of $\bar{\Xi}$ to a column $x$ at position $t$ is a tuple $`H=(H_1,\ldots,H_{\mu})`$, with $H_l$ a label of length $l$, that leads from $x$ to $\bar{\Xi}$. This means that $`\Xi_{\mu}=\bar{\Xi}`$, where $\Xi_0=(\mathsf{Err}(x))$ and, for $l=1,\ldots,\mu$,

```math
\Xi_l=\mathsf{Join}(\Xi_{l-1},H_l)\;\;\text{ if }\;t_l=0,\qquad\Xi_l=\mathsf{Join}(H_l,\Xi_{l-1})\;\;\text{ if }\;t_l=1.
```

To commit to columns $`x_0,\ldots,x_{M-1}`$, an honest prover labels leaf $t$ by $(\mathsf{Err}(x_t))$, and every inner vertex by $\mathsf{Join}$ of its two children's labels. The commitment is the label of the root. Its extracted position is that of the first incorrect column, or $\infty$ if there is none. As in a Merkle tree, and as in the tree of ciphertexts of [Hubáček and Wichs](https://eprint.iacr.org/2014/669), the labels of the siblings along the path up from leaf $t$ form an opening to $x_t$.

A cheating prover need not build any tree. It can send an arbitrary commitment, and it may be able to open one position to several columns, since we ask for neither binding nor hiding. Even so, the extracted position constrains every opening. Before that position only correct columns can be opened, and at that position only incorrect ones. These are the two properties that Brakerski, Farber Brodsky, Paneth and Solomon call prefix consistency and strong extractability (their Definition A.1).

**Lemma 24 (prefix consistency and strong extractability).** Let a commitment $\bar{\Xi}$ have an opening to a column $x$ at position $t$. If $x$ is incorrect, then $\operatorname{pos}(\bar{\Xi})\le t$. If $x$ is correct, then $\operatorname{pos}(\bar{\Xi})\ne t$.

*Proof.* For all labels $\Xi',\Xi''$ of length $l+1$ with $`l<\mu`$, however they were made,

```math
\operatorname{pos}(\mathsf{Join}(\Xi',\Xi''))=\min\big\{\operatorname{pos}(\Xi'),\;2^l+\operatorname{pos}(\Xi'')\big\}.\qquad\text{(2)}
```

This follows from Lemma 10(a). If $\operatorname{pt}(\vartheta')=1$, the new label decrypts to $(1,\operatorname{pt}(\zeta'),0)$, and otherwise it decrypts to $(\operatorname{pt}(\vartheta''),\operatorname{pt}(\zeta''),1)$.

We now follow the opening upward. The point is that a sibling can only report a position in its own subtree, and so never $t$ itself. Let $`\Xi_0,\ldots,\Xi_{\mu}=\bar{\Xi}`$ be as in Definition 23, and put $p_l=\operatorname{pos}(\Xi_l)$. Let $t^{(l)}=t\bmod 2^l$ be the position of leaf $t$ within the subtree of $\Xi_l$, so that $t^{(l)}=t^{(l-1)}+t_l2^{l-1}$. By (2), $`p_l=\min\{p_{l-1}+t_l2^{l-1},\,p'_l\}`$, where $`p'_l`$ is what the sibling reports:

- if $t_l=0$, then $`p'_l=2^{l-1}+\operatorname{pos}(H_l)>t^{(l)}`$;
- if $t_l=1$, then $`p'_l=\operatorname{pos}(H_l)`$, which is infinite or smaller than $2^{l-1}\le t^{(l)}$.

In both cases $`p'_l\ne t^{(l)}`$. If $x$ is incorrect, then $p_0=0$ by Lemma 22(a), and by induction $p_l\le t^{(l)}$ for every $l$. If $x$ is correct, then $p_0=\infty$, and by induction $p_l\ne t^{(l)}$ for every $l$. The case $l=\mu$ is the claim. ∎

### The argument

Statement $t$ of the batch opens the commitment at position $t$, and shows where the column found there came from. The gate and the positions of its operands are part of the witness, so $\Psi$ appears nowhere in the statement.

**Construction 25 (the selection argument).** We may assume that $M=2^{\mu}$. The *index circuit* $I[\mathsf{ek},\sigma,f,\bar{\Xi}]$ has as constants an evaluation key, a tuple $\sigma$ of $n$ ciphertexts, a ciphertext $f$ and a commitment $\bar{\Xi}$. Its input consists of a position $`t<M`$ and a witness $`(x,H;\,g,t',x',H',t'',x'',H'')`$ of a fixed length, in which $x,x',x''$ are columns and $g$ is a gate. It outputs $1$ exactly when three conditions hold.

1. The tuple $H$ is an opening of $\bar{\Xi}$ to $x$ at position $t$.
2. If $t=M-1$, then $x=(\sigma,f)$.
3. The column $x$ is initial, or it comes from two earlier columns. The latter means that $`t',t''<t`$, that $H'$ and $H''$ are openings of $\bar{\Xi}$ to $x'$ at position $t'$ and to $x''$ at position $t''$, and that $x$ is obtained by the gate $g$ from $x'$ and $x''$.

The algorithms are as follows.

- *Generator.* $\mathsf{SGen}$ outputs $\mathsf{crs}\gets\mathsf{B}.\mathsf{Gen}(1^M,1^S)$, where $S$ is the size of the index circuit.

- *Verifier.* A proof is a pair $`\pi=(\bar{\Xi},\pi_{\mathrm{B}})`$ of a commitment and a batch proof, and

  ```math
  \mathsf{SVerify}(\mathsf{crs},\mathsf{ek},\sigma,f,(\bar{\Xi},\pi_{\mathrm{B}}))=\mathsf{B}.\mathsf{V}(\mathsf{crs},I[\mathsf{ek},\sigma,f,\bar{\Xi}],\pi_{\mathrm{B}}).
  ```

- *Prover.* $\mathsf{SProve}$ takes the columns of the output wire of $\Psi$ and of the wires on which it depends (Lemma 22(c)). It lists them in topological order, so that the output wire comes last. It pads the list to length $M$ by placing copies of the first column, which is initial, at the front. Then it builds the tree over this list, with root label $\bar{\Xi}$.

  The witness for position $t$ consists of the column at $t$ and its opening. For the column of a gate, it also holds that gate, and the position, column and opening of each operand. Unused components are zero. The prover runs $\mathsf{B}.\mathsf{P}$ on $\mathsf{crs}$, $I[\mathsf{ek},\sigma,f,\bar{\Xi}]$ and these witnesses, with the randomness fixed to zeros, to get $`\pi_{\mathrm{B}}`$. It outputs $`(\bar{\Xi},\pi_{\mathrm{B}})`$.

If the claim about $\sigma$ and $f$ is false, then the prover's own commitment points to a false statement in the batch.

**Lemma 26 (an unsatisfiable position).** If $\operatorname{pt}(f)\ne\bigvee_j\operatorname{pt}(\sigma_j)$, then $I[\mathsf{ek},\sigma,f,\bar{\Xi}]$ rejects the position $`t^{*}=\min\{\operatorname{pos}(\bar{\Xi}),\,M-1\}`$ with every witness.

*Proof.* Suppose that it accepts a witness with column $x$. Then $\bar{\Xi}$ has an opening to $x$ at position $`t^{*}`$.

If $`\operatorname{pos}(\bar{\Xi})<\infty`$, then $`t^{*}=\operatorname{pos}(\bar{\Xi})`$, so $x$ is incorrect by Lemma 24. By Lemma 22(b), $x$ is not initial, and one of the columns $x',x''$ that it comes from is incorrect. So the commitment has an opening to an incorrect column before $\operatorname{pos}(\bar{\Xi})$, which contradicts Lemma 24.

If $\operatorname{pos}(\bar{\Xi})=\infty$, then $x$ is correct by Lemma 24. But now $`t^{*}=M-1`$, so $x=(\sigma,f)$, which is incorrect by Lemma 22(a). ∎

*Proof of Proposition 13.* Every bit of the index circuit's constants is given by one constant gate, so the constants occupy fixed places in its description. Hence $\mathsf{SVerify}$ is a circuit: it substitutes them into this description and applies $\mathsf{B}.\mathsf{V}$.

*Completeness.* The openings of an honest tree are valid. By Lemma 22(c), each column in the prover's list is initial or is obtained by a gate from two earlier ones, and the last is $(\sigma,f)$. So every position has a witness, and batch completeness applies.

*Soundness.* The position $`t^{*}`$ depends on the adversary's output, while the reference string has to be aimed beforehand. So we split the adversary's success according to the value of $`t^{*}`$. For $`t<M`$, let $`\mathsf{Ev}_t`$ be the event that the adversary outputs a triple $(\sigma,f,\pi)$ that breaks selection soundness, and that $`t^{*}=t`$ for the commitment $\bar{\Xi}$ in $\pi$.

A reduction that runs $\mathsf{KG}$ itself can decide this event in polynomial time, from $\mathsf{crs}$, the keys and the adversary's output. So by CRS indistinguishability, the probability of $`\mathsf{Ev}_t`$ changes by at most a negligible amount $`\varepsilon_{\mathrm{ind}}`$ if $\mathsf{crs}$ is drawn from $\mathsf{B}.\mathsf{TGen}(1^M,1^S,t)$. When $`\mathsf{Ev}_t`$ occurs, $\mathsf{B}.\mathsf{V}$ accepts $`\pi_{\mathrm{B}}`$ for a circuit that is unsatisfiable at $t$, by Lemma 26. Under the aimed string this has at most a negligible probability $`\varepsilon_{\mathrm{ss}}`$, by semi-adaptive somewhere soundness.

Both bounds hold for the $t$ that maximizes the respective quantity for each $\lambda$, and hence uniformly in $t$. Summing over $t$, the adversary succeeds with probability at most $`M(\varepsilon_{\mathrm{ind}}+\varepsilon_{\mathrm{ss}})`$.

*Sizes.* The index circuit verifies three openings, each with $O(n+\mu^2)$ applications of $\mathsf{Eval}$, and checks one column with $O(n)$ applications. Hence $S\le\operatorname{poly}(\lambda,n,\mu)$. Since $\pi$ consists of $\mu+1$ ciphertexts and $`\pi_{\mathrm{B}}`$, the bound on the size of $\mathsf{SVerify}$ follows from succinctness. ∎

The factor $M$ is the price of aiming before $`t^{*}`$ is known. Brakerski, Farber Brodsky, Paneth and Solomon avoid the corresponding factor in their one-hop argument (their Appendix A) by using a *functional* batch argument, which can be aimed at a position that is computed from the commitment. That tool comes from [Farber Brodsky, Choudhuri, Jain and Paneth](https://eprint.iacr.org/2024/899) and from [Paneth and Pass](https://eprint.iacr.org/2026/662). Our $M$ is polynomial and fixed at setup, so the plain kind is enough.

## 6. A depth fixed at setup, with a chain of keys

Section 4 assumes circular security because its secret key is encrypted under its own public key. The usual alternative is a *chain of keys*, as in Gentry (2009). Each secret key is encrypted under the next key, and every layer of gates moves a ciphertext one *level* up the chain. A chain has an end, so we fix a bound $D$ on the heights at setup, and let each step work in a block of levels that is determined by its height. The parameters then grow with $D$, while the proofs stay polylogarithmic in it (Theorem 34).

### Three obstacles

For an ordinary homomorphic computation, exchanging one key for a chain is routine. Here it is not, because evidence travels. Suppose that a violation arises at height 3 and is carried up to height 100. The encrypted record is then under a key of height 100, but the flag inside it is still a ciphertext under a key of height 3. This causes the first two obstacles below. The third comes from the loop between $\Psi$ and $\mathsf{SVerify}$.

**The record's height is hidden.** A record must be checked with the public keys and evaluation keys of its own height, and neither prover nor verifier can read the height inside $e$. So we put into $\Psi$ a *lookup table* of the public data of all heights, which it consults under encryption.

**The secret key is missing.** To recognize a violation, $\Psi$ must decrypt the record's flag and run the decider. In Section 4, one pair $(\widehat{\mathsf{sk}},T)$ served every record. Now each height has its own pair, at its own levels, and the prover does not know which one is needed. So the record takes its key along. When a record first becomes a candidate, its height is still visible, and the prover attaches the encryption of the right secret key from the parameters. From then on $e$ encrypts both the record and the key. An adversary could put any string in the key's place, so $\Psi$ checks it against the public key in the table. It then uses it to decrypt the flag and the description of the decider.

**The loop returns.** In Section 4, $\mathsf{SVerify}$ fit inside $\Psi$ because it was polylogarithmic in the size of $\Psi$. Now it needs an evaluation key for every level that the evaluations of $\Psi$ pass through. So its size is at least the *depth* of $\Psi$, and a larger $\mathsf{SVerify}$ may in turn make $\Psi$ deeper. The remedy is the standard one of checking a computation instead of repeating it. We let $e$ also encrypt the values of all gates of $\mathsf{Acc}$, and $\Psi$ checks these gates in parallel. The depth of $\Psi$ then depends on $\mathsf{Acc}$ only through the logarithm of its size.

### Encryption with levels

We need a leveled version of Definition 9. Because of the second obstacle, it must also be possible to recognize a secret key from its public key.

**Definition 27 (leveled homomorphic encryption with a chain of keys).** Such a scheme has the algorithms of Definition 9, except that $`\mathsf{KG}(1^{\lambda},1^{i_{\mathrm{max}}})`$ outputs keys $`\mathsf{pk}_i`$ and $`\mathsf{sk}_i\in\{0,1\}^{n_{\mathrm{s}}}`$ for the *levels* $`i\in\{0,\ldots,i_{\mathrm{max}}\}`$, and evaluation keys $`\mathsf{ek}_i`$ for $`i<i_{\mathrm{max}}`$. Each $`\mathsf{ek}_i`$ contains a tuple $`\widehat{\mathsf{sk}}_i`$. The lengths of the keys of one level depend only on $\lambda$.

Decryption correctness and full composability hold for $`\mathsf{pk}_i`$, $`\mathsf{sk}_i`$ and $`\mathsf{ek}_i`$ at every level, except that $`\widehat{\mathsf{sk}}_i`$ and the results of $`\mathsf{Eval}_g(\mathsf{ek}_i,\cdot,\cdot)`$ are decrypted with $`\mathsf{sk}_{i+1}`$. For polynomially bounded $`i_{\mathrm{max}}`$ we require two more conditions.

- **(IND-CPA security, leveled case)** For every level $i$ that is fixed in advance, every adversary that receives all $`\mathsf{pk}_{i'}`$ and $`\mathsf{ek}_{i'}`$ and submits two bits distinguishes encryptions of the two under $`\mathsf{pk}_i`$ with only negligible advantage.
- **(Uniqueness of secret keys)** There is a polynomial-time algorithm $\mathsf{Key}$ with $`\mathsf{Key}(\mathsf{pk}_i,\mathsf{sk}_i)=1`$. Except with negligible probability over $\mathsf{KG}$, we have $`\mathsf{Key}(\mathsf{pk}_i,\xi)=0`$ for all $i$ and all $`\xi\in\{0,1\}^{n_{\mathrm{s}}}`$ other than $`\mathsf{sk}_i`$.

Theorem 49 gives such a scheme under LWE. A gate leads only from one level to the next, as in the leveled bootstrapping that [Micciancio](https://eprint.iacr.org/2024/1545) describes, so the scheme need not be fully composable in the sense of Definition 6 of that paper. What we ask beyond an ordinary leveled scheme is correctness on all strings (compare Yang, Yu and Susilo), trivial encryptions and uniqueness of secret keys.

Fix an output of $\mathsf{KG}$. In the rest of this section, a *ciphertext* is a string $`s\in\{0,1\}^{\kappa}`$ together with a level $i$, written $c=s^{[i]}$. Its plaintext is $`\operatorname{pt}(c)=\mathsf{Dec}(\mathsf{sk}_i,s)`$, and it is a trivial encryption if $`s\in\{[\![0]\!],[\![1]\!]\}`$. A gate on two ciphertexts of one level gives a ciphertext of the next:

```math
\mathsf{Eval}_g(s^{[i]},s'{}^{\,[i]})=\mathsf{Eval}_g(\mathsf{ek}_i,s,s')^{[i+1]}.
```

To *refresh* a ciphertext is to move it up one level without changing its plaintext, by $`c\mapsto\mathsf{Eval}_{\mathrm{pr}_1}(c,c)`$. If the operands of a gate have different levels, the lower one is first refreshed to the level of the other. Before $\mathsf{Mux}(\sigma;K_1,\ldots,K_n)$ is formed, all its arguments are refreshed to the largest level among them. Homomorphic evaluation is then defined as before, provided that no level exceeds $`i_{\mathrm{max}}`$. Lemma 10 and equation (1) hold, with the same proofs.

Levels now count depth. If all inputs of a circuit have level $i$, then a wire of depth $l$ is assigned a ciphertext of level $i+l$. In particular, if the largest level among its arguments is $i$, then the components of $\mathsf{Mux}(\sigma;K_1,\ldots,K_n)$ have level $i+2n-2$.

A computation whose levels all lie in $`\{i,\ldots,i+d\}`$ needs only a part of the chain. We call this part the *block* of length $d$ with lowest level $`i\le i_{\mathrm{max}}-d`$, and write it $`\boldsymbol{ek}_{i,d}=(i;\mathsf{ek}_i,\ldots,\mathsf{ek}_{i+d-1})`$. The selection argument works within one block. If the evaluations of $\Psi$ take $d_1$ levels, then $2n$ more are enough for $\mathsf{Err}$, and $2\mu$ more for the tree.

**Proposition 28 (selection argument, leveled case).** Let a scheme as in Definition 27 and an index batch argument (Definition 11) be given. For all polynomially bounded $n\ge 1$, $M=2^{\mu}$, $d_1$ and $`i_{\mathrm{max}}`$, let $d=d_1+2n+2\mu$. There are algorithms $\mathsf{SGen}$ and $\mathsf{SProve}$, and circuits $`\mathsf{SVerify}(\mathsf{crs},\boldsymbol{ek}_{i,d},\sigma,f,\pi)`$ of size $`\operatorname{poly}(\lambda,n,\mu,d_1,\log i_{\mathrm{max}})`$, with the following properties, in which $`\boldsymbol{ek}_{i,d}`$ takes the place of $\mathsf{ek}$.

- Selection completeness holds for every lowest level $i$, provided that each $K_j$ consists of ciphertexts of one level, and that all ciphertexts in $\sigma$ and in the $n+1$ homomorphic evaluations have levels in $`\{i,\ldots,i+d_1\}`$.
- Selection soundness holds for adversaries that also output the lowest level $i$.

*Proof.* The definitions and proofs of Section 5 rest on Lemma 10(a) and (1), so they apply to ciphertexts with levels. We need only keep the levels in range. The components of columns must have levels in $`\{i,\ldots,i+d_1\}`$, and all other levels must lie in $`\{i,\ldots,i+d\}`$. The circuit $\mathsf{SVerify}$ checks this for $\sigma$, $f$ and $\bar{\Xi}$. The index circuit, which has $`\boldsymbol{ek}_{i,d}`$ as a constant, checks it for those parts of its witness that it uses. So it checks $x'$, $H'$, $x''$ and $H''$ only in the second alternative of condition 3 in Construction 25. It also rejects an opening whose computation needs a level above $i+d$.

An honest prover passes these checks. The level of $\mathsf{Err}(x)$ is at most $i+d_1+2n-1$, and each of the $\mu$ layers of $\mathsf{Join}$ raises the largest level by at most $2$, so all labels of the tree are defined. As each $K_j$ has one level, the components of $\mathsf{Mux}(\sigma;K_1,\ldots,K_n)$ are exactly the ciphertexts $\mathsf{Mux}(\sigma;K_1[p],\ldots,K_n[p])$, so the columns of the input wires are still initial.

For the size, an operation on ciphertexts with the keys of a block takes $`d\operatorname{poly}(\lambda,\log i_{\mathrm{max}})`$ gates, refreshing included. ∎

### The levels of one step

Let $\mathsf{E}$ be a scheme as in Definition 27, let an index batch argument be given, let $\mathbb{C}$, $\bar{s}$ and $\mathsf{U}$ be as in Section 4, and let $D\ge 1$. We build a system for the layered predicate $\mathbb{C}[D]$ (Definition 8), and write heights with $`n_{\mathrm{h}}=\lceil\log(D+1)\rceil`$ bits.

Since there is a lookup table anyway, we let the index and the decider change with the height. In this section, an index of $\mathbb{C}[D]$ is a tuple $`\beta=(\beta_h)_{h\le D}`$ of indices of $\mathbb{C}$, and the compliant tuples with an output $(h,z)$ are those of $`\mathbb{C}_{\beta_h}`$, with heights added. Likewise $`G=(G_h)_{h\le D}`$ is a tuple of deciders, and $(h,z)$ is good if $G_h(z)=1$. This helps when the messages themselves hold ciphertexts under keys that change with the height, as in Section 3 and Corollary 12 of our [directed transitive signatures](../signing/directed-transitive-signatures.md).

The circuit $\Phi$ still recognizes a bad message whose flag decrypts to $0$. Now it has just one secret input, an alleged secret key $\xi$, which it checks and uses to decrypt both the decider and the flag. We will arrange for $\Psi$ to have a known depth $`d_{\Psi}`$: it takes $`2n_{\mathrm{h}}`$ layers to look up the height, then runs $\Phi$ beside the parallel check of $\mathsf{Acc}$, and ends with one conjunction. All levels follow from this depth.

**Definition 29 (assignment of levels).** Let $n=2r$, and let $M=2^{\mu}$ for an integer $\mu\ge 1$ that we fix in the proof of Theorem 34. Let $`d_{\Phi}`$ be the depth of a circuit $\Phi$ for

```math
\Phi(z,f,\mathsf{pk},T;\xi)=\mathsf{Key}(\mathsf{pk},\xi)\wedge\neg\,\mathsf{U}\big(\mathsf{Dec}(\xi,T),z\big)\wedge\neg\,\mathsf{Dec}(\xi,f),
```

and let $`d_{\Psi}=2n_{\mathrm{h}}+\max\{d_{\Phi},\mu+2\}+1`$. In a proof $(R,e)$ for a message of height $h$, the encrypted record $e$ has level $h\delta$ and the flag has level $u_h$, where

```math
\delta=2d_{\Psi}+2n-1,\qquad u_h=h\delta+d_{\Psi}.
```

Finally, let $`d_1=\delta+d_{\Psi}`$, $d=d_1+2n+2\mu$ and $`i_{\mathrm{max}}=(D-1)\delta+d`$.

To see why each height takes $\delta$ levels, follow a step to height $h$, in the notation of Construction 17. An input's encrypted record lies at level $i=(h-1)\delta$, and the flag that tests it lies $`d_{\Psi}`$ levels higher. The input's other record enters together with the secret key of that flag, whose encryption is found one level further up. Testing this candidate takes another $`d_{\Psi}`$ levels, and the selection takes $2n-2$. So the levels are

```math
\begin{array}{lll}\text{an input's encrypted record} & K_{2j} & i \\ \text{its mark, the input's flag} & \sigma_{2j} & i+d_{\Psi}=u_{h-1} \\ \text{the other record, with its key} & K_{2j-1} & i+d_{\Psi}+1=u_{h-1}+1 \\ \text{its mark} & \sigma_{2j-1} & i+2d_{\Psi}+1 \\ \text{the selection} & K_{*} & (i+2d_{\Psi}+1)+2n-2=h\delta \\ \text{the new flag} & \mathsf{Test}(K_{*}) & h\delta+d_{\Psi}=u_h=i+d_1.\end{array}\qquad\text{(3)}
```

The step's selection proof therefore uses the block $`\boldsymbol{ek}_{(h-1)\delta,d}`$, and the chain ends with the block of height $D$.

### The lookup table and the records

To check a record of height $h$, one needs the index and the block of keys of that height. One also needs a public key and an encrypted decider for the record's own flag, and another such pair for the flags of its inputs. These data make up one entry of the table.

**Definition 30 (public parameters and public data).** Fix an index $\beta$. The *public parameters* are tuples $`\mathsf{pp}=((\mathsf{pk}_i)_{i\le i_{\mathrm{max}}},(\mathsf{ek}_i)_{i<i_{\mathrm{max}}},(T_h)_{h\le D},\mathsf{crs})`$ with $`T_h\in(\{0,1\}^{\kappa})^{n_{\mathrm{t}}}`$. They *encrypt* a tuple $G$ of deciders if $`\mathsf{Dec}(\mathsf{sk}_{u_h},T_h)=\langle G_h\rangle`$ for all $h$. The *public data* of height $h$ are

```math
\gamma_h=\big(\beta_h,\;\mathsf{pk}_{u_h},\;T_h,\;\mathsf{pk}_{u_{h-1}},\;T_{h-1},\;\boldsymbol{ek}_{(h-1)\delta,d}\big),
```

with zeros in the last three components if $h=0$.

The *lookup table* is a circuit $\mathsf{Tab}$ that maps $`h\in\{0,1\}^{n_{\mathrm{h}}}`$ to $(1,\gamma_h)$ if $h\le D$, and to zeros otherwise. Each output bit is computed separately, in depth exactly $`2n_{\mathrm{h}}`$. For the $p$-th output bit and every $`h'\in\{0,1\}^{n_{\mathrm{h}}-1}`$, one gate reads the first bit $v$ of $h$ as both its operands, and outputs $\mathsf{Tab}(vh')[p]$. A binary tree of multiplexers, of depth $`2(n_{\mathrm{h}}-1)`$ and controlled by the other bits of $h$, picks one of these $`2^{n_{\mathrm{h}}-1}`$ values. One gate $`\mathrm{pr}_1`$ follows.

The circuit $\Phi^{+}(h,z,f;\xi)$ looks up $`\mathsf{pk}_{u_h}`$ and $T_h$ in $\mathsf{Tab}(h)$, and applies $\Phi$ to $z$, $f$, these two and $\xi$. It is padded to depth $`d_{\Psi}-1`$ with gates $`\mathrm{pr}_1`$. For $`h<D`$, its evaluation under encryption is

```math
\tilde{\Phi}(h,z,f)=\mathsf{Eval}_{\mathrm{AND}}\Big([\![1]\!]^{[u_h+d_{\Psi}]},\;\widehat{\Phi^{+}}\big([\![(h,z,f)]\!]^{[u_h+1]},\;\widehat{\mathsf{sk}}_{u_h}^{[u_h+1]}\big)\Big),
```

a ciphertext of level $`u_h+1+d_{\Psi}`$.

The circuit $\mathsf{Acc}$ will have to compute $\tilde{\Phi}$, but it must not contain the table. Every gate of $\mathsf{Acc}$ costs a ciphertext in the proof, so proofs would then be longer than the whole table. Fortunately, in $\tilde{\Phi}(h,z,f)$ the height is trivially encrypted, and so the table's output wires are assigned trivial encryptions of the bits of $\gamma_h$, all at one known level. Hence $\tilde{\Phi}(h,z,f)$ can be computed without the table, from $z$, $f$, $`\mathsf{pk}_{u_h}`$, $T_h$ and the evaluation keys of the levels $`u_h,\ldots,u_h+d_{\Psi}`$. So $\mathsf{Acc}$ needs just one entry $\gamma$ of the table, which it takes as an input.

**Definition 31 (records, violations and proofs, leveled case).** Fix an index $\beta$ and public parameters $\mathsf{pp}$. A *record* is a string $`R=(m,h,z,f,w,(z_j,f_j)_{j\le r},\pi)`$. If $m\le r$, the step that it describes is $\nu(R)=((h,z);(h-1,z_1),\ldots,(h-1,z_m);w)$.

A record is *accepted* if $h\le D$ and $\mathsf{Acc}(R,\gamma_h)=1$. The circuit $\mathsf{Acc}(R,\gamma)$ contains the bits of $\mathsf{crs}$ as constants, and tests two conditions, in which the components of $\gamma$ are named as in $\gamma_h$.

- **(Compliance, leveled case)** We have $m\le r$, and $(z;z_1,\ldots,z_m;w)$ is a compliant tuple of $\mathbb{C}$ for the index in $\gamma$.
- **(Selection proof, leveled case)** If $m\ge 1$, then $h\ge 1$ and $\mathsf{SVerify}(\mathsf{crs},\boldsymbol{ek},\sigma,f^{[u_h]},\pi)=1$. Here $\boldsymbol{ek}$ is the block in $\gamma$, and $`\sigma_{2j-1}=\tilde{\Phi}(h-1,z_j,f_j)`$ and $`\sigma_{2j}=f_j^{[u_{h-1}]}`$ for $j\le r$. The ciphertexts $\tilde{\Phi}(h-1,z_j,f_j)$ are computed from the last three components of $\gamma$, without the table, and all levels are computed from the lowest level of $\boldsymbol{ek}$.

For a tuple $G$ of deciders, a *violation* is an accepted record such that $(h,z)$ is bad and $\operatorname{pt}(f^{[u_h]})=0$.

Let $\alpha(R)$ list the values of all gates of $\mathsf{Acc}$ on $(R,\gamma_h)$. The circuit $\Theta(R,\alpha)$ checks a claimed list $\alpha$. It outputs $1$ exactly when $h\le D$, every gate's value in $\alpha$ is the value of that gate on its operands, and the output gate's value in $\alpha$ is $1$. The operands are read from $R$, from $\gamma_h$ in the table, and from $\alpha$. The *violation predicate* is the circuit

```math
\Psi(R,\alpha,\xi)=\mathrm{AND}\big(\Theta(R,\alpha),\;\Phi^{+}(h,z,f;\xi)\big),
```

of depth $`d_{\Psi}`$. Its evaluation under encryption is $\mathsf{Test}(e)=\hat{\Psi}(e)$, for a tuple $e$ of ciphertexts of one level.

A *proof* for $(h,z)$ is a pair $(R,e)$ of a record with message $(h,z)$, written without the components $h$ and $z$, and a tuple $e$ of strings in $`\{0,1\}^{\kappa}`$, one for each input wire of $\Psi$. It is *accepting* if $R$ is accepted and $f^{[u_h]}=\mathsf{Test}(e^{[h\delta]})$.

So $\Theta(R,\alpha)=1$ if and only if $R$ is accepted and $\alpha=\alpha(R)$. To see that $\Psi$ has the stated depth, suppose that $\mathsf{Acc}$ has at most $2^{\mu}-2$ gates, as our choice of $\mu$ will ensure. Then $\Theta$ is a conjunction of at most $2^{\mu}$ bits, each computed in depth $2$ from input wires and wires of the table. Its depth is at most $`2n_{\mathrm{h}}+2+\mu\le d_{\Psi}-1`$, and we pad it to $`d_{\Psi}-1`$ with gates $`\mathrm{pr}_1`$.

Once again the definitions do not refer to themselves. The number $\mu$ determines $`d_{\Psi}`$, the levels and $\mathsf{SVerify}$, and then $\Phi^{+}$, $\tilde{\Phi}$, $\mathsf{Acc}$, $\Theta$ and $\Psi$ are defined in this order. From here on we can follow Section 4, beginning with the counterpart of Lemma 16.

**Lemma 32 (properties of $\mathsf{Test}$, leveled case).**

- (a) If $R$ is an accepted record with message $(h,z)$ and flag $f$, and $`h<D`$, then

  ```math
  \mathsf{Test}\big([\![(R,\alpha(R))]\!]^{[u_h+1]},\;\widehat{\mathsf{sk}}_{u_h}^{[u_h+1]}\big)=\tilde{\Phi}(h,z,f).
  ```

If $\mathsf{pp}$ encrypts a tuple $G$ of deciders, then the following also hold.

- (b) For $`h<D`$ and all $`z\in\{0,1\}^{n_{\mathrm{z}}}`$ and $`f\in\{0,1\}^{\kappa}`$, we have $\operatorname{pt}(\tilde{\Phi}(h,z,f))=1$ if and only if $(h,z)$ is bad and $\operatorname{pt}(f^{[u_h]})=0$.
- (c) Suppose that $`\mathsf{Key}(\mathsf{pk}_i,\xi)=0`$ for all $i$ and all $`\xi\ne\mathsf{sk}_i`$. If $e$ is a tuple of ciphertexts of one level with $\operatorname{pt}(\mathsf{Test}(e))=1$ and $\operatorname{pt}(e)=(R,\alpha,\xi)$, then $R$ is a violation.
- (d) If $R$ is a violation and $\nu(R)$ is not a $G$-fault, then $m\ge 1$ and $\operatorname{pt}(f^{[u_h]})\ne\bigvee_j\operatorname{pt}(\sigma_j)$ for the ciphertexts $\sigma_j$ of its selection proof.

*Proof.* (a) As in Lemma 16(a), the output wire of $\Theta$ is assigned the trivial encryption $`[\![1]\!]^{[u_h+d_{\Psi}]}`$, and the wires of $\Phi^{+}$ are assigned the same ciphertexts as in $\tilde{\Phi}(h,z,f)$.

(b) The plaintext is $`\Phi(z,f,\mathsf{pk}_{u_h},T_h;\mathsf{sk}_{u_h})`$. Here $`\mathsf{Key}(\mathsf{pk}_{u_h},\mathsf{sk}_{u_h})=1`$, $`\mathsf{Dec}(\mathsf{sk}_{u_h},T_h)=\langle G_h\rangle`$ and $`\mathsf{Dec}(\mathsf{sk}_{u_h},f)=\operatorname{pt}(f^{[u_h]})`$.

(c) By Lemma 10(a), $\Psi(R,\alpha,\xi)=1$. Since $\Theta$ outputs $1$, the record $R$ is accepted. Since $\Phi^{+}$ outputs $1$, we have $`\mathsf{Key}(\mathsf{pk}_{u_h},\xi)=1`$, and so $\xi$ is the true key $`\mathsf{sk}_{u_h}`$. The rest of $\Phi$ then says that $G_h(z)=0$ and $\operatorname{pt}(f^{[u_h]})=0$.

(d) As in Lemma 16(d), one of the inputs of $\nu(R)$ is bad. So $m\ge 1$, and hence $h\ge 1$. Since $R$ is accepted with the true public data $\gamma_h$, part (b) applies at height $h-1$, and shows that one of this input's two marks decrypts to $1$. But the flag of a violation decrypts to $0$. ∎

### The system with levels

The algorithms are those of Construction 17, with levels attached. The main difference is in the candidates: an input's record now enters with its gate values and its encrypted key.

**Construction 33 (the PCD system, leveled case).**

- *Generators.* $\mathbb{G}$ runs $`\mathsf{KG}(1^{\lambda},1^{i_{\mathrm{max}}})`$ and $\mathsf{SGen}$, and draws $`T_h\gets\mathsf{Enc}(\mathsf{pk}_{u_h},0^{n_{\mathrm{t}}})`$ for $h\le D$. The trapdoor generator $`\mathbb{G}_{\mathrm{td}}(G)`$ draws $`T_h\gets\mathsf{Enc}(\mathsf{pk}_{u_h},\langle G_h\rangle)`$ instead, and sets $`\mathsf{td}=(\mathsf{pp},G,(\mathsf{sk}_i)_{i\le i_{\mathrm{max}}})`$.

- *Verifier.* $\mathbb{V}$ checks that $R$ is accepted and that $f^{[u_h]}=\mathsf{Test}(e^{[h\delta]})$.

- *Prover, at a source* $`((h,z);\,;w)`$. $\mathbb{P}$ outputs $(R,e)$, where $e$ consists of trivial encryptions $`[\![0]\!]`$, the flag $f$ is $\mathsf{Test}(e^{[h\delta]})$ without its level, and $R=(0,h,z,f,w,0,\ldots,0)$.

- *Prover, at a step with inputs.* Take a compliant tuple with an output of height $h$ and $m\ge 1$ inputs, and accepting proofs $(R_j,e_j)$ for the inputs, padded to $r$ proofs as in Construction 17. Each input $j\le r$ supplies two candidates with their marks,

  ```math
  K_{2j-1}=\big([\![(R_j,\alpha(R_j))]\!],\;\widehat{\mathsf{sk}}_{u_{h-1}}\big)^{[u_{h-1}+1]},\qquad\sigma_{2j-1}=\tilde{\Phi}(h-1,z_j,f_j),
  ```

  ```math
  K_{2j}=e_j^{[(h-1)\delta]},\qquad\sigma_{2j}=f_j^{[u_{h-1}]}.
  ```

  The prover selects $`K_{*}=\mathsf{Mux}(\sigma;K_1,\ldots,K_{2r})`$, and lets $e$ and $f$ be $`K_{*}`$ and $`\mathsf{Test}(K_{*})`$ without their levels. It gets $\pi$ by running $\mathsf{SProve}$ on $\mathsf{crs}$, $`\boldsymbol{ek}_{(h-1)\delta,d}`$, $\Psi$ and $`K_1,\ldots,K_{2r}`$, with no common inputs $Y$. It outputs $(R,e)$ with $`R=(m,h,z,f,w,(z_j,f_j)_{j\le r},\pi)`$.

- *Extractor.* $\mathbb{E}$ outputs $\nu(R)$ if $\operatorname{pt}(f^{[u_h]})=0$, and otherwise $\nu(R')$ for the record $R'$ in $\operatorname{pt}(e^{[h\delta]})$.

**Theorem 34 (PCD for layered predicates).** Let a leveled homomorphic encryption scheme with a chain of keys (Definition 27) and an index batch argument be given. Let $\mathbb{C}$ be a compliance predicate and $\bar{s}$ a polynomial. Then there is a polynomial $p$ with the following property. For every polynomially bounded $D\ge 1$, there is an integer $\mu\ge 1$ for which Construction 33 is a PCD system for $\mathbb{C}[D]$ with

- fixed proof length at most $p(\lambda,\log D)$,
- public parameters of length at most $D\cdot p(\lambda,\log D)$, and
- fault extraction for tuples of deciders of size at most $\bar{s}$.

*Proof.* As in Theorem 18, we first make $\Psi$ fit. We need a $\mu$ for which $\mathsf{Acc}$ has at most $2^{\mu}-2$ gates, and $\Psi$ has at most $M=2^{\mu}$ wires.

*Lengths.* For every $\mu\ge 1$ we have $`d_{\Psi},d\le\operatorname{poly}(\lambda)+O(\mu+\log D)`$, and hence $`\log i_{\mathrm{max}}=O(\log(\lambda\mu D))`$. So $\mathsf{SVerify}$ has size at most $\operatorname{poly}(\lambda,\mu,\log D)$, by Proposition 28, and $|\gamma_h|\le d\operatorname{poly}(\lambda)$. Besides $\mathsf{SVerify}$, the circuit $\mathsf{Acc}$ contains $\mathbb{C}$, arithmetic for the levels, and the computation of $r$ ciphertexts $\tilde{\Phi}(h-1,z_j,f_j)$. Each of these takes $`O(d_{\Psi})`$ applications of $\mathsf{Eval}$ for every gate of $\Phi$, and $`O(d_{\Psi})`$ more, at fixed offsets from the lowest level of the block. The circuit $\Psi$ has $`O(|\mathsf{Acc}|+D|\gamma_h|+|\Phi|+d_{\Psi})`$ wires, where the second term is the table.

So everything but the table is polynomial in $\lambda$, $\mu$ and $\log D$. That is, there is an integer constant $a$ such that $(\lambda\mu\lceil\log(D+2)\rceil)^a$ bounds both $|\mathsf{Acc}|+2$ and the number of input wires of $\Psi$, and $D$ times this quantity bounds the number of all wires of $\Psi$. Let $\mu$ be the least positive integer with

```math
2^{\mu}\ge D\,(\lambda\mu\lceil\log(D+2)\rceil)^a.
```

Then $\mathsf{Acc}$ and $\Psi$ both fit, and $\mu=O(\log(\lambda D))$. A proof consists of a record and one ciphertext for each input wire of $\Psi$. The parameters consist of the keys of $O(Dd)$ levels, the $D+1$ tuples $T_h$, and $\mathsf{crs}$. The two bounds on lengths follow.

*Completeness.* This holds for arbitrary tuples $T_h$. At a source it holds by construction. Take a compliant tuple with inputs and with an output of height $h$, and let $i=(h-1)\delta$. Lemma 32(a) and the acceptance of $(R_j,e_j)$ give $`\mathsf{Test}(K_{2j-1})=\sigma_{2j-1}`$ and $`\mathsf{Test}(K_{2j})=\sigma_{2j}`$. By (3), all levels in the evaluations of $\Psi$ lie in $`\{i,\ldots,i+d_1\}`$. So $\mathsf{SVerify}$ accepts $\pi$ by Proposition 28, and $R$ is accepted. Also by (3), $`K_{*}`$ and $`\mathsf{Test}(K_{*})`$ have exactly the levels $h\delta$ and $u_h$ that the verifier gives to $e$ and $f$. Hence $f^{[u_h]}=\mathsf{Test}(e^{[h\delta]})$.

*Trapdoor hiding.* Use a hybrid argument over the ciphertexts in the tuples $T_h$, with IND-CPA security at the levels $u_h$.

*Extraction.* By uniqueness of secret keys, the hypothesis of Lemma 32(c) holds except with negligible probability. The proof is then that of Theorem 18, with Lemma 32 in place of Lemma 16. The adversary against selection soundness also outputs the lowest level $(h'-1)\delta$, where $h'$ is the height of the violation $R'$. ∎

Our remedies have a price. Since $e$ encrypts the values of all gates of $\mathsf{Acc}$, the polynomial $p$ depends on $\mathbb{C}$ and $\bar{s}$, unlike $p_1$ and $p_2$ in Theorem 18. And since $\Psi$ contains the lookup table, our bounds on the running times of $\mathbb{V}$ and $\mathbb{P}$ are polynomial in $D$, although the proofs are short. If the lengths in Definition 11 can be computed in time $\operatorname{poly}(\lambda,\log M,S)$, as they can for the argument of Theorem 12, then $\mathbb{V}$ runs in time $D\cdot\operatorname{poly}(\lambda,\log D)$.

The reductions also lose more as $D$ grows. The probability in the extraction condition is at most $`M(\varepsilon_{\mathrm{ind}}+\varepsilon_{\mathrm{ss}})`$, as in Section 5, plus the probability that secret keys are not unique. The level that the adversary names is a constant of the index circuit and costs no further factor, but now $M\ge D$. For the scheme of Theorem 49, the added probability is at most $`(i_{\mathrm{max}}+1)2^{-\lambda}`$, with $`i_{\mathrm{max}}=(D-1)\delta+d`$ as in Definition 29. The advantage against trapdoor hiding is at most $`2(i_{\mathrm{max}}+1)\varepsilon_A+2(D+1)n_{\mathrm{t}}2^{-\kappa}`$, with $\varepsilon_A$ as in Lemma 50(c). To see this, under each generator make the keys uniform by that lemma, and then each ciphertext in the $T_h$ by Lemma 47.

### Merging proofs of different heights

In the layered predicate, all inputs of a step lie exactly one height below its output. Strangers will bring proofs of different heights, so we let the prover first raise the lower ones, by steps that only copy their message.

**Corollary 35 (PCD of bounded depth).** Let $\mathbb{C}$ be a compliance predicate, $\bar{s}$ a polynomial and $D\ge 1$ polynomially bounded. Under LWE, $\mathbb{C}^{\le D}$ (Definition 8) has a PCD system with fixed proof length $\operatorname{poly}(\lambda,\log D)$, public parameters of length $D\cdot\operatorname{poly}(\lambda,\log D)$, and fault extraction for deciders of size at most $\bar{s}$ that ignore heights. The polynomials depend on $\mathbb{C}$ and $\bar{s}$.

*Proof.* Add to $\mathbb{C}$ the copying steps $(z;z;w_0)$ for all $z$, where $w_0$ is a new value of the local data. Use the system of Theorem 34 for the new predicate, with the scheme of Theorem 49, the batch argument of Theorem 12, and $\beta_h=\beta$ and $G_h=G$ for all $h$. For a step to height $h$, the prover first computes accepting proofs for the messages $(h-1,z_j)$, by means of the tuples $((h'+1,z_j);(h',z_j);w_0)$. Since the decider ignores heights, a copying step is never a fault. So every fault is one of the given predicate. ∎

Deciders that read heights are covered too, by the device in the proof of Corollary 39. Add the copying steps to $`\mathbb{C}^{\le D}`$ itself, so that a message carries its own height besides that of the layer, and let the deciders ignore only the latter. The predicate grows by $O(r\log D)$ wires for the heights, which the count of lengths in Theorem 34 allows.

An input of height $h_j$ needs $h-1-h_j$ copying steps. So one merge can take up to $r(D-1)$ further runs of the prover of Theorem 34. Each run evaluates the whole lookup table, so such a merge takes time at least quadratic in $D$.

For the trapdoor languages of Corollary 20, this gives mergeable arguments whose instances carry a height of at most $D$. Brakerski, Farber Brodsky, Paneth and Solomon have two neighboring results under LWE. Their Theorem 1.1 needs no bound on the depth, and its proofs grow with the depth. Their Theorem 1.7 has short proofs for histories that are paths.

## 7. Algorithms that do not depend on the decider, from rate-1 batch arguments

So far the generator, the prover and the verifier have all grown with the bound $\bar{s}$, because they must have room for an encrypted decider. Our third system leaves the decider to the extractor alone. It is the natural recursive construction: a proof consists of the last step, and a batch argument that the inputs of this step have accepting proofs.

For this to work, proofs must not swell as they nest. If a batch argument for two statements were twice as long as one witness, the length would double at every height. So we use an argument of *rate 1*, whose proof is about as long as one witness, plus a fixed overhead.

A proof that short has room for only one of its two witnesses, and the key of the batch argument secretly decides which one can be extracted. Our extractor would like to walk back along bad inputs, as in Section 1, but it must choose left or right at every height before it sees the proof. So it guesses. Suppose that an adversary honestly proves a full binary tree of height $3$, in which the bad messages are those on the path from one of the eight sources to the root. The three keys hide one of the eight paths, and the extractor reaches the faulty source if it is the same path. The adversary cannot see the guess and so cannot avoid it, and the extractor succeeds about one time in eight.

The construction and its factor $2$ for each height follow [Paneth and Pass](https://eprint.iacr.org/2023/1394) (Section 1.2.2), who merge segments of a RAM computation in this way.

### Rate-1 batch arguments

Here the two statements are given by one Turing machine $\mathcal{M}$. Statement $`b\in\{0,1\}`$ says that $\mathcal{M}$ accepts $(b,w_b)$ within $t$ steps, for some witness $w_b$.

**Definition 36 (rate-1 batch argument).** A *rate-1 somewhere-extractable batch argument for two statements* has a function $\eta(\lambda)=O(1/\lambda)$, a polynomial $\alpha(\lambda)$, and the following polynomial-time algorithms.

- $\mathsf{Gen}(1^{\lambda})\to\mathsf{key}$ and $\mathsf{TGen}(1^{\lambda},b)\to(\mathsf{key},\mathsf{td})$, for $`b\in\{0,1\}`$, are probabilistic. The keys that they output are indistinguishable.
- $\mathsf{Prove}(\mathsf{key},\mathcal{M},1^t,(w_0,w_1))\to\pi$, $`\mathsf{Verify}(\mathsf{key},\mathcal{M},t,\pi)\in\{0,1\}`$ and $\mathsf{Extract}(\mathsf{td},\pi)\to w$ are deterministic. $\mathsf{Verify}$ runs in time $\operatorname{poly}(\lambda+|\mathcal{M}|+|\pi|+\log t)$.

We require two conditions.

- **(Completeness and rate)** Let $\mathsf{key}$ be in the support of $\mathsf{Gen}(1^{\lambda})$, let $n\le t\le 2^{\lambda}$, and let $`w_0,w_1\in\{0,1\}^n`$. If a Turing machine $\mathcal{M}$ accepts $(b,w_b)$ within $t$ steps for both $b$, then $\pi=\mathsf{Prove}(\mathsf{key},\mathcal{M},1^t,(w_0,w_1))$ satisfies $\mathsf{Verify}(\mathsf{key},\mathcal{M},t,\pi)=1$ and $|\pi|\le(1+\eta)n+\alpha$.
- **(Somewhere extraction)** Let $`b\in\{0,1\}`$ and $(\mathsf{key},\mathsf{td})\gets\mathsf{TGen}(1^{\lambda},b)$. Every adversary that receives $\mathsf{key}$ has only a negligible probability of outputting $(\mathcal{M},1^t,\pi)$ such that $\mathsf{Verify}(\mathsf{key},\mathcal{M},t,\pi)=1$ while $\mathcal{M}$ does not accept $(b,\mathsf{Extract}(\mathsf{td},\pi))$ within $t$ steps.

Batch arguments of rate 1 were built from LWE by [Devadas, Goyal, Kalai and Vaikuntanathan](https://eprint.iacr.org/2022/1236) and by [Paneth and Pass](https://eprint.iacr.org/2023/1394), whose Theorems 1.4 and 3.1 give $\eta=3/\lambda$. [Döttling, Malavolta and Paneth](https://eprint.iacr.org/2026/003) (Theorem 1) reach $\eta=0$ with a short key. Our definition is fitted to this page, so the results below take it as a hypothesis. It asks for a key that does not depend on $n$ and for completeness under every key, and it fixes neither $n$ nor $t$ in advance. Definition 2.8 of Paneth and Pass, with unbounded witness length, has such a key and completeness with probability $1$. But its verifier is not given $t$, and its extraction is stated for $n$ and $t$ that are fixed beforehand as polynomials in $\lambda$. Döttling, Malavolta and Paneth describe the key of Devadas et al. as polynomial in the length of a witness.

Our proof uses less than the definition. Each key below serves one length $n$ and one bound $t$, both fixed before it is drawn. So Theorem 38 also holds if the generators receive $1^n$ and $t$, if $\mathsf{Verify}$ may also take time polynomial in $n$, and if the conditions hold for all polynomially bounded $n$ and $t$ that are fixed in advance. The keys may then grow with the proof length.

### The system

Each height gets its own key. A step multiplies the length of a proof by $1+\eta$ and adds a fixed amount. We run the batch argument at a security parameter large enough that $\eta\le 1/D$, so that the product of $D$ such factors is less than $3$.

**Construction 37 (PCD from rate-1 batch arguments).** Let $\mathbb{B}$ be a compliance predicate of arity $2$, with $`n_{\mathrm{z}},n_{\mathrm{w}},n_{\beta}`$ as in Definition 1, and let $D\ge 1$ be polynomially bounded. The system is for the layered predicate $\mathbb{B}[D]$ of Definition 8.

Since Definition 36 stays true for larger $\eta$ and $\alpha$, we may assume that $\eta(\lambda)=c_0/\lambda$ for an integer $c_0\ge 0$, and that the coefficients of $\alpha$ are nonnegative integers. We use the batch argument with security parameter $`\lambda'=c\,(\lambda+D)`$ and time bound $t$, where the integer constant $c$ and the number $t$ are fixed below, and write $\eta=\eta(\lambda')$ and $\alpha=\alpha(\lambda')$. Let $`n_0=O(n_{\mathrm{z}}+n_{\mathrm{w}})`$ bits be enough to encode two messages, local data, a number $m\le 2$ and one further bit. The lengths at the successive heights are

```math
\mathsf{len}_0=n_0,\qquad\mathsf{len}_h=\lceil(1+\eta)\,\mathsf{len}_{h-1}\rceil+\alpha+n_0\quad(h\ge 1).
```

- *Generator.* It outputs $`\mathsf{pp}=(\mathsf{key}_1,\ldots,\mathsf{key}_D)`$, with $`\mathsf{key}_h\gets\mathsf{Gen}(1^{\lambda'})`$.

- *Verifier.* A string $`\Sigma\in\{0,1\}^{\mathsf{len}_h}`$ is *accepted* for $(h,z)$ if it encodes $(m,z_0,z_1,w,\pi)$, with $\pi$ padded by a bit $1$ and then zeros, and one of the following holds.

  - $m=0$, and $`(z;\,;w)`$ is a compliant tuple of $`\mathbb{B}_{\beta}`$.
  - $m\ge 1$ and $h\ge 1$. The step, which is $(z;z_0,z_1;w)$ if $m=2$ and $(z;z_0;w)$ with $z_1=z_0$ if $m=1$, is a compliant tuple of $`\mathbb{B}_{\beta}`$. And $`\mathsf{Verify}(\mathsf{key}_h,\mathcal{M},t,\pi)=1`$ for the machine

    ```math
    \mathcal{M}=\mathcal{M}_{h-1}[\beta,\mathsf{key}_1,\ldots,\mathsf{key}_{h-1},z_0,z_1],
    ```

    which accepts $(b,\Sigma')$ if and only if $`\Sigma'\in\{0,1\}^{\mathsf{len}_{h-1}}`$ is accepted for $(h-1,z_b)$.

  An accepting proof for $(h,z)$ is an accepted string followed by $`\mathsf{len}_D-\mathsf{len}_h`$ zeros.

- *Prover.* At a source it encodes $m=0$ and the local data. At a step with inputs, let $`\Sigma_0,\Sigma_1\in\{0,1\}^{\mathsf{len}_{h-1}}`$ be the accepted strings in the proofs of the inputs, with $\Sigma_1=\Sigma_0$ if $m=1$. The prover encodes the step together with $`\pi=\mathsf{Prove}(\mathsf{key}_h,\mathcal{M},1^t,(\Sigma_0,\Sigma_1))`$.

The definition of acceptance is recursive, but checking it involves no recursion. The verifier only writes down $\mathcal{M}$, without running it, and calls $\mathbb{B}$ and $\mathsf{Verify}$ at most once each. The machine does the same one height lower. Its description consists of a fixed program and of data, namely $1^{\lambda}$, $1^{\lambda'}$, $h-1$, $t$, the strings in brackets and a copy of the program, so for $h\ge 2$ it can write down the machines $`\mathcal{M}_{h-2}[\ldots]`$.

This is why one time bound serves all heights. We have $(1+\eta)^D=O(1)$, since $\eta=O(1/\lambda')$ and $D\le\lambda'$. So as long as $\log t\le\lambda'$, the verifier and the machines run within a time $`t_0\ge\mathsf{len}_D`$ that is a polynomial in $\lambda'$, $D$ and the lengths and sizes in $\mathbb{B}$, with nonnegative integer coefficients that depend on neither $c$ nor $t$. We put $t=t_0$, and take $c$ so large that $\log t\le\lambda'$ and $\eta\le 1/D$ for all $\lambda$. By induction, for $h\le D$,

```math
\mathsf{len}_h\le(1+\eta)^h(h+1)(\alpha+n_0+1)\le 3\,(h+1)(\alpha+n_0+1).
```

**Theorem 38 (PCD from rate-1 batch arguments).** Let a batch argument as in Definition 36 be given. Construction 37 is a PCD system for $\mathbb{B}[D]$ with fixed proof length $`O(D)\cdot(n_{\mathrm{z}}+n_{\mathrm{w}}+\operatorname{poly}(\lambda+D))`$, and with $D$ keys of the batch argument as public parameters. For every $\bar{h}\le D$ that can be computed in polynomial time and every polynomial $\bar{s}$, it has fault extraction with loss $2^{\bar{h}}$ for deciders of size at most $\bar{s}$, on the messages of height at most $\bar{h}$.

*Proof.* For completeness, the machine accepts both witnesses within $t$ steps. So $\mathsf{Verify}$ accepts $\pi$, and $`|\pi|+n_0\le\mathsf{len}_h`$.

*The extractor.* The trapdoor generator $`\mathbb{G}_{\mathrm{td}}`$ guesses a path, as uniform bits $`b_1,\ldots,b_{\bar{h}}`$. It draws $`(\mathsf{key}_h,\mathsf{td}_h)\gets\mathsf{TGen}(1^{\lambda'},b_h)`$ for $h\le\bar{h}$, and $`\mathsf{key}_h\gets\mathsf{Gen}(1^{\lambda'})`$ for $h>\bar{h}$. The extraction trapdoor consists of $\mathsf{pp}$, $G$ and $`(b_h,\mathsf{td}_h)_{h\le\bar{h}}`$.

A *bad accepted pair* is a bad message $(h,z)$ with a string $\Sigma$ that is accepted for it. The string then holds a legal step with this output, and a proof $\pi$. An accepting proof of a bad message begins with such a string. The extractor starts from this pair, and repeats the following *iteration* while its pair is bad and accepted.

1. If the step in $\Sigma$ is a fault, output it and halt.
2. Otherwise, if the input $`(h-1,z_{b_h})`$ is bad, replace the pair by this input and $`\mathsf{Extract}(\mathsf{td}_h,\pi)`$.
3. Otherwise the guess was wrong, so halt.

At height $0$ a step is a source, so a bad accepted pair of height $0$ always holds a fault.

*Hybrid experiments.* We switch the keys one at a time, from the top down. For $0\le h\le\bar{h}$, the experiment $`\mathsf{Hyb}_h`$ generates the keys $`\mathsf{key}_{h'}`$ with $`h<h'\le\bar{h}`$ as $`\mathbb{G}_{\mathrm{td}}`$ does, and all others by $\mathsf{Gen}$. It then runs the adversary, and gives up unless the event $Q$ of Definition 7 occurs, that is, unless the output is a bad message of height at most $\bar{h}$ with an accepting proof. Starting from the pair in this output, it performs iterations as long as the height is greater than $h$. Let $p_h$ be the probability that $`\mathsf{Hyb}_h`$ does not give up and ends with a fault, or with a bad accepted pair of height at most $h$. Then $`p_{\bar{h}}`$ is the probability on the left of Definition 7, and $p_0$ is the one on the right. We claim that

```math
p_{h-1}\;\ge\;\frac{1}{2}\,p_h-\varepsilon\qquad(1\le h\le\bar{h})\qquad\text{(4)}
```

for a negligible $\varepsilon$ that does not depend on $h$. This gives $`p_{\bar{h}}\le 2^{\bar{h}}(p_0+2\varepsilon)`$, as required.

*Proof of (4).* For $`b\in\{0,1\}`$, let $W_b$ be the event, in $`\mathsf{Hyb}_h`$, that the guess $b$ would do at height $h$. This means that $Q$ occurs and the iterations end

- with a fault, or with a bad accepted pair of height less than $h$; or
- with a bad accepted pair of height $h$ whose step is a fault or has a bad input $(h-1,z_b)$.

A legal step with a bad output is a fault or has a bad input, so $\Pr[W_0]+\Pr[W_1]\ge p_h$. A circuit of polynomial size can decide $W_b$ from $\mathsf{pp}$, the adversary's output and the trapdoors $`\mathsf{td}_{h'}`$ with $h'>h$. It needs no trapdoor for $`\mathsf{key}_h`$, so $\Pr[W_b]$ changes by a negligible amount if that key comes from $\mathsf{TGen}(1^{\lambda'},b)$. For a uniform $b=b_h$, the event $`W_{b_h}`$ then has probability at least $\frac{1}{2}p_h$ minus this amount.

Suppose that $`W_{b_h}`$ occurs, and that the iterations have reached a bad accepted pair of height $h$. The next iteration either outputs a fault or moves to the bad input $`(h-1,z_{b_h})`$. In the second case $\mathsf{Verify}$ accepts $\pi$ for the machine $\mathcal{M}$, which is computed from $`\mathsf{key}_1,\ldots,\mathsf{key}_{h-1}`$. By somewhere extraction, $\mathcal{M}$ accepts $`(b_h,\mathsf{Extract}(\mathsf{td}_h,\pi))`$ except with negligible probability, and this says that the new pair is bad and accepted. For each $\lambda$ we take the maxima of the two negligible quantities over $h\le\bar{h}$. ∎

As in Corollary 35, steps that only copy a message let us merge proofs of different heights.

**Corollary 39 (bounded depth, algorithms free of the decider).** Let $\mathbb{C}$ be a compliance predicate of arity $2$, let $D\ge 1$ be polynomially bounded, and let a batch argument as in Definition 36 be given. Then $\mathbb{C}^{\le D}$ has a PCD system with fixed proof length $`O(D)\cdot(n_{\mathrm{z}}+n_{\mathrm{w}}+\operatorname{poly}(\lambda+D))`$, and with $D$ keys of the batch argument as public parameters. For every $\bar{h}\le D$ that can be computed in polynomial time and every polynomial $\bar{s}$, it has fault extraction with loss $2^{\bar{h}}$ for deciders of size at most $\bar{s}$, on the messages of height at most $\bar{h}$. The generator, the prover and the verifier do not depend on $\bar{s}$.

*Proof.* Let $\mathbb{B}$ be $\mathbb{C}^{\le D}$ with the copying steps $(y;y;w_0)$ added, for all its messages $y$ and a new value $w_0$ of the local data. We use the system of Theorem 38 for $\mathbb{B}[D]$, and let a proof for $y=(h,z)$ be a proof for $(h,y)$ there. At a step with an output of height $h$ and inputs $y_j=(h_j,z_j)$, the prover first uses copying steps to turn the proofs for $(h_j,y_j)$ into proofs for $(h-1,y_j)$. Read a decider for $\mathbb{C}^{\le D}$ as one for $\mathbb{B}[D]$ that ignores the outer height. Then a copying step is never a fault, so every fault, without its outer heights, is a fault of $\mathbb{C}^{\le D}$. Messages and local data grow by $O(1+\log D)$ bits. ∎

### Beyond logarithmic height

The loss $2^{\bar{h}}$ is polynomial only at logarithmic height, where the tree size (Definition 2) is polynomial too. If $\bar{h}=\omega(\log\lambda)$, then $2^{-\bar{h}}$ is negligible, and Definition 7 is vacuous.

For logarithmic $D$, the unrolled history, of fewer than $2^{D+1}$ steps, is itself a proof of polynomial length, with loss $1$ and no assumption. Theorem 38 shortens it to the length of $O(D)$ steps and overheads, at the price of the loss. The height that counts is the one that a message shows, which an adversary chooses freely, since a source can have any height. So under polynomial hardness the theorem promises nothing for a message above logarithmic height, however shallow the honest histories are.

The inequality $`p_{\bar{h}}\le 2^{\bar{h}}(p_0+2\varepsilon)`$ is still of use there. Its $\varepsilon$ is the sum of the largest advantage in distinguishing keys and the largest probability of breaking somewhere extraction, over the adversaries that occur in the proof. So the conclusion of Lemma 6 holds up to height $D$ whenever every adversary's advantage against the batch argument, and its probability of finding a fault, are at most $2^{-D}$ times a negligible function. That is the case if both problems are subexponentially hard, and their security parameters grow as a large enough polynomial in $D$. The construction and the proof allow any polynomially bounded $\lambda'\ge c(\lambda+D)$ that can be computed in polynomial time. Paneth and Pass trade hardness for depth in the same way.

When the algorithms must be free of the decider, a large loss cannot always be avoided. If one-way functions exist, there is a predicate with no system whose proofs and loss are polynomial in $\lambda$ and $D$ and whose algorithms do not depend on $\bar{s}$, unless $D$ is logarithmic (Corollary B3 of [the companion page](lwe-proof-carrying-data.md)). That result limits fault extraction, and does not concern soundness.

## 8. The encryption scheme

We still owe the encryption schemes of Definitions 9 and 27, whose evaluation must be right on every string. One construction gives both. It is made of known parts, and the care goes into handling ciphertexts that an adversary chose.

We start from [Regev](https://doi.org/10.1145/1060590.1060603)'s encryption (2005). A ciphertext is a vector $c=(\boldsymbol{a},a_0)$ modulo $q$, and its *phase* under a secret $\boldsymbol{s}$ is $a_0+\langle\boldsymbol{a},\boldsymbol{s}\rangle\bmod q$. An honest encryption of a bit $b$ has phase $`b\,q/2`$ plus a little noise, and decryption rounds the phase to $0$ or $q/2$. Every vector has a phase, so every string decrypts to a bit.

Evaluation is the difficulty. Adding two fresh ciphertexts adds their bits modulo $2$. But an adversary can submit two ciphertexts whose phases lie just below $q/4$. Each decrypts to $0$, and their sum decrypts to $1$.

So we never do arithmetic on an operand in that way. We read $c$ as the description of a function of the secret key, $\mathsf{sk}\mapsto\mathsf{Dec}(\mathsf{sk},c)$, and evaluate this function on encryptions of the key's bits. This is Gentry's *bootstrapping* (2009). Those encryptions come from the key generator, and so does all the noise in the result. Whatever $c$ was, we obtain a ciphertext with little noise and the same plaintext. [Micciancio](https://eprint.iacr.org/2024/1545) (Theorem 6) also obtains full composability from bootstrapping. [Brakerski et al.](https://eprint.iacr.org/2023/1050) (Section 2.2) bootstrap against a malicious committer, with one key for each layer of a tree.

### Parameters and assumptions

In this section $w$ is the bit length of the modulus, and the bold $\boldsymbol{G}$ is a matrix, unrelated to the decider. The errors of LWE are bounded by $B$, and $`B_{\mathrm{out}}`$ will bound the noise after a gate. The modulus is the least power of $2$ that tolerates this noise.

**Definition 40 (parameters and encodings).** For $\lambda\ge 2$ and an integer $w\ge 1$ let

```math
q=2^w,\quad\kappa=(\lambda+1)w,\quad n_{\mathrm{s}}=\lambda w,\quad J=3\kappa,\quad B=2\lambda,\quad B_{\mathrm{out}}=2n_{\mathrm{s}}\kappa wB.
```

Let $w=w(\lambda)$ be the least integer with $`2^w>4B_{\mathrm{out}}`$, so that $q=O(\lambda^3\log^3\lambda)$ and $w\ge 5$.

- *Errors.* Let $\chi$ be a distribution on $\mathbb{Z}\cap[-B,B]$ that is *efficiently samplable*: a probabilistic polynomial-time algorithm outputs an integer in $[-B,B]$ whose distribution $\chi'$ has statistical distance at most $2^{-\lambda}$ from $\chi$. Let $`\chi^{*w}`$ be the distribution of the sum of $w$ independent samples from $\chi$. An element of $`\mathbb{Z}_q`$ is *bounded by* $\eta\ge 0$ if it is the residue of an integer in $[-\eta,\eta]$.
- *Strings as vectors.* A string $`c\in\{0,1\}^{\kappa}`$ is identified with the vector $`(\boldsymbol{a},a_0)\in\mathbb{Z}_q^{\lambda}\times\mathbb{Z}_q`$ whose entries are its consecutive blocks of $w$ bits, least significant bit first. The trivial encryptions are $`[\![b]\!]=(\mathbf{0},b\,q/2)`$.
- *The gadget.* The *bit decomposition* $`\boldsymbol{G}^{-1}(\boldsymbol{y})\in\{0,1\}^{\kappa}`$ of $`\boldsymbol{y}\in\mathbb{Z}_q^{\lambda+1}`$ is the corresponding string, as a column vector. The *gadget matrix* $`\boldsymbol{G}=I_{\lambda+1}\otimes(1,2,\ldots,2^{w-1})\in\mathbb{Z}_q^{(\lambda+1)\times\kappa}`$ puts the bits together again: $`\boldsymbol{G}\,\boldsymbol{G}^{-1}(\boldsymbol{y})=\boldsymbol{y}`$.
- *LWE matrices.* An *LWE matrix* with secret $`\boldsymbol{s}\in\mathbb{Z}_q^{\lambda}`$ and error distribution $\tilde{\chi}$ is a random matrix $\boldsymbol{A}$ over $`\mathbb{Z}_q`$ with $\lambda+1$ rows. Its first $\lambda$ rows form a uniform matrix $\bar{\boldsymbol{A}}$, and its last row is $-\boldsymbol{s}^{\mathsf{T}}\bar{\boldsymbol{A}}+\boldsymbol{n}^{\mathsf{T}}$, where the entries of $\boldsymbol{n}$ are independent samples from $\tilde{\chi}$. So the phases of its columns are the errors: $(\boldsymbol{s},1)^{\mathsf{T}}\boldsymbol{A}=\boldsymbol{n}^{\mathsf{T}}$.

One choice of $\chi$ is the discrete Gaussian with weights $e^{-x^2/(2\lambda)}$, whose standard deviation is about $\lambda^{1/2}$. Truncating it at $B=2\lambda$ changes it by at most $2e^{-2\lambda}$ in statistical distance. Bounded errors are what let correctness hold for every key, as in Remark 2.1 of [Yang, Yu and Susilo](https://eprint.iacr.org/2026/1756). The dimension $\lambda$ is not a security level, and Section 9 says where this choice reaches the block size of ML-DSA-65.

**Assumption 41 ($`\mathrm{LWE}_{\lambda,\chi}`$).** An LWE matrix with secret $`\boldsymbol{s}\gets\mathbb{Z}_q^{\lambda}`$, $`J+n_{\mathrm{s}}\kappa w`$ columns and error distribution $\chi$ is indistinguishable from a uniform matrix of the same dimensions.

**Assumption 42 ($`\mathrm{circLWE}_{\lambda,\chi}`$; Micciancio and Vaikuntanathan).** Let $`\boldsymbol{s}\gets\mathbb{Z}_q^{\lambda}`$, and let $`u=\boldsymbol{G}^{-1}(\boldsymbol{s},1)\in\{0,1\}^{\kappa}`$ list the bits of $(\boldsymbol{s},1)$. Let $\boldsymbol{P}$ consist of the independent columns

```math
\boldsymbol{p}_{k,k',j}=\big(\bar{\boldsymbol{a}},\;u_ku_{k'}2^j+e-\langle\bar{\boldsymbol{a}},\boldsymbol{s}\rangle\big),\qquad\bar{\boldsymbol{a}}\gets\mathbb{Z}_q^{\lambda},\;e\gets\chi\qquad(1\le k,k'\le\kappa,\;0\le j<w).
```

Let $\boldsymbol{A}$ be an LWE matrix with secret $\boldsymbol{s}$, $J$ columns and error distribution $\chi$, and let $`\boldsymbol{U}\gets\mathbb{Z}_q^{(\lambda+1)\times J}`$ be uniform. The pairs $(\boldsymbol{P},\boldsymbol{A})$ and $(\boldsymbol{P},\boldsymbol{U})$ are indistinguishable.

The matrix $\boldsymbol{P}$ encrypts every product of two bits of the secret, times every power of $2$. This is the quadratic circular assumption $\boldsymbol{g}$-$`\mathrm{circLWE}[\chi,\chi]`$ in the survey of Micciancio and Vaikuntanathan, "SoK: Learning with errors, circular security, and fully homomorphic encryption" (2024). We take it for $J$ samples and non-uniform adversaries, with the gadget $\boldsymbol{g}=(1,2,\ldots,2^{w-1})$, dimension $\lambda$ and modulus $q$, and write it with columns in place of rows.

Algorithms draw from $\chi'$ in place of $\chi$. Both assumptions involve only polynomially many samples, so each holds for $\chi'$ if it holds for $\chi$, and we may assume below that $\chi'=\chi$.

### Decrypting under encryption

The basic operation is a choice between two vectors, controlled by an encrypted bit $b$. The bit is encrypted as a matrix $`\boldsymbol{C}=\boldsymbol{A}'+b\,\boldsymbol{G}`$, where $\boldsymbol{A}'$ is an LWE matrix. This is the encryption of [Gentry, Sahai and Waters](https://eprint.iacr.org/2013/340), in the form of [Alperin-Sheriff and Peikert](https://eprint.iacr.org/2014/094), with the gadget of [Micciancio and Peikert](https://eprint.iacr.org/2011/501). For any two vectors $`\boldsymbol{v}_0`$ and $`\boldsymbol{v}_1`$,

```math
\boldsymbol{v}_0+\boldsymbol{C}\,\boldsymbol{G}^{-1}(\boldsymbol{v}_1-\boldsymbol{v}_0)=\boldsymbol{v}_b+\boldsymbol{A}'\,\boldsymbol{G}^{-1}(\boldsymbol{v}_1-\boldsymbol{v}_0).
```

Anyone can compute the left side. The right side is the chosen vector plus a sum of at most $\kappa$ columns of $\boldsymbol{A}'$, and this sum has a small phase whatever the two vectors are. This is the gate $\mathrm{CMux}$ of [Chillotti, Gama, Georgieva and Izabachène](https://eprint.iacr.org/2016/870).

Decryption is a sequence of such choices. Written in the bits $\mathsf{sk}[k]$ of the secret, the phase of $c$ is $`a_0+\sum_k\mathsf{sk}[k]\,d_k`$, where each $d_k$ is an entry of $\boldsymbol{a}$ times a power of $2$. So we keep a running sum $v$ that starts at $a_0$, and bit $k$ chooses whether to add $d_k$. For a small case, take $q=8$, a secret with one entry, and $c=(3,6)$, so that $(d_1,d_2,d_3)=(3,6,4)$. The secret $5$ has the bits $1,0,1$, and the sum runs $6\to 1\to 1\to 5$. It ends near $q/2$, so $c$ decrypts to $1$.

An evaluator does not know which path the sum takes, so it works backward through all of them. For each $k$ and each of the $q$ values of $v$, it computes an encrypted answer to the question "if the sum is $v$ before bit $k$, what will the result be?" After the last bit the answers are public, and every earlier answer is a choice between two later ones. The table has polynomial size because $q$ is polynomial. We let the two possible results be any vectors $`\boldsymbol{p}_0`$ and $`\boldsymbol{p}_1`$, so that the procedure chooses between them by the plaintext of $c$.

**Definition 43 (bootstrapping procedure).** Identify each $`k\in\{1,\ldots,n_{\mathrm{s}}\}`$ with a pair $(l,j')$, $1\le l\le\lambda$, $`0\le j'<w`$, so that position $k$ of $\boldsymbol{G}^{-1}(\boldsymbol{y})$ holds the bit of weight $2^{j'}$ of the $l$-th entry of $\boldsymbol{y}$. Let $`\mathsf{ek}=(\boldsymbol{C}_k)_{k\le n_{\mathrm{s}}}`$ be a tuple of matrices in $`\mathbb{Z}_q^{(\lambda+1)\times\kappa}`$, let $`c=(\boldsymbol{a},a_0)\in\{0,1\}^{\kappa}`$ and $`\boldsymbol{p}_0,\boldsymbol{p}_1\in\mathbb{Z}_q^{\lambda+1}`$, and put $d_k=a_l2^{j'}\bmod q$ for $k=(l,j')$. For $`k=n_{\mathrm{s}}+1,n_{\mathrm{s}},\ldots,1`$ and every $`v\in\mathbb{Z}_q`$, assign a vector in $`\mathbb{Z}_q^{\lambda+1}`$ to the pair $(k,v)$ by two rules.

- The pair $`(n_{\mathrm{s}}+1,v)`$ is assigned $`\boldsymbol{p}_1`$ if $`q/4\le v<3q/4`$, and $`\boldsymbol{p}_0`$ otherwise.
- If $(k+1,v)$ and $(k+1,v+d_k)$ are assigned $`\boldsymbol{v}_0`$ and $`\boldsymbol{v}_1`$, then $(k,v)$ is assigned $`\boldsymbol{v}_0+\boldsymbol{C}_k\,\boldsymbol{G}^{-1}(\boldsymbol{v}_1-\boldsymbol{v}_0)`$.

The vector assigned to $(1,a_0)$ is $`\mathsf{Boot}(\mathsf{ek},c;\boldsymbol{p}_0,\boldsymbol{p}_1)`$.

Only the $`n_{\mathrm{s}}`$ choices on the true path contribute noise to the result, and their contributions simply add. This is the benefit of evaluating decryption as a branching program, as [Brakerski and Vaikuntanathan](https://eprint.iacr.org/2013/541) do. The procedure itself is the *GINX bootstrapping* of [Gama, Izabachène, Nguyen and Xie](https://eprint.iacr.org/2014/283), here without rounding to a smaller modulus. Its fast relatives are the bootstrapped gates of [Ducas and Micciancio](https://eprint.iacr.org/2014/816) and the blind rotation of [Chillotti, Gama, Georgieva and Izabachène](https://eprint.iacr.org/2018/421).

### The scheme

To evaluate a gate, we look up its truth table by bootstrapping each operand separately. The second operand chooses an entry in each of the two rows, and the first operand chooses between the two results. The same construction serves a single key and a chain, and the only difference is the level $i^{+}$ under which the secret of level $i$ is encrypted.

**Construction 44 (the scheme $\mathsf{E}$).** For a chain of keys let $i^{+}=i+1$ for $`i<i_{\mathrm{max}}`$. A single key is treated as one level $0$, with $0^{+}=0$.

- $\mathsf{KG}$, *secret and public keys.* For every level $i$, sample $`\boldsymbol{s}_i\gets\mathbb{Z}_q^{\lambda}`$ and put $`\boldsymbol{t}_i=(\boldsymbol{s}_i,1)`$. The secret key $`\mathsf{sk}_i\in\{0,1\}^{n_{\mathrm{s}}}`$ lists the bits of $`\boldsymbol{s}_i`$ in the order in which they occur in $`\boldsymbol{G}^{-1}(\boldsymbol{t}_i)`$, so that the $l$-th entry is $`s_{i,l}=\sum_{j'}\mathsf{sk}_i[(l,j')]\,2^{j'}`$. The public key $`\mathsf{pk}_i=\boldsymbol{A}_i`$ is an LWE matrix with secret $`\boldsymbol{s}_i`$, $J$ columns and error distribution $\chi$.
- $\mathsf{KG}$, *evaluation keys.* For every level $i$ for which $i^{+}$ is defined and every $`k\le n_{\mathrm{s}}`$, let $`\boldsymbol{C}_{i,k}=\boldsymbol{A}'_{i,k}+\mathsf{sk}_i[k]\,\boldsymbol{G}`$, where $`\boldsymbol{A}'_{i,k}`$ is a fresh LWE matrix with secret $`\boldsymbol{s}_{i^{+}}`$, $\kappa$ columns and error distribution $`\chi^{*w}`$. Let $`\mathsf{ek}_i=(\boldsymbol{C}_{i,k})_{k\le n_{\mathrm{s}}}`$, and let $`\widehat{\mathsf{sk}}_i`$ be the tuple of the last columns of these matrices.
- $`\mathsf{Enc}(\mathsf{pk}_i,b;\boldsymbol{r})=\boldsymbol{A}_i\boldsymbol{r}+[\![b]\!]`$, for $`\boldsymbol{r}\in\{0,1\}^J`$.
- $`\mathsf{Dec}(\mathsf{sk}_i,c)`$ computes the phase $`\operatorname{ph}_i(c)=\langle\boldsymbol{t}_i,c\rangle=a_0+\langle\boldsymbol{a},\boldsymbol{s}_i\rangle\bmod q\in[0,q)`$ of $c=(\boldsymbol{a},a_0)$. It outputs $1$ if $`q/4\le\operatorname{ph}_i(c)<3q/4`$, and $0$ otherwise.
- $`\mathsf{Eval}_g(\mathsf{ek}_i,c,c')`$ computes $`\boldsymbol{p}_b=\mathsf{Boot}(\mathsf{ek}_i,c';[\![g(b,0)]\!],[\![g(b,1)]\!])`$ for $b=0,1$, and outputs $`\mathsf{Boot}(\mathsf{ek}_i,c;\boldsymbol{p}_0,\boldsymbol{p}_1)`$. The exception is that $`\mathsf{Eval}_g(\mathsf{ek}_i,[\![a]\!],[\![b]\!])=[\![g(a,b)]\!]`$.
- $\mathsf{Key}(\mathsf{pk},\xi)$ reads $\xi$ as the bits of a vector $`\boldsymbol{s}\in\mathbb{Z}_q^{\lambda}`$. It outputs $1$ if all entries of $(\boldsymbol{s},1)^{\mathsf{T}}\mathsf{pk}$ are bounded by $B$, and $0$ otherwise.

### Correctness and security

We first bound the noise of bootstrapping. The table is indexed by the modulus of $c$, while its entries are ciphertexts under the key that encrypts the secret's bits, and that key may have another dimension and modulus. [The companion page](lwe-proof-carrying-data.md) uses this freedom. Here we need only the last assertion of the lemma.

**Lemma 45 (bootstrapping into any dimension and modulus).** Let $\lambda_1\ge 1$, $q_1\ge 2$, $w_1=\lceil\log q_1\rceil$ and $\kappa_1=(\lambda_1+1)w_1$. Let $`\boldsymbol{G}_1=I_{\lambda_1+1}\otimes(1,2,\ldots,2^{w_1-1})`$ over $`\mathbb{Z}_{q_1}`$, and let $`\boldsymbol{G}_1^{-1}(\boldsymbol{y})\in\{0,1\}^{\kappa_1}`$ list the bits of the entries of $`\boldsymbol{y}\in\mathbb{Z}_{q_1}^{\lambda_1+1}`$, represented in $[0,q_1)$.

Let $`\mathsf{sk}\in\{0,1\}^{n_{\mathrm{s}}}`$ list the bits of $`\boldsymbol{s}\in\mathbb{Z}_q^{\lambda}`$ as in Construction 44, and let $\boldsymbol{t}'=(\boldsymbol{s}',1)$ with $`\boldsymbol{s}'\in\mathbb{Z}_{q_1}^{\lambda_1}`$. Let $`\mathsf{ek}=(\boldsymbol{C}_k)_{k\le n_{\mathrm{s}}}`$ be matrices in $`\mathbb{Z}_{q_1}^{(\lambda_1+1)\times\kappa_1}`$ such that all entries of $`(\boldsymbol{t}')^{\mathsf{T}}(\boldsymbol{C}_k-\mathsf{sk}[k]\,\boldsymbol{G}_1)`$ are bounded by $B_1$, as elements of $`\mathbb{Z}_{q_1}`$. For $`c\in\{0,1\}^{\kappa}`$ and $`\boldsymbol{p}_0,\boldsymbol{p}_1\in\mathbb{Z}_{q_1}^{\lambda_1+1}`$, define $\mathsf{Boot}$ as in Definition 43, on the same pairs $(k,v)$ with $`v\in\mathbb{Z}_q`$, but with vectors in $`\mathbb{Z}_{q_1}^{\lambda_1+1}`$ and with $`\boldsymbol{G}_1^{-1}`$ in the second rule. Then

```math
\mathsf{Boot}(\mathsf{ek},c;\boldsymbol{p}_0,\boldsymbol{p}_1)=\boldsymbol{p}_{\mathsf{Dec}(\mathsf{sk},c)}+\boldsymbol{v},\quad\text{with }\langle\boldsymbol{t}',\boldsymbol{v}\rangle\text{ bounded by }n_{\mathrm{s}}\kappa_1B_1.
```

In particular, for every output of $\mathsf{KG}$, every level $i$ for which $i^{+}$ is defined, and all $`c\in\{0,1\}^{\kappa}`$ and $`\boldsymbol{p}_0,\boldsymbol{p}_1\in\mathbb{Z}_q^{\lambda+1}`$,

```math
\mathsf{Boot}(\mathsf{ek}_i,c;\boldsymbol{p}_0,\boldsymbol{p}_1)=\boldsymbol{p}_{\mathsf{Dec}(\mathsf{sk}_i,c)}+\boldsymbol{v},\quad\text{with }\langle\boldsymbol{t}_{i^{+}},\boldsymbol{v}\rangle\text{ bounded by }n_{\mathrm{s}}\kappa wB.
```

*Proof.* Put $`\boldsymbol{A}'_k=\boldsymbol{C}_k-\mathsf{sk}[k]\,\boldsymbol{G}_1`$. By the identity for $\mathrm{CMux}$, the pair $(k,v)$ is assigned the vector of $`(k+1,v+\mathsf{sk}[k]\,d_k)`$ plus a sum of at most $\kappa_1$ columns of $`\boldsymbol{A}'_k`$. The inner product of that sum with $\boldsymbol{t}'$ is bounded by $\kappa_1B_1$. After $`n_{\mathrm{s}}`$ such moves from $(1,a_0)$ we reach $`(n_{\mathrm{s}}+1,v^{*})`$, with $`v^{*}=a_0+\sum_k\mathsf{sk}[k]\,d_k=a_0+\langle\boldsymbol{a},\boldsymbol{s}\rangle\bmod q`$. This pair is assigned $`\boldsymbol{p}_{\mathsf{Dec}(\mathsf{sk},c)}`$. In Construction 44 the errors in the evaluation key lie in $[-wB,wB]$, so the last assertion is the case $\lambda_1=\lambda$, $q_1=q$, $B_1=wB$. ∎

With a single key, security must hold although the evaluation key encrypts the secret under itself. A column of $`\boldsymbol{C}_{0,k}`$ has as its phase, up to noise, the bit $\mathsf{sk}[k]$ times a power of $2$ times an entry of $(\boldsymbol{s},1)$. That is a quadratic function of the secret's bits, which is why Assumption 42 is quadratic. We can assemble such a column from at most $w$ columns of $\boldsymbol{P}$, which is why its error is a sum of $w$ samples.

**Lemma 46 (simulation of the evaluation key; after Micciancio and Vaikuntanathan).** There is a probabilistic polynomial-time algorithm that maps the matrix $\boldsymbol{P}$ of Assumption 42 to a tuple $\mathsf{ek}'$, such that $(\mathsf{ek}',\boldsymbol{s})$ has the same distribution as $`(\mathsf{ek}_0,\boldsymbol{s}_0)`$ in Construction 44 for a single key.

*Proof.* Let $`k\le n_{\mathrm{s}}`$, so that $u_k=\mathsf{sk}[k]$. Write $(l,j')$ for the position of the bit of weight $2^{j'}$ of the $l$-th entry of $(\boldsymbol{s},1)$, and $`\boldsymbol{e}_l`$ for the $l$-th standard basis vector. For $l\le\lambda+1$ and $`0\le j<w`$, we simulate column $(l,j)$ of $`\boldsymbol{C}_{0,k}`$ by

```math
\boldsymbol{y}=\sum_{j'=0}^{w-1-j}\boldsymbol{p}_{k,(l,j'),\,j+j'}+(\mathbf{0},e'),
```

where $e'$ is the sum of $j$ fresh samples from $\chi$. Since $2^{j+j'}\equiv 0\pmod q$ for $j+j'\ge w$, we have $`\boldsymbol{y}=(\bar{\boldsymbol{a}},\;u_k2^j(\boldsymbol{s},1)_l+e-\langle\bar{\boldsymbol{a}},\boldsymbol{s}\rangle)`$, with a uniform $\bar{\boldsymbol{a}}$ and $`e\sim\chi^{*w}`$.

For $l=\lambda+1$ this is a column of an LWE matrix plus $`u_k2^j\boldsymbol{e}_{\lambda+1}`$. For $l\le\lambda$ put $`\bar{\boldsymbol{a}}'=\bar{\boldsymbol{a}}-u_k2^j\boldsymbol{e}_l`$, which is also uniform. Then $`\boldsymbol{y}=(\bar{\boldsymbol{a}}',e-\langle\bar{\boldsymbol{a}}',\boldsymbol{s}\rangle)+u_k2^j\boldsymbol{e}_l`$. In both cases $\boldsymbol{y}$ is distributed as column $(l,j)$ of $`\boldsymbol{A}'_{0,k}+u_k\boldsymbol{G}`$. Distinct triples $(k,l,j)$ use disjoint sets of columns of $\boldsymbol{P}$, so given $\boldsymbol{s}$ the vectors $\boldsymbol{y}$ are independent. ∎

We need two standard facts about uniform matrices. The first says that encryption under a uniform public key hides the bit, as in Regev's proof. The second says that a public key almost always has only one secret key.

**Lemma 47 (leftover hash lemma in a group).** Let $H$ be an abelian group of order $2^{\kappa_1}$, and let $J_1=3\kappa_1$. Let $\boldsymbol{M}\in H^{J_1}$, $`\xi\in\{0,1\}^{J_1}`$ and $v\in H$ be independent and uniform, and put $`\boldsymbol{M}\xi=\sum_j\xi_j\boldsymbol{M}_j`$. Then the pairs $(\boldsymbol{M},\boldsymbol{M}\xi)$ and $(\boldsymbol{M},v)$ have statistical distance at most $2^{-\kappa_1}$. Equivalently, the statistical distance of $\boldsymbol{M}\xi$ from uniform has mean at most $2^{-\kappa_1}$ over $\boldsymbol{M}$, and this distance does not change if a fixed element is added. In particular, $`v=\boldsymbol{M}\xi^{*}`$ for some $`\xi^{*}\in\{0,1\}^{J_1}`$, except with probability at most $2^{-\kappa_1}$.

*Proof.* Let $`P_{\boldsymbol{M}}`$ be the distribution of $\boldsymbol{M}\xi$ for fixed $\boldsymbol{M}$. For fixed $\xi\ne\xi'$ the element $\boldsymbol{M}\xi-\boldsymbol{M}\xi'$ is uniform, as some $`\boldsymbol{M}_j`$ occurs in it with coefficient $\pm 1$. So the collision probability $`\sum_hP_{\boldsymbol{M}}(h)^2`$ has mean at most $2^{-J_1}+1/|H|$ over $\boldsymbol{M}$. By the Cauchy–Schwarz inequality,

```math
\sum_h\Big|P_{\boldsymbol{M}}(h)-\frac{1}{|H|}\Big|\le\Big(|H|\sum_hP_{\boldsymbol{M}}(h)^2-1\Big)^{1/2}.
```

By Jensen's inequality, the right side has mean at most $(2^{\kappa_1-J_1})^{1/2}=2^{-\kappa_1}$, and the statistical distance of the pairs is half the mean of the left side. For the last assertion, observe that in the first pair the second component always has the form $`\boldsymbol{M}\xi^{*}`$. ∎

**Lemma 48 (uniqueness of secret keys).** Let $`\bar{\boldsymbol{A}}\in\mathbb{Z}_q^{\lambda\times J}`$ be uniform. The probability that there is a nonzero $`\boldsymbol{d}\in\mathbb{Z}_q^{\lambda}`$ for which all entries of $\boldsymbol{d}^{\mathsf{T}}\bar{\boldsymbol{A}}$ are bounded by $2B$ is at most $2^{-\lambda}$.

*Proof.* Fix $\boldsymbol{d}\ne\mathbf{0}$. The entries of $\boldsymbol{d}^{\mathsf{T}}\bar{\boldsymbol{A}}$ are independent and uniform in a subgroup of $`\mathbb{Z}_q`$ of order $2^m\ge 2$, of which at most $1+4B\cdot 2^m/q$ elements are bounded by $2B$. So each entry is bounded by $2B$ with probability at most $2^{-m}+4B/q\le\frac{3}{4}$. As $`(3/4)^3<2^{-6/5}`$, a union bound over $\boldsymbol{d}$ gives $`2^{w\lambda}(3/4)^{3\kappa}<2^{w\lambda-6\kappa/5}\le 2^{-w\lambda/5}\le 2^{-\lambda}`$. ∎

**Theorem 49 (correctness and security of $\mathsf{E}$).** Under $`\mathrm{circLWE}_{\lambda,\chi}`$, Construction 44 for a single key is a circular-secure fully composable homomorphic encryption scheme (Definition 9). Under $`\mathrm{LWE}_{\lambda,\chi}`$, Construction 44 is a leveled homomorphic encryption scheme with a chain of keys (Definition 27).

*Proof.* *Decryption correctness.* For every output of $\mathsf{KG}$, the errors $`\boldsymbol{n}_i^{\mathsf{T}}=\boldsymbol{t}_i^{\mathsf{T}}\boldsymbol{A}_i`$ lie in $[-B,B]$, and the errors $`\boldsymbol{t}_{i^{+}}^{\mathsf{T}}\boldsymbol{A}'_{i,k}`$ lie in $[-wB,wB]$. A trivial encryption of $b$ has phase $`b\,q/2`$. A fresh one has phase $`b\,q/2+\boldsymbol{n}_i^{\mathsf{T}}\boldsymbol{r}`$, with $`|\boldsymbol{n}_i^{\mathsf{T}}\boldsymbol{r}|\le JB<q/4`$. So both decrypt to $b$. The last column of $\boldsymbol{G}$ is $(\mathbf{0},q/2)$, so the last column of $`\boldsymbol{C}_{i,k}`$ has phase $`\mathsf{sk}_i[k]\,q/2+e`$ at level $i^{+}$, with $`|e|\le wB<q/4`$. Hence $`\mathsf{Dec}(\mathsf{sk}_{i^{+}},\widehat{\mathsf{sk}}_i)=\mathsf{sk}_i`$.

*Uniqueness of secret keys.* The same bound on $`\boldsymbol{n}_i`$ gives $`\mathsf{Key}(\mathsf{pk}_i,\mathsf{sk}_i)=1`$. Suppose that $`\mathsf{Key}(\mathsf{pk}_i,\xi)=1`$ also for the bits $\xi$ of some $`\boldsymbol{s}\ne\boldsymbol{s}_i`$. Then every entry of $`(\boldsymbol{s}-\boldsymbol{s}_i)^{\mathsf{T}}\bar{\boldsymbol{A}}_i`$ is a difference of two elements bounded by $B$. By Lemma 48, this happens for some $`i\le i_{\mathrm{max}}`$ with probability at most $`(i_{\mathrm{max}}+1)2^{-\lambda}`$.

*Full composability.* If $c$ and $c'$ are trivial encryptions, both equalities follow from the definition of $`\mathsf{Eval}_g`$ and decryption correctness. Otherwise let $`b=\mathsf{Dec}(\mathsf{sk}_i,c)`$ and $`b'=\mathsf{Dec}(\mathsf{sk}_i,c')`$. By the last assertion of Lemma 45, bootstrapping $c'$ gives $`\boldsymbol{p}_0=[\![g(0,b')]\!]+\boldsymbol{v}_0`$ and $`\boldsymbol{p}_1=[\![g(1,b')]\!]+\boldsymbol{v}_1`$, and bootstrapping $c$ then gives $`[\![g(b,b')]\!]+\boldsymbol{v}_b+\boldsymbol{v}'`$. Each of $`\boldsymbol{v}_0`$, $`\boldsymbol{v}_1`$ and $\boldsymbol{v}'$ satisfies the bound of the lemma. So at level $i^{+}$ the result has phase $`g(b,b')\,q/2`$ plus noise bounded by $`2n_{\mathrm{s}}\kappa wB=B_{\mathrm{out}}<q/4`$, and it decrypts to $g(b,b')$.

*Security with a single key.* Replace $\mathsf{pk}=\boldsymbol{A}$ by a uniform $\boldsymbol{U}$, also in the challenge ciphertext. Under $`\mathrm{circLWE}_{\lambda,\chi}`$ this changes the advantage by a negligible amount: the reduction receives $(\boldsymbol{P},\boldsymbol{X})$, computes $\mathsf{ek}$ from $\boldsymbol{P}$ by Lemma 46, and uses $\boldsymbol{X}$ as the public key. The randomness $\boldsymbol{r}$ of the challenge is independent of $\mathsf{ek}$. So by Lemma 47 for the group $`\mathbb{Z}_q^{\lambda+1}`$, of order $2^{\kappa}$, we can replace $\boldsymbol{Ur}$ by a uniform vector $\boldsymbol{v}$ at statistical distance at most $2^{-\kappa}$. And $`\boldsymbol{v}+[\![b]\!]`$ is uniform for both values of $b$.

*Security with a chain of keys.* The top secret of the chain is encrypted nowhere, so LWE applies to it, and we work down from there. For $`j=i_{\mathrm{max}}+1,i_{\mathrm{max}},\ldots,0`$, let $`\mathsf{Hyb}_j`$ be the experiment in which all LWE matrices with a secret $`\boldsymbol{s}_i`$, $i\ge j$, are replaced by uniform matrices. These are $`\boldsymbol{A}_i`$, also where the challenge ciphertext uses it, and the $`\boldsymbol{A}'_{i-1,k}`$ if $i\ge 1$.

In $`\mathsf{Hyb}_{j+1}`$ the matrices $`\boldsymbol{C}_{j,k}=\boldsymbol{A}'_{j,k}+\mathsf{sk}_j[k]\,\boldsymbol{G}`$, if they exist, are uniform and independent of $`\mathsf{sk}_j`$. So $`\boldsymbol{s}_j`$ occurs only as the secret of $`\boldsymbol{A}_j`$ and the $`\boldsymbol{A}'_{j-1,k}`$, and $`\mathsf{Hyb}_{j+1}`$ is indistinguishable from $`\mathsf{Hyb}_j`$ under $`\mathrm{LWE}_{\lambda,\chi}`$. The reduction receives a matrix with $`J+n_{\mathrm{s}}\kappa w`$ columns, and uses the first $J$ as $`\boldsymbol{A}_j`$. It makes each column of the $`\boldsymbol{A}'_{j-1,k}`$ as a sum of $w$ further columns, which has error distribution $`\chi^{*w}`$ in one case and is uniform in the other. In $`\mathsf{Hyb}_0`$ we replace the challenge ciphertext, whose level is fixed in advance, as for a single key. ∎

Other pages use these facts with explicit bounds, so we collect them.

**Lemma 50 (keys, explicit form).** Consider Construction 44, in (a) to (c) for a chain with $`i_{\mathrm{max}}=d`$.

- (a) Homomorphic evaluation with levels (Section 6) is deterministic. It is defined for arbitrary tuples of matrices of the right dimensions in place of the keys $`\mathsf{ek}_i`$, whenever all levels that occur are at most $d$.
- (b) For every output of $\mathsf{KG}$, every circuit $F$ and every tuple $Y$ of strings with levels for which $\hat{F}(Y)$ is defined, $\operatorname{pt}(\hat{F}(Y))=F(\operatorname{pt}(Y))$. Refreshing a string to a higher level keeps its plaintext.
- (c) Let $\varepsilon_A$ bound the advantage in Assumption 41, for the distribution that $\mathsf{KG}$ samples, of all circuits of size at most $`S+d\,p(\lambda)+p(\lambda)`$, for a suitable fixed polynomial $p$. Then circuits of size at most $S$ distinguish $`\big((\mathsf{pk}_i)_{i\le d},(\mathsf{ek}_i)_{i<d}\big)`$ from uniform matrices of the same dimensions with advantage at most $`(d+1)\,\varepsilon_A`$.
- (d) For a single key, (a) and (b) hold without levels. Let $\varepsilon_C$ bound the advantage in Assumption 42, for the distribution that $\mathsf{KG}$ samples, of all circuits of size at most $S+p(\lambda)$. Then circuits of size at most $S$ distinguish $(\mathsf{pk},\mathsf{ek})$ from $(\boldsymbol{U},\mathsf{ek})$, with $\boldsymbol{U}$ uniform and independent of $\mathsf{ek}$, with advantage at most $\varepsilon_C$.

*Proof.* (a) Definition 43 uses no randomness, and applies to every tuple of matrices.

(b) The proof of full composability used no assumption, and covers all strings. Refreshing is the case $`g=\mathrm{pr}_1`$. Now use induction along the circuit, as in Lemma 10(a).

(c) Take the experiments $`\mathsf{Hyb}_{d+1},\ldots,\mathsf{Hyb}_0`$ of the last proof, without a challenge ciphertext. Each of the $d+1$ replacements changes the probability of acceptance by at most $\varepsilon_A$, where the reduction for level $j$ draws the secrets $`\boldsymbol{s}_i`$, $`i<j`$, and all other matrices itself. In $`\mathsf{Hyb}_0`$ all $`\boldsymbol{A}_i`$ and $`\boldsymbol{A}'_{i,k}`$ are uniform, and independent of each other and of the secrets. So all $`\mathsf{pk}_i`$ and $`\boldsymbol{C}_{i,k}`$ are uniform and independent.

(d) The first assertion is proved as above, and the second by the reduction for a single key in Theorem 49. ∎

## 9. Quantum adversaries, limits and related work

### Quantum adversaries

A classical security proof can fail against a quantum adversary if it rewinds the adversary, fixes its randomness or watches its oracle queries. Our proofs do none of these things. Each reduction prepares some strings, runs the adversary once and computes on its output, and it does not matter how that output was found. This is the idea of the one-run lift in [the chapter on quantum proofs](../../12-quantum-proofs.md), and here we check it for each reduction.

A *quantum adversary* is a non-uniform family of quantum circuits of polynomial size, with measurements, each with an advice state that depends only on $\lambda$. The gate set is fixed and contains the NOT, Toffoli and Hadamard gates, and size counts both gates and qubits. The adversary receives classical strings, its messages are measured, and it keeps its state between two messages of one game. A definition, assumption or statement holds *against quantum adversaries* if it holds with these in place of adversaries, also in the meaning of *indistinguishable*. The algorithms of the schemes, the deciders and the extractors stay classical, as do messages and proofs.

**Proposition 51 (quantum adversaries).** Read every hypothesis and every conclusion against quantum adversaries. Then the following hold, with the same constructions, lengths and losses.

- (a) Lemma 6, also in the form with a loss that follows Definition 7.
- (b) Theorem 49, and Lemma 50(c) and (d) for quantum circuits of the stated sizes with advice states.
- (c) Proposition 13, Theorem 18, Proposition 28 and Theorem 34.
- (d) Corollary 20 under Assumption 42 and Corollary 35 under Assumption 41, each given an index batch argument (Definition 11).
- (e) Theorem 38 and Corollary 39, given a batch argument as in Definition 36.

The same holds if advice states are excluded from hypotheses and conclusions alike.

*Proof.* Completeness, correctness, the lengths, and Lemmas 10, 16, 22, 24, 26, 32 and 45 to 48 involve no adversary. For the rest we use two facts about a quantum adversary $\mathcal{A}$.

- (i) Let a family of probabilistic circuits of polynomial size run $\mathcal{A}$ once, from start to end, handing it strings and reading its messages. The composition is a quantum adversary with one copy of the same advice state. Its size exceeds that of $\mathcal{A}$ by a constant multiple of the size of the circuits.
- (ii) Such a composition assigns to each input string a distribution of output strings. So events on inputs and outputs have probabilities, to which sums, averages and union bounds apply. And inputs at statistical distance $\varepsilon$ give outputs at statistical distance at most $\varepsilon$.

Whatever a proof fixes for each $\lambda$ is a classical string, either given by the statement or chosen to maximize a probability or an advantage, and we wire it into the circuits of (i). It remains to see that every reduction has the form (i).

(a) There are three reductions. The distinguisher for trapdoor hiding runs $\mathcal{A}$ and tests its output with $G$ and $\mathbb{V}$. The adversary against extraction runs $\mathcal{A}$ and ignores the trapdoor. Both have $(\beta,G)$ wired in. The finder of faults runs $`\mathbb{G}_{\mathrm{td}}`$, $\mathcal{A}$ and $\mathbb{E}$. With a loss, the first two are replaced by the inequality of Definition 7, for $\mathcal{A}$ with the maximizing $(\beta,G)$ wired in.

(b) Each reduction has the hybrid $j$ and the level wired in. It computes the keys from its challenge matrix and its own randomness, by Lemma 46 or by sums of columns, and runs $\mathcal{A}$ once in its game. Where Lemma 47 is used, the whole game is a composition as in (i) on the input $(\boldsymbol{U},\boldsymbol{Ur})$ or $(\boldsymbol{U},\boldsymbol{v})$, so (ii) applies. It also covers the change from $\chi$ to $\chi'$. The constant in (i) enters the polynomial $p$ of Lemma 50.

(c) For selection soundness, the two reductions have the position $t$ wired in, and run $\mathsf{KG}$ and then $\mathcal{A}$. One decides the event $`\mathsf{Ev}_t`$ of Section 5 with the secret keys, and the other outputs the index circuit and $`\pi_{\mathrm{B}}`$. For trapdoor hiding, the reduction has $G$ and the position of the challenge wired in, encrypts the other bits, and runs $\mathsf{SGen}$ and then $\mathcal{A}$. For extraction, it has $\beta$ and $G$ wired in, encrypts $\langle G\rangle$ and runs $\mathcal{A}$. It then computes the violation with the secret keys that it receives, and outputs $(\sigma,f',\pi)$, in Theorem 34 together with the lowest level. Uniqueness of secret keys is an event on the keys alone.

(d) The proofs apply (b) and (c), and use Theorem 12 only to obtain the batch argument. In Corollary 35, as in Corollary 39, an adversary against the system is one against the system of the theorem, up to a renaming of messages.

(e) The two reductions for (4) have $\beta$, $G$, $h$ and $b$ wired in. They take $`\mathsf{key}_h`$ from the challenge, generate the other keys, run $\mathcal{A}$, and iterate on its output with the trapdoors of heights above $h$. Then one decides $W_b$, and the other outputs $(\mathcal{M},1^t,\pi)$. For each $\lambda'$ they use the circuit and the advice state of the $\lambda$ with $c(\lambda+D)=\lambda'$ that maximizes their success, where $\lambda\le\lambda'\le\operatorname{poly}(\lambda)$. ∎

Part (d) takes the batch argument as a hypothesis because Theorem 12 is stated for classical adversaries. Constructions 17 and 33 use it only for powers of two $M\ge 2$, so [our own batch argument](../short-proofs/coinless-lwe-batching.md), the second instance of Section 3, can serve. It meets the hypothesis if LWE, in the form of Section A there and at its own parameters, is hard for quantum adversaries. Its reductions have the form (i), and its other error terms are statistical distances, or probabilities of events on the randomness of its generators alone.

### What a single fault gives, and what it costs

**Existence of a history, without knowledge of it.** We extract one fault, and do not show that a prover knows a transcript. We can sometimes conclude that a transcript exists. Suppose that the messages that have a transcript of $`\mathbb{C}_{\beta}`$ can be recognized by circuits of size at most $\bar{s}$, and call them good. Then there are no faults. So by Lemma 6, in Theorem 18 and Corollary 35 (where heights are ignored), it is hard to find an accepting proof for a message that has no transcript.

**Running time.** In Theorem 18 the prover and the verifier evaluate the predicate, and a circuit at least as large as the decider, under encryption. So their times grow with $|\mathbb{C}|$ and $\bar{s}$, and in Theorem 34 also with $D$. If a language can be decided without a trapdoor, verifying a proof of Theorem 18 is no faster than running the decider. The prover of [Brakerski, Farber Brodsky, Paneth and Solomon](https://eprint.iacr.org/2026/678) likewise grows with the decider (their Section 1.1).

The polynomials are large. As Definition 43 and Construction 44 are written, one gate under encryption takes $`N_{\mathrm{g}}=3n_{\mathrm{s}}q(\lambda+1)\kappa=\tilde{O}(\lambda^6)`$ additions modulo $q$. In Theorem 18 at least $`n_{\mathrm{s}}`$ gates of $\Phi$ depend on both the secret key and the flag, and $\mathsf{Acc}$ evaluates them under encryption. So the factor lost to the batch argument is $`M\ge n_{\mathrm{s}}N_{\mathrm{g}}`$. The verifier evaluates $\Psi$ under encryption in turn, at a cost of at least $`n_{\mathrm{s}}N_{\mathrm{g}}^2`$. [A script](../../code/recursion/fault-extracting-pcd/) computes these bounds, which leave out the predicate, the decider and the batch argument. At $\lambda=128$ the evaluation key has 20 GB, $M>2^{87}$, and one verification takes more than $2^{163}$ additions. At $\lambda=2{,}760$, where [our instance of LWE reaches the block size 624 of ML-DSA-65](lwe-proof-carrying-data.md#8-part-a-trapdoor-languages-the-limits-and-the-price), we have $M>2^{120}$ and more than $2^{224}$ additions.

The proof of Lemma 6 runs the verifier, and so takes circular LWE against circuits of at least that size. Even at $\lambda=2{,}760$ this exceeds the classical [core-SVP cost](../../conventions.md#lattices) $2^{182}$, so the bound of Section 4 says nothing at either dimension. If circular LWE is priced as plain LWE, the classical cost overtakes our lower bound for one verification only above $\lambda=3{,}300$, and the quantum cost near $3{,}600$.

**Proof length.** Our proofs grow with the messages and local data of one step. In Theorem 18 they also grow with $\log(\bar{s}+|\mathbb{C}|)$, in Theorem 34 with $|\mathbb{C}|$, $\bar{s}$ and $\log D$, and in Theorem 38 with $D$. So they are not *fully succinct* in the sense of [Datta et al.](https://eprint.iacr.org/2025/1546) (Section 1.1.2), whose proofs for trapdoor languages do not grow with the state of the computation.

**No hiding, and a trusted setup.** None of the three systems is zero knowledge. A proof shows its last step in the clear, with the inputs and the local data, so in the toy example the proof of a source shows its square root. Theorem A2 of [the companion page](lwe-proof-carrying-data.md) hides the history, with a randomized prover and LWE at two further choices of parameters. As Section 2 says, Lemma 6 does not cover a party that kept the secret keys from the setup. In Theorems 18 and 34 that party can also decrypt the record in $e$.

**Circular security or a fixed depth.** Theorem 18 needs the first, and Theorem 34 the second. Theorem A1 of [the companion page](lwe-proof-carrying-data.md) needs neither, at the price of larger polynomials. It counts heights up to $2^{\lambda}-1$. A prover who exhausts the counter, or finds a preimage of a random string in the parameters, obtains a *pass*, with which merging goes on without a height. For proofs that hold a pass only completeness is proved, and an adversary of polynomial size obtains one with only negligible probability. Theorem 18 has no such cap, and extracts from honest proofs at every depth.

### Related work

**Merging from standard assumptions.** PCD generalizes [Valiant](https://doi.org/10.1007/978-3-540-78524-8_1)'s incrementally verifiable computation (2008), in which the history is a path. Under LWE, [Paneth and Pass](https://eprint.iacr.org/2026/662) (Theorem 1.1) merge proofs beyond logarithmic depth, on trees of polynomial size, for languages that are decided without witnesses. Their proofs grow linearly with the depth. [Campanelli, Ganesh, Khoshakhlagh and Siim](https://eprint.iacr.org/2022/638) define trapdoor languages, and [Datta et al.](https://eprint.iacr.org/2025/1546) extend them to incremental computation. From subexponentially secure indistinguishability obfuscation and injective pseudorandom generators, Datta et al. obtain proofs for these languages whose length is polylogarithmic in the number of steps. With LWE or bilinear maps in place of the generators, they cover all of NP on paths, with proofs that also grow with the state.

The work closest to ours is that of [Brakerski, Farber Brodsky, Paneth and Solomon](https://eprint.iacr.org/2026/678), who merge proofs for trapdoor languages on all graphs. Under LWE their proofs grow with the depth (their Theorem 1.1). From subexponentially secure indistinguishability obfuscation and one-way functions, they obtain a fixed length (their Theorem 1.3).

**One bad step, in oracle models.** Suppose that an argument can prove computations that call its own oracle, and that its extractor reads the witness from the prover's queries. [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) (Theorem 1) show that recursion then adds nothing to the knowledge error, at any depth. Their reduction also points at a single bad vertex, which it finds by extracting the transcript one vertex at a time.

**Records.** In the construction of Brakerski, Farber Brodsky, Paneth and Solomon from batch arguments (their Section 4), a proof asserts that the inputs of a step have accepting proofs. In their construction from obfuscation (their Section 5.2), it asserts no such thing, and is a value of a puncturable pseudorandom function, as in the work of Datta et al.

Our Construction 37 is of the first kind. Our records, in Sections 4 and 6 above, resemble the second in that they neither contain proofs of their inputs nor assert that such proofs exist. Each of our provers instead evaluates a local predicate homomorphically on an encrypted record.

**Flags and the encrypted decider.** Both have a counterpart in the *predicate-extractable hash* of [Brakerski et al.](https://eprint.iacr.org/2023/1050), which builds on the somewhere statistically binding hash of [Hubáček and Wichs](https://eprint.iacr.org/2014/669). That hash carries a bit, an index and a tag up to the root of one tree of homomorphic evaluations. Our flag corresponds to the negation of the bit, and our encrypted record to the index with its tag. The hash key holds an encrypted predicate that the security proof replaces, just as we replace the encrypted zeros by the decider. [Yang, Yu and Susilo](https://eprint.iacr.org/2026/1756) extend this to general predicates, and their security proof replaces the constant predicate $0$ by one that contains two secret keys.

Encrypted bits that travel with proofs already appear in the work of [Bitansky, Canetti, Chiesa and Tromer](https://eprint.iacr.org/2012/095). In the aggregate signatures of Brakerski, Farber Brodsky, Paneth and Solomon (their Sections 1.2.4 and 7), such bits are combined by a homomorphic disjunction, much as our flags are.
