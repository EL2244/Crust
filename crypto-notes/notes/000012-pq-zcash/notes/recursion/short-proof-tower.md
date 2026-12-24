# A short tower of hash-based proofs, one ideal hash at a time

A wallet proves its payment, an aggregator proves that it has checked many wallet proofs, and a block carries one proof that the aggregators' proofs were checked. We know how to analyze each of these hash-based proofs in the random-oracle model. The stack is harder. A circuit that verifies a proof contains that proof's hash as gates, and a random oracle has no gates.

If the stack is short and fixed, a *tower*, we can take one hash at a time. We idealize only the top hash, which no circuit computes, and leave every other hash as ordinary code. Theorem 1 then removes the top level. An attack on the ledger becomes an attack on a ledger that accepts a top proof only together with the lower proofs that it vouches for. The theorem covers quantum attackers, and takes as hypotheses round-by-round knowledge soundness of the underlying interactive proof, a correct circuit, and hash inputs tagged with their position in the proof. With an error of $2^{-132}$ per round, 256-bit digests and up to $2^{40}$ accepted statements, its loss reaches 1 at $2^{128.4}$ classical calls, or at $2^{64.9}$ quantum queries beside $2^{80}$ classical calls. These counts leave time free. Against quantum attackers, once our reduction's time is charged, a level that stands above one with this error bears only about $2^{65}$ calls (Section 6).

What remains is a ledger one level shorter, and we repeat the step with the next hash. Each removal is a theorem about an ideal hash, and each passage from a real hash to an ideal one is a heuristic. At the top, the theorem says something without it: an attack that treats the top hash as a random function is an attack one level down. Below the top, the heuristic assumes about as much as it delivers. Section 5 sketches this for classical attacks on supply integrity, counted in hash calls with time free, that succeed with probability near $1/2$, where the two differ by under 2 bits.

## 1. The tower and the idea

### The tower

A wallet proves each fact that the ledger needs from it, called an *item*, and the levels above gather these proofs. Each level has its own hash *mode*, a fixed way of calling one primitive.

| Proof | What its circuit checks | Mode |
| --- | --- | --- |
| wallet proof | a witness for one item, in a relation that hashes with BLAKE3 | $K$: SHAKE128 on one block |
| *batch* | many wallet proofs | $H_2$: tagged BLAKE3 calls |
| *top* | several batches | $G$: one BLAKE2b call |
| *seal* | many wallet proofs | $G$ |

At depth 1 a block posts the wallet proofs themselves. At depth 2 its block proof is a seal, and at depth 3 it is a top over batches. [The tower design](../systems/tower-specification.md) stacks four fixed levels of proof. It takes depth 3, with two *shapes* of wallet proof for its two kinds of item, and adds a *history proof* that a note has stayed unspent, which is verified inside a wallet proof. Below the top, the primitives are not kept wholly apart. The history proof's circuit computes its own hash, BLAKE3, and some circuits compute a higher level's (Section 5).

Every level is an interactive oracle proof, compiled by the BCS transform of [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116) (see [Chapter 6](../../06-short-proofs.md)). The prover commits to columns of data in Merkle trees, derives each challenge by hashing the transcript so far, and opens the few columns that the challenges select. *Round-by-round knowledge soundness* with error $\varepsilon$ says that in each round at most a fraction $\varepsilon$ of the challenges are bad, and that an accepted transcript with no bad challenge yields a witness. For an upper level, that witness consists of lower proofs.

### The idea

Start with a classical attacker, whose hash calls we can watch. Suppose that it commits to two columns $u_0,u_1$ by the root $h(h(u_0),h(u_1))$. We find the call that output the root and read two digests from its input. Then we find the calls that output those, and read off the columns. We call this a *walk*. Walking down from all the roots of a proof recovers the prover's messages, and the witness is extracted from them.

Three things can go wrong. A challenge may be bad, which has probability at most $c\varepsilon$ over $c$ calls. Two calls may output the same digest, so that a walk forks. Or a call may output a digest that an earlier input already mentioned, so that a walk changes after the fact. To keep the last two cheap, every hash input carries a *tag* that gives its position, such as "tree 0, level 3, node 5". An earlier call then rules out at most one digest for a new call: its own digest if it has the same position, or the digest that it mentions if it is in the parent's position. The two failures together cost $c^2/2^{257}$, which is just the birthday bound.

A quantum attacker's queries cannot be watched. The compressed oracle of [Zhandry](https://eprint.iacr.org/2018/276) keeps a database of them in superposition, but measuring a walk in that database could disturb the attacker. We want to do so each time the ledger accepts a proof, and then let the attacker go on.

Once a root is fixed, though, only a tiny share of hash outputs matter to its walk, namely those that the walk is looking for. So we delete from each oracle step the terms that move amplitude into or out of those outputs. This is called *pinching*. The pinched run is close to the true one, and in it no later step changes the walk. Measuring the walk now is then the same as measuring it at the end, when the attacker can no longer notice. [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166) use this step to extract from BCS proofs against quantum queries.

We also count the two kinds of access apart, since a ledger's honest parties alone make a great many classical ones. From here on a *query* is quantum and a *call* is classical. In the search for a bad challenge, $q$ queries contribute about $2q\sqrt{\varepsilon}$ to the amplitude, while $c$ calls contribute only about $\sqrt{c\varepsilon}$.

### What a whole tower costs

On this page, *bits* means $\log_2$ of the attacker's budget at which a bound in the ideal model reaches 1, rounded down. Our test case is supply integrity, that no value is created. We take it in the form that the unspent notes which anyone opens are worth no more than the shielded pool holds.

Counted in classical calls, a further level costs a fraction of a bit. Adding the losses of the levels to a generic bound on collisions leaves 127.9, 127.6 and 127.4 bits at depths 1, 2 and 3, or 127.4, 127.2 and 127.1 with a history proof (Section 5). These sums charge nothing for the reductions' time. A sketch that does, at guessed prices and with $2^{159}$ bits of memory, leaves 119.9 to 126.9 bits at depth 3 under a cap on honest work, and 113.3 to 114.8 without it.

Against a quantum attacker we also charge for the reduction's running time, and depth costs much more, because each level faces an attacker enlarged by the reductions above it. The budget is now all of the attacker's gates, classical ones included, counted in units of one Keccak call. The bits depend on a guess at the price of a hash in gates, and on whether the attacker calls the hash or the cipher inside it. With a history proof, Section 6 estimates 63.4 to 64.8 bits at depth 1, 60.9 to 64.3 at depth 2 and 55.9 to 62.3 at depth 3. The reductions also carry fifty years of honest work, so these bounds start from $2^{-10}$ to $2^{-3}$ for an idle attacker. Among the assumptions are quantum RAM and caps on the ledger's load.

The round error $2^{-132}$ is an input to all of these figures. It counts the proof of work that a round can ask of the prover (Section 3). It comes from our analysis of [the tower's inner protocols](../short-proofs/tower-inner-protocols.md), and Section 8 says which results on Reed–Solomon codes it needs.

## 2. Slices and compression

Put $p=2^{-256}$. The letters $b,d,e,h,j,u,x,y$, and those introduced in a proof, are reused freely.

### One ideal hash beside real code

Our hashes are built on ciphers and permutations, which an attacker can run backward. The same primitives also serve the ledger's other hashes, which have to remain real code. So we idealize a primitive only on the inputs that one mode uses, which are a tiny share of the whole.

A *primitive* is a family of permutations $E_k$ of a set of $N$ states. A *point* is either forward, $(k,x)$, or backward, $(k,y)$. A *slice* $\mathcal{X}$ of density $\nu$ is an ordered set of forward points whose part $`\mathcal{X}_k`$ under each key has at most $\nu N$ members. Fix any family $E^{\circ}$, the *background*, and let $f$ be a uniformly random function from $\mathcal{X}$ to states. The *world* $\mathsf{W}$ answers as follows.

- A forward point is answered by $f$ on $\mathcal{X}$, and by $E^{\circ}$ elsewhere.
- A backward point $(k,y)$ is answered by the least $`x\in\mathcal{X}_k`$ with $f(k,x)=y$, or by $(E_k^{\circ})^{-1}(y)$ if there is none.

In the mode $G$ the message block is the cipher's key and the state is fixed, so its slice has one point per key. The mode $K$ fixes 264 of the 1,600 input bits of Keccak-f, so we take $\nu=2^{-264}$. For $H_2$ we take $\nu\le 2^{-248}$. That figure includes a factor 4, which we assume is enough to allow for [BLAKE's column symmetry](../systems/one-proof-design.md) (Appendix A there): under a block of equal words, the four rotations of a state count together. The mode $H_2$ calls keyed BLAKE3 under public keys, and that a random slice models such calls is also [an assumption](../systems/hash-modes.md).

### Runs

Following [Hamoudi, Liu and Sinha](https://eprint.iacr.org/2024/360), we keep everything classical in a *history*. All parties together hold quantum registers and this history, which only grows, so that its branches never interfere. The history fixes the next step, which is one of three kinds.

- An operation on the registers, which may measure into the history.
- A *query*. A register holds a point in superposition, and a unitary $O$ acts, controlled by the point and its answer.
- A *call*. The history holds the point and receives the answer.

A *$`(q,c)`$-run* has at most $q$ queries and $c$ calls on each branch, whatever the answers, so a prover that searches for a nonce must cap its search. We write $Q=q+c$. Time is unbounded, and in $\mathsf{W}$ forward steps off $\mathcal{X}$ are free. An *event* is a set of histories.

The histories form a tree, and a *frontier* is a set of its nodes of which none extends another. A run that halts early, by a rule on the history, is again a run. So every distance bound below holds at every frontier, as well as at the end.

We compare two runs by a hybrid argument. Let $i$ range over the nodes, let $\psi_i$ be the unnormalized state of the first run before its step $V_i$, and let the steps of the second run be contractions $`V'_i`$. The final states differ by

```math
\sum_iV'_{>i}(V_i-V'_i)\psi_i.
```

We say that the errors are *taken* on the first run and *carried* by the second. Now $c$ errors of norm $e$ can add up to $ce$, but only to $e\sqrt{c}$ if they are orthogonal, and this is how calls come out cheaper than queries. We split the terms into *groups* of mutually orthogonal vectors. The norm of the sum is at most the sum of the groups' norms, so its square is at most the number of groups times the sum of all squared norms. The $j$-th queries of all branches always form a group, with $\sum\Vert\psi_i\Vert^2\le 1$, and so do the $j$-th calls. The work lies in finding fewer groups for the calls.

Some losses add to an amplitude and others to a probability. To keep them apart, write

```math
P\preceq_{d,h}P'\quad\text{for}\quad\sqrt{P}\le d+\sqrt{P'+h}.
```

The triangle inequality in the plane gives $\sqrt{(d+x)^2+h}\le d+\sqrt{x^2+h}$, so both indices add along a chain, in any order.

With a random background, the world $\mathsf{W}$ is hard to tell from an ideal cipher.

**Lemma 1 (slices and ideal ciphers).** Let $E$ and $E^{\circ}$ be uniform, and count all steps, on or off the slice. Let an event have probability $P$ in a $(q,c)$-run on $(E,E^{-1})$, and $P'$ in the same run in $\mathsf{W}$. Then $`P\preceq_{d,h}P'`$ and $`P'\preceq_{d,h}P`$, with $d=2q\sqrt{\nu}$ and $h=c\nu$.

*Proof.* We draw $E$, $f$ and $E^{\circ}$ together, so that the two worlds rarely differ. Work key by key, and drop $k$.

Draw $E^{\circ}$ and a uniform injection $\pi$ on $\mathcal{X}$, and *mark* the $j$-th point of $\mathcal{X}$ with probability $(j-1)/N$. Let $f=\pi$ at unmarked points, and let $f$ take a uniformly chosen earlier value of $\pi$ at marked ones. Given the past, each value has probability $1/N$, so $f$ is uniform and independent of $E^{\circ}$.

Let $E=\pi$ on $\mathcal{X}$. Off $\mathcal{X}$, start at $y=E^{\circ}(x)$ and, while $y\in\pi(\mathcal{X})$, step to $E^{\circ}(\pi^{-1}y)$. Let $E(x)$ be the last value. The step is injective, and its image $E^{\circ}(\mathcal{X})$ contains no starting value. So the paths end and are disjoint, and $E$ is a permutation.

Fix $\pi$, and take a permutation $\pi_1$ that fixes $\mathcal{X}$ pointwise and a permutation $\pi_2$ that fixes $\pi(\mathcal{X})$ pointwise. The map $E^{\circ}\mapsto\pi_2E^{\circ}\pi_1$ keeps the distribution of $E^{\circ}$ and sends $E$ to $\pi_2E\pi_1$. These maps act transitively on the pairs $(E,x)$ with $x\notin\mathcal{X}$, and on the pairs $(E,y)$ with $y\notin\pi(\mathcal{X})$. So $E$ is uniform, and even given $E$, the events $E^{\circ}(x)\in\pi(\mathcal{X})$ and $(E^{\circ})^{-1}(y)\in\mathcal{X}$ have their average probability, which is at most $\nu$.

The two worlds differ only at such $x$ and $y$, at marked $x$, and backward at $\pi(x)$ for marked $x$, since an unmarked $x$ is the least preimage of $\pi(x)$ under $f$. So, given $E$, each point lies in the set $\Delta$ of differences with probability at most $\nu$.

Put the draws in the history, unread, and halt both runs at the first call in $\Delta$. Without the halt, the run on $E$ depends only on $E$. So it halts with probability at most $c\nu$, and its $j$-th queries have weight at most $\nu$ on $\Delta$. Errors taken on it give a distance of $2q\sqrt{\nu}$. Compare "event and no halt" in the two runs for the first bound, and "event or halt" for the second. ∎

A theorem that holds for every background therefore has two readings. If $E^{\circ}$ is the real cipher, it describes an oracle beside real code, and all other hashing is free. If $E^{\circ}$ is uniform, it describes the ideal cipher, provided that no circuit at or below the level in question contains that cipher, and that honest parties meet $\mathcal{X}$ only through the interfaces of Section 4.

### The compressed oracle

Zhandry's technique holds the random function in a uniform superposition, and changes basis so that an untouched point looks empty. We give $f$ one register for each *cell*, which is a point of $\mathcal{X}$ or a fixed bundle of points that are read together. A register has a basis consisting of the values $y$ and an empty symbol $\bot$. Let $\varphi$ be the uniform superposition of the values, and put

```math
a=\varphi-\bot,\qquad S=1-aa^{*},
```

so that $S$ is the reflection that swaps $\varphi$ and $\bot$. Let $H$ be the set of entries $(x,y)$ of the cells that have been called, and let $\mathbf{S}$ be the product of $S$ over all other cells.

The *exact* run starts with $\varphi$ in every cell, and its steps are diagonal in the registers of $f$. To compress it, apply $\mathbf{S}$ to its states. Cells in $H$ are then read from $H$. At any other cell a query becomes $U=SOS$, where $O=1$ on $\bot$. A call becomes $`\mathrm{Rec}\,S`$, where $\mathrm{Rec}$ moves the value to $H$, and halts the run if it finds $\bot$.

Let $D$ be the set of entries of the cells outside $H$ that are not $\bot$. This is the quantum database, and $Z=H\cup D$ is the *record*. When a step addresses a cell $x$, we write $Z'$ for the rest of the record.

Exact states contain no $\bot$, so their compressed images are *valid*, meaning orthogonal to $\varphi$ in each cell. The runs that we modify are only nearly so. A run is *$`\delta`$-valid* if the state before each group of $j$-th queries or $j$-th calls is within $\delta$ of a vector of norm at most 1 that is valid in the cell addressed.

One step moves little amplitude into or out of a sparse set of values. Fix a cell $x\notin H$ and $Z'$, and let $L$ project on a set of values of density $d=\Vert L\varphi\Vert^2$. Then $L$ commutes with $O$, $La=L\varphi$ and $\Vert a\Vert=\sqrt{2}$. Since $`U-O=-aa^{*}OS-Oaa^{*}`$, we have three bounds.

- **(N1)** $`L(U-O)=-L\varphi a^{*}OS-OL\varphi a^{*}`$ has norm at most $\sqrt{8d}$. By taking adjoints, so has $(1-L)UL=(1-L)(U-O)L$.
- **(N2)** $`L(S-1)=-L\varphi a^{*}`$ and $`(1-L)SL=-(1-L)a\varphi^{*}L`$ have norm at most $\sqrt{2d}$.
- **(N3)** A valid $\chi$ has $`a^{*}\chi=-\bot^{*}\chi`$ and $`a^{*}OS\chi=\varphi^{*}OS\chi`$. So on valid vectors, the bounds on $L(U-O)$ and $L(S-1)$ improve to $2\sqrt{d}$ and $\sqrt{d}$. Within $\delta$ of a valid vector, multiply these by $1+2\delta$.

### Inverting by look-up

An exact backward step depends on every cell under its key. We would rather just look for the answer in the record. In a *look-up run*, a backward step at $(k,y)$ reads the least $`x\in\mathcal{X}_k`$ with $(x,y)\in Z$, and turns to the background if there is none. A backward call then calls the $x$ that it found, as part of the same call. A *plain run* is a look-up run with further steps that are diagonal in $Z$, such as halting, or measuring a function of $Z$ into the history.

Each step of a plain run is diagonal in $Z$ off one cell, and only queries enlarge $D$. So $|D|\le q$ and $|Z|\le Q$. Moreover, calls cannot take more out of $D$ than queries put in. If $b_i$ is the weight of "the called cell is in $D$" at call $i$, then

```math
\sum_ib_i\le q,\qquad(\ast)
```

because $\langle\psi,|D|\psi\rangle$ rises by at most $\Vert\psi_i\Vert^2$ at a query and falls by at least $b_i$ at a call.

**Lemma 2 (look-up).** The look-up run is within

```math
\delta_0=\sqrt{32\nu}\,\min\left(Q,\;q+\sqrt{(q+1)c}\right)
```

of the compressed exact run. At $q=0$ their distributions are within statistical distance $c\nu$. If the slice has one point per key, a backward step can be treated as a forward step on that cell, and we put $\delta_0=\nu=0$ in all that follows.

*Proof.* Let the exact backward call also record whether it found an $x\in\mathcal{X}$, and call that $x$. This changes no distribution. Take errors on the look-up run.

*One step.* Fix a node and a point $(k,y)$. For $`u\in\mathcal{X}_k`$ let $L_u$ project on "$`u`$ holds $y$", so that $`\Pi_u=L_u\prod_{u'<u}(1-L_{u'})`$ projects on "the answer is $u$". Let $`\Pi_{\infty}`$ project on the rest, and put $`\Pi_{>u}=\sum_{j>u}\Pi_j\le 1-L_u`$. The part of $\mathbf{S}$ that changes the answer is

```math
\mathbf{S}-\sum_j\Pi_j\mathbf{S}\Pi_j=T+T^{*},\qquad T=\sum_u\Pi_u\mathbf{S}\Pi_{>u}.
```

The terms of $T$ with $u\in H$ vanish. The others have orthogonal ranges, and norm at most $\Vert L_uS(1-L_u)\Vert\le\sqrt{2/N}$ by (N2). So $\Vert T\Vert^2\le 2\nu$. A look-up step is $I=\sum_j\Pi_j\otimes O_j$ and the exact step is $\mathbf{S}I\mathbf{S}$, so they differ by $`\Vert[I,T+T^{*}]\Vert\le 4\Vert T\Vert`$. This gives $Q\sqrt{32\nu}$ for all steps, and $q\sqrt{32\nu}$ for the queries alone.

*Calls.* A call $i$ writes its answer $j$ to the history. Multiplied by $\mathbf{S}$, its error is $`\sum_j|j\rangle[\Pi_j,T+T^{*}]\psi_i`$. This is carried by exact steps, which keep the table held by $H$ and the registers, and answer correctly for that table. The commutator has four parts.

- $`\Pi_jT^{*}`$ and $`T^{*}\Pi_j`$ read only the vectors $\Pi_u\psi_i$ with $u\notin H$, in which the cell called next is in $D$. So each has norm at most $\sqrt{2\nu b_i}$. With $c$ groups and $(\ast)$, each gives $\sqrt{2\nu cq}$.
- After $T\Pi_j$, some $`u<j`$ holds $y$, so $i$ is the last call with a wrong answer. The final history and table therefore identify $i$. These terms form one group, with squares summing to at most $2\nu c$.
- $\Pi_jT$ shows a *new* answer, one in $\mathcal{X}$ but outside $H$. In the look-up run a new answer removes a cell from $D$, so at most $q$ of them precede $i$. Their number and the history identify $i$, which gives $q+1$ groups.

The sum is $`\sqrt{2\nu c}\,(2\sqrt{q}+1+\sqrt{q+1})\le\sqrt{32\nu(q+1)c}`$.

*The special cases.* At $q=0$, run both on one $f$. In the look-up run $f$ is uniform off $H$, so a backward call misses a preimage with probability at most $\nu$. With one point per key, the answer is a function of that cell's value. ∎

## 3. Layouts and the database lemma

### Layouts

A layout is the general form of the tags of Section 1. A cell's class is its position in a proof, and its names are the digests that its input mentions.

**Definition.** A *layout* gives each cell $x$ a *class*, or none. If $x$ has a class, it also has a list of *names*, which are read from $x$. A name is a pair of a class and a 32-byte value. The layout gives each value $y$ at $x$ a 32-byte *digest*, or none, so that the values with any one digest have density at most $p$. An entry $(x,y)$ *matches* a name if it has that class and that digest. The *walk* from a cell, or from a name, follows each name to its least match in $Z$ and goes on from there. A *root set* consists of the names of the Merkle roots of one transcript. Classes have ranks, and three rules hold.

- **(T1)** A cell names only classes of lower rank than its own.
- **(T2)** A cell names each class at most once.
- **(T3)** The walks from a root set name each class at most once in all.

Some cells with a class are *challenge cells*, whose values are the verifier's challenges. The input of a challenge cell $z$ and the entries on its walk determine a *prefix*, the transcript that the challenge answers, or none. A prefix determines a set $\mathrm{Bad}$ of values, of density at most $\varepsilon$. Put $\xi_z(Z)=1$ if $z$ has an entry and a prefix, and its value lies in $\mathrm{Bad}$, and put $\xi_z(Z)=0$ otherwise. The record $Z$ is *clean* if no class repeats a digest. It is *bad* if it is not clean or if some $\xi_z=1$.

A new entry at $x$ is dangerous if it repeats a digest or answers an old name. Let $L_1(x,Z')$ be the set of values whose digest already occurs in $Z'$, as a digest or a name of $x$'s class. An entry of $Z'$ contributes at most one digest, which is either its own or, by (T1) and (T2), one of its names. So $L_1$ has density at most $\eta=Qp$. All other values are harmless:

- **(F)** Adding $(x,y)$ to $Z'$, with $y\notin L_1$, changes neither cleanness nor any walk from a cell of $Z'$, since the new entry matches no name there. By (T1), the walk from $x$ itself does not depend on $y$.

### Example: the mode $G$

The top and the seal hash with $`G(\text{tag}\,|\,\text{cv}\,|\,\text{data})`$, whose three fields have 8, 32 and 88 bytes. The middle one is a chaining value. $G$ is unkeyed BLAKE2b-512 of exactly these 128 bytes, under a personalization string that is used nowhere else. That is one call of BLAKE2b's cipher, with $N=2^{1024}$, the block as its key and one fixed state as its input. The 64 output bytes are a balanced function of the resulting state, and the digest is a fixed half of them.

The tag holds a kind and a tree number (4 bits each), a level and two fields $j$ and $w$ (a byte each), and an index (4 bytes). Unused fields and bytes are zero. Inputs that do not fit the table have no class, and neither have kinds 10 and above, which derive seeds and masks. Kind 3 is skipped so that the numbers agree with those of the batch's mode (Section 9 of [the inner protocols](../short-proofs/tower-inner-protocols.md)).

In the table, the *circuit files* are the verifier's fixed data, and the *list* is the statement, a list of items.

| Kind | Role | Class | Names |
| --- | --- | --- | --- |
| 7 | binary tree over the circuit files | (7, tree, level, index) | its two children; level 0 holds data instead, in cv too |
| 6 | binary tree over the list | (6, tree, level, index) | the same |
| 8 | the *circuit digest*: cv is the root over the files, and the data are their length | (8) | the root of kind 7, whose level follows from the length |
| 0 | the *session id*: cv is the circuit digest, and the data are the list's root, the lengths, a format number and a salt | (0) | (8), and the root of kind 6 |
| 1, 9, 2 | transcript step number "index", which absorbs clear values (kind 1), one root with its tag (9) or a nonce (2) | (step, index) | in cv, the step before, or (0) at index 0; kind 9 also names its root, of kind 5 |
| 5 | Merkle node | (5, tree, level, index) | its two children; at level 1, the last blocks of two columns |
| 4 | block of column "index", with the level counted from 0 at the last block, and below 16 | (4, tree, level, index) | in cv, the block at level + 1; none for a first block, which has $j=1$ |

The children of index $i$ have indices $2i$ and $2i+1$, one level down, and lie in the data field. Children past the length are zero, and prefixes ignore them. A root has index 0 and level at most 32. The classes (8) and (0) and the names of the list use tree 0. The list's tree also holds any public table, such as one of anchors, and its level follows from both lengths. Ranks rise from first blocks through last blocks, nodes, (8) and (0) to the steps. The trees of one transcript have distinct numbers, which gives (T3).

A step of kind 2 ends a round. Its calls with $j=0,1,\ldots$ form one challenge cell, whose digest is that of $j=0$. The cell has no digest unless $w$ *grinding* bits, separate from the challenges, are zero, so the prover has to search for a nonce. The set $\mathrm{Bad}$ lies inside the values that pass this test, and so $\varepsilon$ is $2^{-w}$ times the error that the round would have without grinding.

The walk from a challenge cell has a prefix if it holds the whole chain of steps, the circuit files and the list, laid out as the files prescribe, and if the files are admissible (Section 4). It need not hold every column. A column counts as *erased* if one of its blocks or a node above it is missing or ill-formed, or if the cv of its first block differs from the session id. That cv is compared by value and is not a name.

The same table works on SHAKE128 of a fixed prefix and 128 bytes, which is one Keccak-f call and has $\nu=2^{-576}$. The mode $K$ is laid out differently, and leaves 167 bytes of the call free.

### Pinching

We pinch twice. Pinching on $L_1$ keeps the record clean and the prefixes fixed. Pinching on the values that certain walks are looking for lets us measure those walks.

**Lemma 3 (pinching).** In a plain run, let a set $L$ of values depend on the history, on the cell $x$ addressed and on $Z'$. The *pinched* run replaces $U$ by $LO+(1-L)U(1-L)$ at queries, and $S$ by $L+(1-L)S(1-L)$ at calls.

(a) For $L=L_1$, the two runs are within

```math
\delta_1=4q\sqrt{\eta}+4.3\sqrt{(q+1)c\eta}.
```

(b) Let the history list at most $n$ root sets over time, and put $v=np$. Let $L$ hold the values that match a name on a walk in $Z'$ from a set listed so far. Then pinched steps commute with these walks, and the two runs are within

```math
\delta_2=4q\sqrt{v}+2.9\sqrt{(q+1)cv}.
```

The saving on calls has a simple source. A pinched call can return a value in $L$ only if a query left it in $D$, so that happens at most $q$ times. So if an error returns such a value and pinched steps carry it, its call is one of the last $q+1$ to do so. That leaves $q+1$ groups in place of $c$.

*Proof.* The density of $L$ is at most $d=\eta$ in (a), and at most $d=v$ in (b), by (T3). Pinched steps are contractions, and we take errors on the plain run.

At a query the error is $L(U-O)+(1-L)UL$. Its two terms are orthogonal, so by (N1) it has norm at most $4\sqrt{d}$, and there are $q$ groups.

At a call the error is $\mathrm{Rec}$ applied to $(1-L)SL+L(S-1)$. The first term reads $L\psi_i$, so its norm is at most $\sqrt{2db_i}$. With $c$ groups and $(\ast)$ it gives $\sqrt{2dcq}$. The second term records a value in $L$, which we call a *hit*. A pinched call hits only at a cell of $D$, which then leaves $D$. So at most $q$ hits follow the error at $i$. It remains to recognize the hits in the final state.

(a) Let $L^H$ be the part of $L$ contributed by entries of $H$. The rest has density at most $qp$, and with $c$ groups it gives $c\sqrt{2qp}\le\sqrt{2cq\eta}$. Hits in $L^H$ show in the history. Split each carried term by the number $j\le q$ of such hits after $i$. Then $i$ is the $(j+1)$-th of them from the end, so there are $q+1$ groups, with squares summing to at most $2c\eta$. The three parts give the constant $`3\sqrt{2}<4.3`$.

(b) Let $\Omega_i(Z)$ be the set of entries that match a name on a walk in $Z$ from a set listed before $i$. On $L$ a pinched step is diagonal in $Z$, and off $L$ the walks and $\Omega_i$ are those of $Z'$. So later pinched steps keep both. An entry $e$ at $x$ is in $L$ at step $i$ exactly when $e\in\Omega_i(Z'+e)$, since by (T1) the path to a name of $x$'s class does not pass through $e$. So, from the error on, we can read "call $i'$ is a hit" off the final history and record, as $`e_{i'}\in\Omega_{i'}`$. Group the terms as in (a). The two parts give the constant $`2\sqrt{2}<2.9`$. ∎

### The record is rarely bad

**Lemma 4 (database).** (a) At $q=0$, the probability that $H$ is ever bad is at most $c\varepsilon+c^2p/2$ in a look-up run, and at most $c\nu$ more in $\mathsf{W}$.

(b) A $\delta$-valid plain run ends with

```math
\sqrt{\Pr[Z\text{ bad}]}\le\delta_1+\left(1+2(\delta+\delta_1+\sqrt{\eta})\right)(2q+\sqrt{c})\sqrt{\varepsilon}.
```

The look-up run is $\delta_0$-valid. Adding its distance from the exact run, we put

```math
\Phi=\delta_0+\delta_1+\gamma(2q+\sqrt{c})\sqrt{\varepsilon},\qquad\gamma=1+2(\delta_0+\delta_1+\sqrt{\eta}).
```

*Proof.* (a) The $j$-th new value is uniform. It lies in $L_1$ with probability at most $(j-1)p$, and in its own set $\mathrm{Bad}$ with probability at most $\varepsilon$. Otherwise (F) applies, and the record does not become bad.

(b) Pinch on $L_1$, at a cost of $\delta_1$, and let $`\psi'_i`$ be the states of the pinched run. A step at $x$ is diagonal on $L_1$. Off $L_1$, cleanness and every $\xi_z$ with $z\ne x$ can be read from $Z'$, by (F). So they commute with the step, and the run stays clean.

That leaves the steps at $x=z\notin H$. There $\xi_z$ is one set $Y$ of values, of density at most $\varepsilon$ and fixed by $Z'$. Put $Y'=Y(1-L_1)$. A pinched query and a pinched call, each followed by $\xi_z$, are

```math
O\xi_z+Y'(U-O)(1-L_1)\qquad\text{and}\qquad\mathrm{Rec}\,\xi_z+\mathrm{Rec}\,Y'(S-1)(1-L_1).
```

Since $\xi_z=0$ at the start, $`\xi_z\psi'_{\mathrm{end}}`$ is the sum of the second terms, carried by contractions. Stack these vectors over all $z$. The squared norm of the stack bounds the probability that some $\xi_z=1$. The $j$-th queries form a group, and different $z$ read orthogonal parts of $`\psi'_i`$. A cell enters $H$ only once on each branch, so all the calls together form one group.

To apply (N3) we need $`(1-L_1)\psi'_i`$ to be nearly valid. Let $\chi$ be a valid vector near the run, projected on $|Z'|\le Q$, which keeps it valid and moves it no farther away. Then $`\varphi^{*}(1-L_1)\chi=-\varphi^{*}L_1\chi`$ has norm at most $\sqrt{\eta}$. So $`(1-L_1)\psi'_i`$ is within $\delta+\delta_1+\sqrt{\eta}$ of valid vectors. Now (N3) gives $2\sqrt{\varepsilon}$ for each group of queries and $\sqrt{c\varepsilon}$ for the calls, times the stated factor. ∎

At $\varepsilon=2^{-132}$, [we compute](../../code/recursion/short-proof-tower/level_bits.py) 128.4 bits of classical calls from (a), and 64.9 bits of quantum queries, beside $c\le 2^{80}$ calls, from $\Phi$. Neither bound has a factor for the number of proofs or of circuits.

### The lower modes

The modes $K$ and $H_2$ fall short of this layout. Their circuit files come from a finite menu, fixed independently of $f$. They squeeze long challenges from further calls, and the batch's calls carry fewer tags. Appendix A sketches how the argument adapts, with larger constants: $\delta_0$ doubles, for instance, and the batch's collision term becomes $3c^2p/4$.

Two other pages treat these modes by proofs of their own, given that the circuits force the tagged bytes and that there is one shape of history proof. Theorem 5 of [the inner protocols](../short-proofs/tower-inner-protocols.md) reaches the classical term $c^2p/2$ despite the missing tags, and covers the history proof as well. Theorem 1 and Proposition 1 of [graded towers](graded-proof-towers.md) cover quantum queries too. They give both modes the same 128.4 and 64.9 bits as $G$, with the two shapes of wallet proof counted as one event.

## 4. Boxes and the main theorem

To repeat the step, we need a theorem whose conclusion has the same shape as its hypothesis. So we let an arbitrary ledger use one level's proofs through three interfaces, and show that these can be replaced by an ideal functionality, which we call a *box*. The box accepts a proof only when it is handed what lies beneath. A ledger together with its box is again a ledger, which now uses the proofs of the level below.

### Formats

A *format* $(\mathsf{P},\mathsf{V})$ is a public-coin interactive oracle proof, whose messages are clear values and oracles made of columns, compiled by BCS in a layout. It is described by its circuit files. Its statement is a *list* of items, in which we include the circuit digest and everything else public that $\mathsf{V}$ reads. A prefix consists of the files, the list, and the messages and challenges so far. The interactive verifier rejects if it opens an erased column.

A proof vouches for its *children*, which are lower proofs or, at the bottom, witnesses. They are tested by a fixed predicate $\mathsf{Chk}(\text{list},\text{children})$, which reads the circuit files and not their digest. For a seal, the children are wallet proofs and $\mathsf{Chk}$ runs their verifier. Circuit files are *admissible* for $\mathsf{Chk}$ if three conditions hold.

- **(i)** There are sets $\mathrm{Bad}(\text{prefix})$ of density at most $\varepsilon$, and an extractor that maps each accepted transcript with no challenge in $\mathrm{Bad}$ to a table of wire values that satisfies the circuit.
- **(ii)** A decoder maps such a table to children that pass $\mathsf{Chk}$.
- **(iii)** The circuit, $\mathrm{Bad}$, $\mathsf{Chk}$, the extractor and the decoder do not depend on $f$.

Condition (i), also labeled HR, is round-by-round knowledge soundness. Condition (ii), or HC, says that the circuit is correct. Condition (iii) is why we idealize one hash at a time: whatever hash the circuit computes has to be real code.

We ask that the compiled format use its layout as the example of Section 3 does. The verifier $\mathsf{V}$ calls the list's tree, the session id, every step, and the paths and blocks of the columns that it opens. Each digest that it follows is a name, its encodings are injective, and the walk from a challenge cell reads that challenge's prefix. The prover $\mathsf{P}$ refuses children that fail $\mathsf{Chk}$. Otherwise it makes a proof, runs $\mathsf{V}$ on it, and aborts if $\mathsf{V}$ rejects.

### Games and boxes

A *game* $\mathcal{G}$ is any classical machine that talks to the adversary and reaches $f$ only through three *interfaces*. It plays the honest wallets, signing devices, validators and miners, and its other hashing is code on $E^{\circ}$. From now on an event reads only the game's view. The real interfaces are computed by calls. In the box $\mathcal{F}=\mathcal{F}[\mathsf{Chk}]$ there is no $f$. The adversary sees the arguments of each use of an interface, and answers at once.

| Interface | Real | In the box $\mathcal{F}$ |
| --- | --- | --- |
| Name, on circuit files or on the items of a list | Returns the circuit digest, or the root over the items together with their length. | The adversary supplies the answer, which must be the same for equal arguments and new for new ones. |
| Check(list, $\sigma$), on a proof string $\sigma$ | Returns $\mathsf{V}(\text{list},\sigma)$. | Returns the stored verdict, if there is one. Otherwise the adversary hands in children, or none. Their value under $\mathsf{Chk}$, or 0 for none, is stored and returned. |
| Make(list, children, randomness) | Runs $\mathsf{P}$. | Refuses if $\mathsf{Chk}$ fails. Otherwise the adversary aborts, or supplies a string $\sigma$ that is within the format's length and has no stored 0. The verdict 1 is then stored for it. |

A game gives Name only admissible files, and its lists hold only circuit digests that Name gave it. Any test vectors that it uses must come from Make.

This box is *online*, since children are due as soon as a proof is accepted. In the *deferred* box $\mathcal{F}^d$ the adversary declares new verdicts freely. At the end $\mathcal{G}$ *picks* some lists that hold a verdict 1, say those of the winning chain, and an event counts only if the adversary then hands in passing children for them.

### Removing one level

**Theorem 1 (removing one level).** Fix $E^{\circ}$, $\mathcal{G}$, $\mathsf{Chk}$ and an adversary $\mathcal{A}$. Suppose that $\mathcal{A}$, $\mathcal{G}$ and the real interfaces together form a $(q,c)$-run in $\mathsf{W}$ that accepts at most $n$ lists on any branch, whatever the answers. Then there is an explicit straight-line adversary $\mathcal{B}$ against $\mathcal{F}$ such that, for every event, its probabilities against the two adversaries satisfy

```math
\sqrt{P_{\mathcal{A}}}\le\delta_0+2\delta_2+\sqrt{P_{\mathcal{B}}+\Phi^{\prime 2}},
```

and the same holds with $\mathcal{A}$ and $\mathcal{B}$ swapped. Here $\Phi'$ is $\Phi$ with $\gamma$ raised by $4\delta_2+4\sqrt{v}$. At $q=0$,

```math
|P_{\mathcal{A}}-P_{\mathcal{B}}|\le c(\varepsilon+\nu)+c^2p/2.
```

Against $\mathcal{F}^d$, both upper bounds on $`P_{\mathcal{A}}`$ hold, with $\delta_2=v=0$.

The three terms pay for inverting by look-up ($\delta_0$), for measuring walks while the run goes on ($2\delta_2$), and for a bad record ($\Phi'$).

*Proof.* $\mathcal{B}$ runs $\mathcal{A}$ once, in a look-up run, and plays the real interfaces by calls. It keeps children for each list, including passing ones that were given to Make. When $\mathsf{V}$ accepts a list for which none are kept, $\mathcal{B}$ lists the root set of $\mathsf{V}$'s chain of steps, as in Lemma 3(b). It measures $\omega(Z)$, the inputs on the walks from that set, then extracts, decodes and keeps the result. It answers Check with the kept children if $\mathsf{V}$ accepts, and with none otherwise. A *failure* occurs if decoded children fail $\mathsf{Chk}$, or if two arguments of Name get one answer. After a failure, or after $\bot$ at a call, $\mathcal{B}$ answers arbitrarily.

*The measurements go unnoticed.* Let $R_0$ be the compressed real run and $R_1$ the look-up run, which is within $\delta_0$ of it. Let $R_2$ add the measurements to $R_1$, but leave their outcomes unread and keep $\mathsf{V}$'s verdicts. The runs $R_1$ and $R_2$ list the same root sets, so pinch both by Lemma 3(b), to get $`R'_1`$ and $`R'_2`$. In $`R'_2`$ each measurement commutes with all later steps. So, at every frontier, $`R'_2`$ is $`R'_1`$ followed by the measurements. Hence a set of histories that ignores the outcomes has amplitudes within $\delta_0+2\delta_2$ in $R_0$ and $R_2$.

*The box agrees with $R_2$ until $\bot$ or a failure.* Calls are recorded, so equal arguments get equal answers and verdicts. A string from $\mathsf{P}$ has passed $\mathsf{V}$, so it has no stored 0. The predicate $\mathsf{Chk}$ is fixed, so kept children pass again.

*A failure makes $Z$ bad.* Let $R_3$ be $R_2$ halted at a failure. It is a plain run, and a failure before any $\bot$ has the same probability in $R_2$, in $R_3$ and in $\mathcal{B}$'s run. Suppose that a record $Z$ is in the support at a failure and is not bad. If two arguments of Name had one answer, then going down both trees in $H$ would give two cells of one class with one digest. So the failure must be one of decoded children.

In a clean $Z$ a name has at most one match, and $H$ holds the tree over the circuit files and all of $\mathsf{V}$'s calls. So the walk from each challenge cell on $\mathsf{V}$'s chain reads $\mathsf{V}$'s own files, list and chain, with $\omega$ below the roots, and its opened columns are those that $\mathsf{V}$ read. We call this the *read-out*. The prefixes are thus those of one accepted transcript, and none of its challenges is in $\mathrm{Bad}$. By (i) and (ii) the decoded children pass, so there was no failure after all.

*The run $R_3$ is $(\delta_0+2\delta_2+2\sqrt{v})$-valid.* At a frontier, $R_2$ is within $\delta_0+2\delta_2$ of $\mathsf{M}\chi$, where $\chi$ is valid and $\mathsf{M}$ stands for the measurements so far. At the cell addressed, $\mathsf{M}(1-L)=\mathsf{M}'(1-L)$ for an $\mathsf{M}'$ that reads only $Z'$. So

```math
\varphi^{*}\mathsf{M}\chi=\varphi^{*}L\mathsf{M}\chi-\mathsf{M}'\varphi^{*}L\chi
```

has norm at most $2\sqrt{v}$. Halting only projects on histories. Lemma 4(b) now bounds the probability of a failure by $\Phi^{\prime 2}$.

*Both directions.* The run $R_0$ never meets $\bot$. In $R_2$, "event and no $\bot$" has probability at most $`P_{\mathcal{B}}+\Phi^{\prime 2}`$, which gives the first display. Conversely $`P_{\mathcal{B}}\le\Pr_{R_2}[\text{event or }\bot]+\Phi^{\prime 2}`$, and that set has probability $`P_{\mathcal{A}}`$ in $R_0$. Chaining the relations $\preceq$ gives the swapped bound.

*The special cases.* At $q=0$, $D$ is empty and $R_1=R_2$, so Lemmas 2 and 4(a) apply. Against $\mathcal{F}^d$, $\mathcal{B}$ declares $\mathsf{V}$'s verdicts in $R_1$, and halts if two arguments of Name get one answer. At the end it measures $Z$ and decodes the picked lists. All of them pass unless $Z$ is bad. ∎

Take a fully tagged layout, as in the mode $G$, with $\varepsilon=2^{-132}$, $n=2^{40}$ and $\nu\le 2^{-248}$. The losses then reach 1 where those of Lemma 4 did, at $c=2^{128.4}$ for $q=0$ and at $q=2^{64.9}$ for $c=2^{80}$. Between these two cases, the term $\delta_1$ also requires $`qc^2<2^{252}`$. Extracting online costs little, with $`2\delta_2<2^{-33}`$ at $q=2^{64}$ and $c=2^{80}$. That figure is an amplitude, and a game of guessing a bit pays it without squaring. The batch's mode $H_2$ has fewer tags. The sketch in Appendix A, which adapts this proof to it, gives $c=2^{128.1}$ and $2\delta_2\approx2^{-20}$. Its collision term is $3c^2p/4$, where the other proofs cited in Section 3 reach $c^2p/2$ and so 128.4 bits.

The theorem does not bound the time of $\mathcal{B}$, which Section 6 takes up. In the mode $G$, with quantum RAM and $Q\le 2^{66}$ steps, walks included, a step takes [$2^{17.5}$ to $2^{18.7}$ gates](../../code/recursion/short-proof-tower-recording/table_counts.py), plus the decoding. The table and its index for walks add a distance of about $6Q(2^{-73}+\sqrt{\eta})$, by Lemma 5 at $\rho=2^{-146}$. At $Q=2^{66}$ [this amplitude is](../../code/recursion/short-proof-tower/scale_terms.py) $2^{-4.4}$, far above $2\delta_2$. A table with $\rho=2^{-170}$ brings it to $2^{-16.4}$, at up to $2^{18.9}$ gates per step. The cap on $Q$ excludes the $2^{80}$ calls above, which would cost $\mathcal{B}$ over $2^{97}$ gates.

### Hiding

The box $\mathcal{F}$ shows the adversary the children of every honest proof, so it says nothing about privacy. For proofs that are masked with randomness we want a box that keeps the children back, and that reveals a list only when its proof is published.

In the *hiding box* $\mathcal{F}^h$, an honest proof is represented by an opaque *handle* until a fourth interface, Show, publishes it.

- Make(maker, list, children), if $\mathsf{Chk}$ holds, shows the adversary nothing and returns a handle, the same one for equal arguments. Only $\mathcal{G}$ writes handles, which it may also use as children for a hiding box above.
- Check on a handle shows nothing, and returns 1 on the handle's list. It is asked on no other list.
- Show(handle) gives the adversary the list, and takes a string $\sigma$ as the Make of $\mathcal{F}$ does, but only once and with no abort. The handle then stands for $\sigma$.
- On a list that has been shown, or in the deferred form on any list, the adversary declares the verdicts on strings. For handles and shown lists the box's own children count. For the rest the adversary hands them in.
- Name takes no list.

The real Make keeps $\mathsf{P}$'s string under the handle, or aborts, and the real Show returns that string. No interface ever reveals seeds or masks. A maker whose seeds can leak uses the Make of $\mathcal{F}$, which remains available for all admissible formats. Extraction is for new lists and not for new strings, so nothing here stops an adversary from turning a shown proof into another proof of the same list.

In a *masked* format, $\mathsf{P}$ makes one or more *attempts*. The first tree of an attempt is *hidden*, with $\ell$ blocks per column, and clear values may precede it. Later trees, and all that is sent about them, are functions of the challenges and of one vector, which we count as a message. Salts and nonces do not depend on the maker, the children or the masks. We ask three things more.

- **(Z1)** Each attempt draws a uniform 256-bit seed, which is never shown and is new for new arguments. One call holds the seed. The calls that derive masks hold 256 bits of its answer, which are used nowhere else. The attempt's seed and mask calls have distinct tags and no class, its block and node calls have distinct classes, and all its other calls are of other kinds.
- **(Z2)** Suppose the masks are uniform, the children pass, and the challenges come from earlier messages in any way. Then any failure of an attempt is due to a public test on the challenges or the grinding. Otherwise each message, the last being the opened columns, is uniform subject to the equations of $\mathsf{V}$ that involve no call, given the earlier messages and challenges. A *sampler*, fixed by the files, draws the messages in turn with this distribution. Its inputs are the list, the challenges so far, and uniform words of the masks' field. It makes no call, and for an attempt it has at most as many gates as $\mathsf{P}$.
- **(Z3)** Given the children and the earlier messages and challenges, the first block of each hidden column takes any one value with probability at most $p$. So does each unopened first block, in any attempt, given all of that attempt's messages and challenges as well. Here earlier means before the hidden tree, and in a failed attempt no column counts as opened.

The simulator commits to random digests, samples the messages without any children, and at the end programs the oracle so that the few opened columns hash to their digests. It programs no challenge. The delicate part is that extraction from the adversary's own proofs has to go on beside this programming.

**Theorem 2 (hiding).** Take the mode $G$, a masked admissible format and at most $m$ attempts in all, and let $c$ charge each hiding Make the most calls that $\mathsf{P}$ can make. Let $`P_{\mathrm{ab}}`$ be the probability that some real hiding Make aborts on passing children. Then the square-root bounds of Theorem 1 hold for $\mathcal{F}^h$, in both directions online and as an upper bound on $`P_{\mathcal{A}}`$ in the deferred form, with $`P_{\mathrm{ab}}`$ added under the root and $\delta_0$ replaced everywhere by

```math
\delta_h=2(\ell+4)m\sqrt{qp}+4q\sqrt{mp}+\sqrt{(\ell+7)mcp}.
```

At $q=0$ the loss grows by $`P_{\mathrm{ab}}+\delta_h^2`$. If Show also hands over the maker and the children, then every admissible format, masked or not, obeys Theorem 1 with $`P_{\mathrm{ab}}`$ added.

For $m=2^{31}$, $q=2^{64}$, $c=2^{80}$ and $\ell\le 16$, [we have](../../code/recursion/short-proof-tower/level_bits.py) $`\delta_h<2^{-46}`$. That is not the whole loss, because the box still extracts. At these counts, with $\varepsilon=2^{-132}$ and $n=2^{40}$, $\Phi^{\prime 2}$ [is about](../../code/recursion/short-proof-tower/scale_terms.py) $1/4$. So in a game of guessing a bit, where $`P_{\mathcal{B}}=1/2`$, the theorem gives only $`P_{\mathcal{A}}\le 0.751`$, before $`P_{\mathrm{ab}}`$. Beside $2^{80}$ calls, that bound is $1/2+2^{-20}$ at $q=2^{54.9}$ and reaches 1 at $q=2^{64.4}$. At $q=0$ it reaches 1 at $c=2^{127.9}$, as in the table of Appendix A. The term $\Phi'$ pays for extraction alone. The hops of the proof end in a run that uses no children, and cost only $\delta_h$ and $`P_{\mathrm{ab}}`$. Theorem 7 of [the page on the masked seal](masked-wallet-aggregation.md) argues hiding directly, with no such term.

*Proof.* We pass from the real run to a simulated one in five hops, and then repeat the proof of Theorem 1 on the simulated run. The adversary is idle while an interface runs. Each hop is a relation $`\preceq_{d,h}`$ in both directions, obtained as in Lemma 1. We halt both runs by one rule on the history, and find one of the two in which the rule fires with probability at most $h$ and on which the errors, once taken, sum to $d$.

To reprogram $f$ we add an *overlay*, a list of entries in the history. A step at a cell of the overlay reads its latest entry there, and leaves alone whatever lies beneath, in $H$ or in the cell's register. Writing an entry touches no register. So $|D|\le q$ and $(\ast)$ stand, and a run of exact steps and such writes is valid at every cell that it reads from a register.

*Hop 0: prove late.* Run $\mathsf{P}$ at Show, once for each handle, and halt on an abort. Answer Check on a handle by 1. Fix $f$, the seeds and all other randomness of $\mathsf{P}$. The two runs agree up to the first Make on which $\mathsf{P}$ would abort, so $d=0$ and $`h=P_{\mathrm{ab}}`$. Repeated arguments and handles that are never shown now cause no call, while the Makes of $\mathcal{F}$ remain ordinary calls. With $\mathcal{B}$ running $\mathsf{P}$ on the maker and children that Show hands over, Theorem 1 gives the theorem's last sentence. From here on the halt on an abort stays in every run.

*Hop 1: answer the secret calls afresh.* Order an attempt's secret calls in $\ell+2$ *layers*: the seed, the masks, the first blocks of the hidden columns, the second blocks, and so on. The first two layers open the attempt, and the others follow the calls that precede the hidden tree. In an exact run the order of calls changes nothing. In the new run each secret call writes a fresh uniform value to the overlay. Treat a layer as one step, halt if $H$ or the overlay already holds one of its cells, and take errors on the new run. Where all the cells of the layer are $\bot$, $\mathrm{Rec}\,S$ gives fresh values too, and the two steps agree.

By (Z1) the attempt's own earlier entries are not cells of the layer, and an older entry can equal only the call with its tag or class. It does so with probability at most $p$. The seed call holds the seed, a mask call holds 256 bits of the seed's answer, and a later block holds the digest of the block before. In the new run these are fresh, and independent of all older entries. For a first block, note that the calls since the second layer read the masks only through messages. So given the children, the messages and the challenges, the masks are independent of the registers, and (Z3) applies. Hence the rule fires with probability at most $cp$ for each layer, and $D$ meets the layer with weight at most $qp$. A given layer of the $j$-th attempt forms a group, so $d=2(\ell+2)m\sqrt{qp}$ and $h=(\ell+2)mcp$.

*Hop 2: drop what is never shown.* At the end of each attempt, delete entries from the overlay, so that later steps read what lay beneath. We do this in two hops, first for the seed and mask entries, and then for the blocks of unopened columns. During the attempt nothing reads these entries, by (Z1) and because $\mathsf{V}$ calls only opened blocks. Keep the deleted entries in the history, unread, halt at a call that meets one, and take errors on the run without them. The two runs differ only at steps that address a deleted entry.

Given the rest of the state, a given cell is a deleted entry of a given attempt with probability at most $p$, since only the entry with its tag or class can equal it. In the first drop, the seed and the 256 bits of its answer are read by nothing else. After it the masks are simply uniform values. In the second drop, a later block holds the digest of the block before, which nothing else reads. A first block is covered by the second part of (Z3), as the run reads the masks only through messages, and a failure depends only on challenges and grinding. So the $j$-th queries have weight at most $mp$ on deleted entries, and each drop has $d=2q\sqrt{mp}$ and $h=cmp$.

*Hop 3: simulate.* The values of all hidden blocks are now independent and uniform. Draw them first, make the other calls as $\mathsf{P}$ does, and read each challenge off $f$. The challenges depend on the masks only through earlier messages. So by (Z2), the sampler gives each message in turn with the same distribution, with no children. Salts, nonces, later trees and failures need no children either. Last, write the opened blocks to the overlay, each holding the session id or the digest drawn for the block before. We call this *planting* them. Nothing has read them before, and $\mathsf{V}$ then accepts. This hop is exact, and the new run has no more calls or gates than the old.

*Hop 4: guard the plantings.* Count the overlay as part of $H$, and add two tests to each attempt, which measure $Z$ and may halt. The first comes when the digests have been drawn, before any node of the hidden tree is called. It halts if a drawn digest equals a digest or name of its class in $Z$. An entry contributes at most two pairs of a block's class and a value: its digest and its name if it is a block, or its two names if it is a node of level 1. So it trips the test with probability at most $2p$.

The second test comes just before the planting, and halts if a cell to be planted is in $Z$. After the first test this can happen only at a first block. A later block names a drawn digest, so it was not in $Z$ then, and the attempt has not called it since. For first blocks use the prover's order of draws, which gives the same state by hop 3. There all columns are fixed once the calls before the hidden tree are made. At that time an entry is the first block of the column with its class with probability at most $p$, by (Z3). The later calls and the first test commute with this property of $Z$.

On $H$ the tests give $h=3mcp$. On $D$ they have weights $2qp$ and $qp$, and a test of weight $b$ moves the state by $\sqrt{2b}$. So $d\le(2+\sqrt{2})m\sqrt{qp}$ at every frontier.

*Adding up.* By $\sqrt{P+h}\le\sqrt{P}+\sqrt{h}$, hops 1 to 4 sum to at most $\delta_h$, and at $q=0$ only the terms $h$ remain. Call the resulting run $R_1$. It is $\delta_h$-valid, since the run before hop 4 has only exact steps, writes to the overlay and halts. It uses no children. It is plain except for the plantings, each of which adds to $H$ an entry at a cell that is $\bot$. They take the place of calls of $\mathsf{P}$, so $|Z|\le Q$ still. $\mathcal{B}$ plays $R_1$, declares $\mathsf{V}$'s verdicts on shown lists, and extracts on the other lists as in Theorem 1. All halts are counted with $\bot$.

*What a planting touches.* Take any run, plain or pinched, that makes the same tests and calls. Between the first test and the planting, only the attempt acts. It uses each class of block and node once, so of its calls only those for the hidden tree's nodes of level 1 have or name the class of a hidden block. So on every record in the support:

- **(P1)** A planted entry repeats no digest of its class.
- **(P2)** The only name that it matches is in the attempt's own node of level 1, or in the next planted block of its column, and it is the only match of that name.
- **(P3)** The attempt's nodes of level 1 name drawn digests, so their cells were $\bot$ when it called them.

A planting is the same isometry in a plain run and in its pinched form, and causes no error.

*Lemma 3 beside the plantings.* Part (a) uses only $(\ast)$, $|Z|\le Q$ and the history, so it stands. In (b), no root set is listed during an attempt. In the pinched run a node of level 1 records a value off $L$, by (P3), so it lies on no listed walk, and later pinched steps keep it off. By (P2) the planting then leaves the listed walks alone, and commutes with measuring them on these states. In a carried error term such a node may lie on a listed walk. Then by (P2) the planting extends the walk and the sets $\Omega_i$ by planted entries only. The history tells these from called entries, so the hits are recognized as before.

*Lemma 4 beside the plantings.* From the start of Show, put $\xi_z=0$ if the walk from $z$ reads the list being shown or one shown earlier. This multiplies $\xi_z$ by a projection that is diagonal in $Z$, so it only shortens the vectors $`\xi_z\psi'_i`$. At later steps $\xi_z$ is still read from $Z'$ off $L_1$, or is one set of density at most $\varepsilon$. A planting keeps the record clean, by (P1). It also keeps each $\xi_z$ on a clean record. By (P2) it can change only whether a column of the prefix is erased. Let the walk from $z$ reach a planted block. If its session id is the attempt's, then the walk runs through the attempt's own entry of class (0) and its calls for the list's tree, which are in $H$. It reads the shown list, and $\xi_z=0$ before and after. Otherwise the column is erased before and after, since its first block is missing or holds another session id. So on the states of the run a planting commutes with $\xi_z$, which is all that the proofs of (a) and (b) use.

*Theorem 1 beside the plantings.* A planting changes no earlier answer. A run of $\mathsf{V}$ on the shown list and $\sigma$ before Show would repeat itself after Show, by the second test, so it accepted, and $\sigma$ has no stored 0 unless there was a failure. A failure of decoded children occurs on a list that has not been shown, where the read-out holds and $\xi_z$ has its old value. In the deferred form the same is true of every picked list for which the adversary owes children. The rest of the proof is unchanged, with $R_1$ and $\delta_h$ in place of the look-up run and $\delta_0$, and the relations chain from the real run through the hops. ∎

Seeds derived by a PRF add its advantage, in a first hop, and so do masks taken from another hash. The advantage is added under the root, once for each key, and a key must be used nowhere else. It has a meaning only for a bounded $\mathcal{A}$, and is taken against a distinguisher that runs the whole game and simulates $f$. With the table of Lemma 5, that costs about the gates of Theorem 3, and the table's distance twice, once on each side of the hop.

Masks read from disjoint bits of an answer are exactly uniform in a field of characteristic 2. In another field, their distance from uniform is added under the root for each attempt, as soon as hop 1 has made them fresh.

The theorem does not cover one seed used with two different tuples of arguments. Whether a particular prover meets (Z1) to (Z3) is a separate question, which Section 6 of [the page on the masked seal](masked-wallet-aggregation.md) considers for its protocol. Wallet proofs are in another mode and have arguments of their own, in [the page on what masked proofs hide](../zero-knowledge/masked-proof-hiding.md) and, as a sketch, in Theorem 3 of [graded towers](graded-proof-towers.md).

## 5. The ladder

To get from a block down to its witnesses, we apply Theorem 1 once per level, each time with a different hash ideal. We call this chain of arguments the *ladder*. Before each rung, a hash that has been real code has to become an oracle, and that passage is a heuristic.

### Nesting the boxes

Take depth 3. With $G$ ideal, Theorem 1 replaces the top by a box whose $\mathsf{Chk}$ verifies batches with real BLAKE3. The game and this box together are again a classical machine. Its $\mathsf{Chk}$ is the batch's Check, together with Name wherever the upper verifier hashes a list by the lower hash. A lower circuit digest that is fixed in the upper files is also read as an answer of Name. So the machine is a game for the batch's format. In the deferred form, a picked list picks its children's lists.

The same holds further down. The history proof is one more format, on another slice of BLAKE3. That slice has density $2^{-208}$ for each shape of history proof (Section 5 of [graded towers](graded-proof-towers.md)), and we take $\nu\le 2^{-204}$.

The lower Check here is the verifier as the upper circuit states it. It reads a *long string*, which spells out the input of every hash call, along with the bits and filler words that the circuit leaves free. Condition (i) must hold for that verifier. That it accepts whatever validators accept on a proof's bytes is a hypothesis on the validators' code. [A test](../../code/systems/proof-tower-machine-checks/compare.out) compares the two verdicts on honest and altered wallet proofs and batches.

### The heuristic

We now have an attacker against real BLAKE3, and Theorem 1 wants one against a random slice.

**Heuristic.** Take the tower's own circuit files, and a game on the ladder with real interfaces for one level. Fix the event that the attacker wins, a class of machines, and that level's slice $\mathcal{X}$ of the real cipher $`E^{*}`$. Whoever exhibits a machine of $t$ gates that causes the event with probability $P$ under $`E^{*}`$ can exhibit one of $t$ gates, with oracle steps priced at $g$ gates, that causes it with probability at least $P$ in $\mathsf{W}$ with $`E^{\circ}=E^{*}`$. Here $t$ includes the work of finding the machine, and $g$ is at most the least amortized cost of a call (Section 6).

The wording follows [Rogaway](https://eprint.iacr.org/2006/281): a small machine that prints a collision exists, and the question is whether anyone can write it down. The heuristic is not a theorem or a falsifiable assumption. It returns some machine, in another run of the game, so it does not say that the original attacker knows a witness. Depth $j$ uses it $j$ times, and once more with a history proof. Each use is followed by Theorem 1, or by its form for the lower modes (Section 3).

At the top there is a recipe for the new machine, provided that the attacker uses $G$ as a black box. We *reroute* its calls to the random function. No circuit computes BLAKE2b, so the provers work as well with one function as with the other. That the rerouted attacker wins as often as before is still assumed, since it may have been built around answers of BLAKE2b. This is the usual random-oracle heuristic, for a hash that no circuit computes.

Below the top, rerouting fails, because $\mathcal{B}$ contains the provers of $\mathcal{A}$ and they prove the lower hash's code. If we reroute the calls of $H_2$, the batches pass under the random function, but the top's circuit still checks them with BLAKE3's gates. So here the heuristic simply assumes that level's conclusion, that there is an attack one level down. For attackers that are not black-box, its use at the top does the same.

Lower circuits compute these primitives too. A wallet proof's circuit computes the batch's hash, BLAKE3. The history proof's circuit computes BLAKE3 as well, from which its own challenges come. It is the only circuit that computes its own level's hash. It also computes twelve of the rounds of Keccak-f, the wallet proof's primitive, as the permutation of TurboSHAKE ([Bertoni et al.](https://eprint.iacr.org/2023/342)).

Some restriction on the circuit files is necessary, as we see by adapting the counterexample of [Canetti, Goldreich and Halevi](https://eprint.iacr.org/1998/011).

**Proposition 1 (levels need not compose).** In any layout on BLAKE3 there is an admissible batch format for which Theorem 1 holds at both upper levels, depths 1 and 2 are unchanged, and depth 3 is broken with $G$ ideal. So admissibility, an ideal $G$ and security at depths 1 and 2 do not give security at depth 3.

*Proof.* Let the batch's verifier also accept if the first message is an oracle-free program, of bounded size and time, that maps the prefix to the next 256-bit challenge. That round has no salt, nonce or grinding. The program names only one challenge, so $\mathrm{Bad}$ gains one value and $\varepsilon$ grows by $p$. The top's circuit gains an interpreter. With the real hash, BLAKE3's code is such a program. So a batch passes on any list, and the top's honest prover proves it. ∎

The interpreter makes one format fail under every hash with short code. Against BLAKE3 alone it is not needed. Let the batch's verifier compute the next challenge from the prefix by code on $E^{\circ}$, and accept if the two agree. Again $\mathrm{Bad}$ gains one value, and with the real hash every batch passes. Here nothing interprets a program, and the batch's circuit is unchanged: the fault lies in the tests of the interactive verifier.

These formats are contrived, but [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) prove false statements in a natural one, based on the GKR protocol. Their simplest circuit needs no interpreter. It contains the code of the commitment scheme and of the hash, takes its own digest as the witness, and so computes the verifier's first challenge (their Theorem 1). Their Section 4 gets the same effect from an interpreter, with no hash in the circuit.

As with GKR, each of our formats leaves some wires uncommitted (Section 8 of [the inner protocols](../short-proofs/tower-inner-protocols.md)). Accordingly, we grant the heuristic only case by case, to fixed circuit files that have two properties. Both are hypotheses about the files. First, none of the files interprets a program. For ours this rests on their design, and lies outside the mechanical checks. Second, a level meets its own slice, where its challenges are derived, only through the hash calls of the compiled format. Neither its circuit, on any witness, nor its interactive verifier, on any transcript, evaluates a cipher there in either direction, or tests an evaluation that the prover supplies. Each clause shuts out one of the counterexamples above. We have no proof that the two properties make the heuristic true, so the grant is to the tower's own files, and not to all files that have them.

The interactive verifiers are those of Sections 4 to 7 of [the inner protocols](../short-proofs/tower-inner-protocols.md). Their tests are fixed equations, in a field, on the messages, the challenges, the opened columns and the circuit's public tables. So they evaluate no cipher, and the only evaluations that they test are the circuit's. Among the circuits, the second property constrains only the history proof's, the sole one that computes its own hash. The calls in its slice are keyed and those its relation makes are unkeyed, so the circuit has the property if it fixes the flags of its calls (Section 2 of [the end-to-end analysis](../systems/tower-design-end-to-end.md)). [A symbolic check](../../code/sets/pruned-epoch-nonspend/child/slice_check.out) of our circuit confirms that it does.

The uses above the wallet proofs are there for malicious aggregators.

**Proposition 2 (honest aggregators).** Let an event hold only if $\mathcal{G}$ itself made all the lists that it picks, and their batches, so that the winning chain has no malicious aggregator. Take $G$ and the batch's hash real. Unless two arguments of Name get one answer, the event is at most as likely as it is with deferred boxes at all levels above the wallet proofs, against a machine that also runs those levels' interfaces. No heuristic is used.

*Proof.* $\mathcal{B}$ plays the upper interfaces as code and declares their verdicts, so the game's view is unchanged. Make has given it passing children for each picked list. ∎

### The last reduction and the classical sum

At the foot of the ladder the attacker hands over witnesses, and an ordinary reduction takes over (Theorem 1 of [the ledger](../systems/hash-signature-ledger.md), as used in Lemma 6 of [the end-to-end analysis](../systems/tower-design-end-to-end.md)). If the opened notes are worth more than the pool, it finds a BLAKE3 collision, a preimage of zero or, with a history proof, a TurboSHAKE128 collision. This event says nothing about a second spend of a note that nobody opens. Ruling out repeats on chain, and unfunded flows from Zcash's transparent pool, would add a term for SHA-256.

Charge the $c$ calls of all parties at every level, and take the generic $c^2p/2$ for each collision. A level loses $2^{-132}c+c^2p/2$, by Theorem 1 under $G$ and by the proofs cited at the end of Section 3 in the lower modes. The two shapes of wallet proof count as one event, given that there is one shape of history proof (Section 3). The history proof has round error $2^{-140}$, and brings the second collision term. With it, the total at depth $j$ is

```math
\Sigma_j(c)=2^{-132}jc+2^{-140}c+(j+3)c^2p/2,
```

apart from terms that sum to less than $2^{-200}c$. [We compute](../../code/recursion/short-proof-tower/level_bits.py) 127.4, 127.2 and 127.1 bits of classical calls at depths 1, 2 and 3, against 127.9, 127.6 and 127.4 with no history proof.

These sums charge nothing for the reductions' time. Section 6 of [graded towers](graded-proof-towers.md) sketches a classical count that does, at guessed prices, with $2^{159}$ bits of memory and a cap on honest work. It leaves 126.3 to 126.9 bits at depth 3, or 119.9 to 123.8 if the reductions pay for an in-place circuit per call. Without the cap the two ranges are 114.6 to 114.8 and 113.3 to 114.3 (Appendix A of [the graded tower and the seal](../short-proofs/graded-tower-seal.md)).

Theft reduces to a collision, a preimage of zero or a forged signature (Lemma 7 and Statement 2 of the end-to-end analysis). To bound forgery we read the hashes of [our SPHINCS+-type signer](../signing/stateless-hash-signer.md) as one more oracle. That is a further assumption, and not an instance of the heuristic. Appendix B has the figures.

### How much the heuristic assumes

Take classical attacks on supply integrity, counted in calls, and honest provers that never fail. A collision of the ledger's hash wins every game on the ladder, real or ideal. So suppose that no attack on the real ledger beats a birthday search. Then the heuristic is true for a dull reason: whatever attacker it is given, it can return the birthday search. Conversely, the heuristic gives $\Sigma_j$, which is not far from the birthday bound. Its uses thus lie between two forms of the conclusion.

To sketch this in more detail, take depth $1\le j\le 3$ with a history proof, and number the $j+1$ levels from the top. In the game $`\mathcal{G}_0`$ the attacker plays all wallets, provers and miners, outputs a chain and opens notes. The event $`\mathcal{E}_0`$ is that the chain passes and that the opened notes, distinct, mined and unspent, exceed its pool. The game $`\mathcal{G}_i`$ has deferred boxes at levels $1,\ldots,i$ and picks all lists of the chain and of their children, and $`\mathcal{E}_i`$ adds that the children owed pass. *Use $i$* is the heuristic for $`\mathcal{G}_{i-1}`$, $`\mathcal{E}_{i-1}`$, the world $`\mathsf{W}_i`$ of level $i$'s slice and all classical machines, with the following size in place of gates. We assume four things.

- **(A1)** The *size* of a machine is the number of calls by all parties to all hashes, real or ideal, on or off a slice, including those spent on finding it. Mining is free. Proving and checking one chain at all levels take at most $c_h$ calls, which is below $2^{62}$ at the load of Section 6. We take $c\gg c_h$, so that adding a few times $c_h$ to a size is one of the factors $1+o(1)$ that we drop.
- **(A2)** The circuit files are the tower's own. At each level they are fixed independently of $f$, and are admissible at $\varepsilon=2^{-132}$, or $2^{-140}$ for the history proof. The circuits force the tagged bytes of the lower modes, and there is one shape of history proof.
- **(A3)** On any passing children an honest prover outputs a passing string, with no abort, on real hashes and in each $`\mathsf{W}_i`$. No item, anchor, pool or opened note depends on an answer of Name or on the bytes of a posted proof.
- **(A4)** An exhibited machine of size $c$ finds a collision of BLAKE3, or of TurboSHAKE128, with probability at most $c^2p/2$ each, and a preimage of zero with probability at most $cp$. A birthday search of size $c$, on real code and off all slices, succeeds with probability at least $\mathsf{bd}(c)=1-\exp(-c^2p/2)$. It finds the openings of two notes with one commitment and different values, the lesser of which can be issued. We drop factors $1+o(1)$.

**Claim (strength of the heuristic; a sketch).** Let $\mathsf{Con}(c,P)$ say that nobody exhibits a machine of size $c$ that causes $`\mathcal{E}_0`$ on real hashes with probability above $P$. For each $c\gg c_h$, (a) the $j+1$ uses at size $c$ give $\mathsf{Con}(c,\Sigma_j(c)+2^{-200}c)$, and (b) $\mathsf{Con}(c,\mathsf{bd}(c))$ gives all $j+1$ uses at size $c$, including the top's.

*Proof sketch.* (a) Alternate the uses with Theorem 1 at $q=0$, or below $G$, the history proof included, with Theorem 5 of [the inner protocols](../short-proofs/tower-inner-protocols.md). The size counts every call that the theorem charges. At $q=0$, $\mathcal{B}$ makes the calls of $\mathcal{A}$ and reads its log, and the next game adds only the checks of the children owed, so by (A1) the size stays $c$. The last machine holds witnesses, so the last reduction and (A4) complete the sum.

(b) Let $\mathcal{A}$ have size $c$ and cause $`\mathcal{E}_{i-1}`$ on real hashes with probability $P$. Run it against simulated boxes. When it wins, it hands in passing children for every picked list. Prove these upward, from level $i-1$ to the top, with the real answers of Name, and mine the chain anew. By (A3) the new chain passes with the same items, pool and opened notes. So $`\mathcal{E}_0`$ holds, and $P\le\mathsf{bd}(c)$.

Now run the birthday search in $`\mathsf{W}_i`$, where the background answers it as the real cipher does. Issue the lesser note on a chain whose pool holds just its value, and open the greater. Everything that this chain must prove is true. Prove it by code below level $i$ and on the slice at level $i$, and hand children to the boxes above. This machine has size $c$ and wins with probability at least $\mathsf{bd}(c)\ge P$, as use $i$ asks. ∎

[The two bounds](../../code/recursion/short-proof-tower/level_bits.py) reach 1/2 at sizes only 1.48 bits apart at depth 2, and 1.64 bits at depth 3. At probability $2^{-20}$ the gaps are 7.50 and 8.09 bits. There, as for all $`c<2^{125}`$, we have $`\mathsf{bd}(c)<2^{-132}c`$, so the hypothesis of (b) asks more than one level's bound gives, and it fails if an attack attains the round error. With time charged, the gap at depth 3 and probability 1/2 is wider (Section 2 of [the end-to-end analysis](../systems/tower-design-end-to-end.md)). The sketch does not cover theft, hiding or quantum queries. Our quantum figures assume more, namely that the lower games are secure at the larger budgets that the reductions above them produce.

So the uses below the top are assumptions of nearly the strength of the conclusion. What the ladder proves beyond them is the step at the top, for attackers that treat $G$ as a random function. Lower down, the theorems check the parameters, by showing that no round, tag or layout loses more than its share when its hash is ideal.

### What the ladder does not carry

No interface returns children, so an event cannot read witnesses, and games must be worded in terms of public data and what honest parties hold. Liveness is lost, since these boxes let the adversary abort honest provers (Appendix A gives one that does not). Finality needs rates and further oracles, and privacy needs a hiding box at each level. Last, we have the ideal-cipher reading of Keccak-f only for supply integrity, where the wallets can be moved into $\mathcal{A}$. In other games, the inner states of honest sponge calls could be aimed at the slice.

## 6. Time

Theorem 1 lets $\mathcal{B}$ compute for free. But $\mathcal{B}$ is the attacker one level down, where any of its gates might go into queries. So we have to count what it spends on keeping the record, on playing the honest provers and verifiers, and on decoding.

A *machine* is a classical program that drives qubits. It has one budget of $t$ gates, all of which may be quantum: gates on one or two wires, Toffoli and Fredkin gates, and measurements. Its operations on classical data count as gates too. Its quantum RAM is a zeroed array, and a *swap gate* exchanges a register with the word at an address in superposition, at a cost of one gate per bit of address and word. Idle memory is free, and can be measured in place. A step of $\mathsf{W}$ XORs its answer into a register, at the *price* of $g$ gates.

### Storing the record

The stored record must depend only on its entries, and not on the order in which they came, or branches that ought to interfere will not. A sorted list does this exactly, in quadratic time, as in [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2021/280). For inputs of $\lambda$ bits and values of $\lambda'$ bits, we count $(22\lambda+2\lambda'+40)j$ gates for its $j$-th step without swap gates, so each level roughly squares the budget.

With quantum RAM we can use a hash table for up to $2^{\mu}$ entries, with $2^{\theta}$ times as many buckets. Each bucket holds up to $B$ entries, ordered by a *sort key* of $K$ bits (in this section $K$ is a number, not the mode). A step touches one bucket, and goes wrong only if that bucket is full or two sort keys agree. The parameters $\lambda_0$, $\theta'$ and $A$ describe the hash that chooses the bucket. Section 3 of [the supplement on recording](short-proof-tower-recording.md) counts the gates.

**Lemma 5 (recording table).** Let cells have inputs of $\lambda$ bits and values of $\lambda'$ bits, of which 256 fixed ones are the digest if there is one. Let $`2^{\mu-1}<Q\le 2^{\mu}`$. For positive integers $\lambda_0,\theta,\theta',A,K,B$ put

```math
\rho=2\zeta+2^{-\theta B}/B!+2^{-\theta-K},\qquad\zeta=2^{\mu-\lambda_0}+2^{-\theta'A}.
```

(a) A machine runs $Q$ forward steps on the record, and a last reading of $Z$ that sorts its entries by class and digest, within $3Q\sqrt{\rho}+2^{-Q/16}$ in norm. At the widths and parameters of the supplement a step takes at most

```math
s=s_h+B(4W+16K+20)+2^{\theta+2}+3W+s'
```

gates, where $W=\lambda+\lambda'+K+2$, $s'=2(\mu+\theta+\lambda)+16K+17\lambda'+64$, and $s_h$ pays for hashing. With one point per key this includes backward steps. After the reading, a name is looked up in under $2^{14.5}$ gates.

(b) A further index by key and output serves the look-ups of backward queries. One by class and digest serves those of walks, which count as steps. Each adds $3Q\sqrt{\rho}+6Q\sqrt{d}$ to the distance, with $d=Q/N$ for the first and $d=\eta$ for the second, and adds the gates counted in Lemma 5 of [graded towers](graded-proof-towers.md), at the same widths.

*Proof.* The hash needs large random tables, and they come free. A zero word is uniform in the Hadamard basis. We add it to a register by two-wire gates that are controlled in that basis, so we can treat the tables as filled and fixed. *Tabulation* adds up one table word for each chunk of its input, and is pairwise independent. Let $u(x)$ be the low $\lambda_0$ bits of $x$ plus a tabulation of the rest. With independent tables, tabulate $u(x)$ to the sort key and to addresses $h_1,\ldots,h_A$ of $\mu+\theta'$ bits. The bucket of $x$ is $\sum_jw_j[h_j(x)]$, where the tables $w_j$ hold words of $\mu+\theta$ bits.

*Steps.* Call $Z$ *fit*, with projector $\Gamma$, if each bucket holds at most $B$ points, with distinct sort keys. Then $\iota(Z)$ lists each bucket's entries in order, each as a 1, a bit for membership in $H$, the sort key, the input and the value. This is an injective function of $Z$ alone, and so an isometry. The circuit $V'$ for a step $V$ at $x$ swaps the bucket in, compares sort keys, rotates the entry of $x$ out, applies $V$ and runs backward. The comparisons do not see whether $x$ is present.

Let $\Lambda$ say that the bucket of $x$ holds $B$ other points, or one with the same sort key. It reads only other cells, so it commutes with $V$. Off $\Lambda$, the entry at $x$ does not affect fitness, and $V'\iota\Gamma=\iota\Gamma V$. So, for ideal states $\psi_i$ and the machine's states $`\psi'_i`$, step $i$ raises $\Vert\psi'-\iota\Gamma\psi\Vert$ by at most $2\Vert\Lambda\psi_i\Vert$, and $\Vert(1-\Gamma)\psi\Vert$ by at most $\Vert\Lambda\psi_i\Vert$.

*Overflow.* The ideal states ignore the tables, so it is enough that $\Pr[\Lambda]\le\rho$ for each $(x,Z)$. Call a point *pure* if some $h_j$ separates it from all the others. It shares $u$ with another with probability at most $2^{\mu-\lambda_0}$. Otherwise the $h_j$ fail independently, each with probability at most $2^{-\theta'}$. So it is impure with probability at most $\zeta$. A pure point owns a table word, so given the addresses its bucket is uniform and independent of all others. Now $\Lambda$ needs an impure $x$, or a pure $x$ whose bucket holds an impure point, $B$ pure points or a point with its sort key. These four cases have probability at most

```math
\zeta+2^{\mu}\zeta\,2^{-\mu-\theta}+\binom{2^{\mu}}{B}2^{-(\mu+\theta)B}+2^{\mu}\,2^{-\mu-\theta-K}\le\rho.
```

Take the $j$-th steps of all branches as a group. After $Q$ steps the two distances sum to at most $3Q\sqrt{\rho}$.

*The last reading.* Measure the first flag in each of the $`2^{\mu+\theta}<2^{\theta+1}Q`$ buckets in place, and then the class and digest of each entry. File a pointer to the entry in an array, at the first $\mu+20$ bits of its digest. If that address is taken, move both entries to a trie on the whole class and digest, with 20 bits per level. A look-up reads the array and at most one path of the trie, whatever $Z$ is. Filing is cheap if the trie is rarely needed.

Let $X(Z)$ be the number of entries with a digest, less the number of addresses that they fill, and let $\Pi_k$ project on $X\ge k$. For a step at $x$, let $L$ be the values whose address is filled in $Z'$, which have density at most $d=2^{-20}$. Then $X(Z)$ is $X(Z')+1$ on $L$ and $X(Z')$ off it. So by (N1) and (N2), $`\Vert\Pi_k\psi_{i+1}\Vert\le\Vert\Pi_k\psi_i\Vert+\sqrt{8d}\,\Vert\Pi_{k-1}\psi_i\Vert`$. At the end $\Pi_k$ has amplitude at most $\binom{Q}{k}(8d)^{k/2}\le(\mathrm{e}Q\sqrt{8d}/k)^k$, which is below $4^{-Q/32}$ for $k=\lceil Q/32\rceil$. The machine stops if the trie would take more than $Q/16$ entries.

*Gates.* The supplement builds the bucket update and the step at the cell from gates, and counts the hashing and the last reading by hand. Their sum is at most $s$ in every row of its table. The term $2^{\theta+2}$ pays for the buckets and the trie, and is due for all $Q$ steps even if fewer are made.

(b) The index has its own tables. We take the pair of $x$ out of it before $V$, and put the new pair in afterward. Let $L$ be the set of values that repeat the index word of another entry, which has density at most $d$. Compare with the run $`\psi_{i+1}=(1-L)V\psi_i`$, in place of the ideal one. It ignores the tables, repeats no word, and by (N1) and (N2) drifts by $\Vert LV(1-L)\Vert\le\sqrt{8d}$ per step. Let $\Lambda'$ be $\Lambda$ for the word in cell $x$, and let $\Gamma'$ be fitness of the other cells, which commutes with $V$. Off $\Lambda$ we have $\Gamma=\Gamma'(1-\Lambda')\le 1-L$, and removal and insertion are exact on $\Gamma$. The first distance above gains $\Vert\Gamma'\Lambda'\psi_i\Vert+\Vert\Gamma'\Lambda'V\psi_i\Vert\le 2\sqrt{\rho}+\sqrt{8d}$, the second gains $\sqrt{\rho}$, and $`2\sqrt{8}<6`$. A look-up errs only on $\Lambda'$ of its word. ∎

An attacker may be a *caller of the hash*, who sees only its output bits, or a *caller of the cipher*, who sees whole states and can go backward. For the first, cells hold only those bits. For the second, the table holds whole states and, in the lower modes, an index for inverses. The counts below take $\rho=2^{-146}$ and at most $2^{\mu+30}$ qubits, with $\mu$ from 66 to 68. They are [rounded up](../../code/recursion/short-proof-tower-recording/table_counts.py). Beside them is the size $g_0$ of a textbook circuit for the primitive, rounded down (Section 2 of [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md)).

| Level | $\lambda,\lambda'$ for the hash | $\log_2s$, hash | $\log_2s$, cipher | $\log_2g_0$ |
| --- | --- | --- | --- | --- |
| top or seal (BLAKE2b) | 1,024, 512 | 17.48 | 17.73 | 17.65 |
| batch (BLAKE3) | 774, 512 | 17.32 | 18.42 | 15.85 |
| wallet proof (Keccak-f) | 1,336, 1,344 | 18.00 | 19.10 | 17.22 |

### The reduction's gates

**Theorem 3 (time).** Take the mode $G$, or a layout as in Lemma 5 whose challenge cells have one point each. Let $\mathcal{A}$ have $t$ gates, and let the interfaces take $c$ calls and $t_1$ other gates and accept at most $n$ lists. The square-root bound of Theorem 1 holds with $q=t/g$, and with $`\sqrt{P_{\mathcal{B}}}`$ raised by the distances of Lemma 5 for the table and for each index used, at $Q=q+c$, for a machine $\mathcal{B}$ of at most

```math
\kappa t+sc+t_1+t_2
```

gates, where $t_2$ pays for walking and decoding each list once. For a caller of the hash, $`\kappa=\max(1+2^{\theta+2}/g,\,s/g)`$. For a caller of the cipher, $\kappa=(s+e)/g$, where $e\ge g$ is what $\mathcal{B}$ pays to evaluate $E^{\circ}$, and $s$ includes the index for inverses unless there is one point per key. Online, $s$ includes the index for walks and $Q$ includes their steps.

*Proof.* A branch of $\mathcal{A}$ has $j\le t/g$ steps, and we treat them all as queries. So Theorem 1 holds for an adversary $`\mathcal{B}_0`$ that keeps the record exactly. The machine $\mathcal{B}$ is $`\mathcal{B}_0`$ with the record kept as in Lemma 5, so the amplitude of an event differs between them by at most the lemma's distance.

*What $\mathcal{B}$ stores.* For a caller of the hash, all steps are forward and read only the output bits. These are a balanced function of the state, so we let $f$ take them as its values. In the mode $G$ a challenge cell is a bundle, but $\mathcal{B}$ stores its points as cells of their own. This changes nothing. Walks from root sets meet only nodes and blocks, so $`\mathcal{B}_0`$ measures no challenge cell, and reads one only by calling it. Before compression, every step is then diagonal in the values of these points. So they act as a uniform table fixed at the start, whichever way they are compressed. The last reading does measure them, but nothing follows that reads them, so this leaves the distribution of all else unchanged.

*Walks.* Online, $\mathcal{B}$ looks up each name in the index and measures the input found, or that there is none. These measurements are diagonal in $Z$, and together they measure $\omega(Z)$ and nothing more. In the deferred form it uses the last reading, and the look-ups are part of $t_2$. A class and digest that occur twice make $Z$ bad, and then the proof of Theorem 1 asks nothing of the walk.

*Gates.* $\mathcal{B}$ copies the other $t-jg$ gates of $\mathcal{A}$. It pays $s-2^{\theta+2}$ for each of the $j+c$ steps made, and $2^{\theta+2}$ for each of the $t/g+c$ steps that the table is sized for. Against a caller of the hash, the part that depends on $\mathcal{A}$ is linear in $j$, and equals $t(1+2^{\theta+2}/g)$ at $j=0$ and $ts/g$ at $j=t/g$. Against a caller of the cipher each query costs $e$ more, since its point may lie on and off $\mathcal{X}$ in superposition, and $j=t/g$ is the worst case because $e\ge g$. The interfaces, walks and decoding add $t_1+t_2$. ∎

The same count serves the deferred hiding box of Theorem 2, with $\delta_h$ in place of $\delta_0$ and $`P_{\mathrm{ab}}`$ under the root. Charge $c$ as in that theorem, and let $t_1$ count the simulator's gates, which are no more than those of $\mathsf{P}$. A planting is one step of the table, in place of a call of $\mathsf{P}$, and a call that the simulator skips costs only its $2^{\theta+2}$. For the last reading, count each drawn digest in the $X(Z)$ of Lemma 5's proof from the time it is drawn, when it is uniform. The machine omits the two tests of hop 4. On $H$ they only halt, and on $D$ leaving them out moves the state by at most $(2+\sqrt{2})m\sqrt{qp}$, for $m$ attempts. So that term is added once more. [It is below](../../code/recursion/short-proof-tower/scale_terms.py) $2^{-63}$ at $m=2^{31}$ and $q=2^{64}$.

The term $sc$ charges a whole step of the table for each classical call. Could calls be kept in a classical log, away from the quantum memory? Not entirely, if the simulator is also to extract.

**Proposition 3 (calls touch the memory).** Let a machine's whole state be an append-only classical log and a quantum memory, and let the log, the point called and fresh randomness decide whether a call touches the memory. Suppose that the machine is $\varepsilon_1$-indistinguishable from a random function on inputs of $\lambda>256$ bits. After one query on a uniform $x$ and $j$ calls at uniform points, let it return $x$ from the digest of the answer, except with probability $\varepsilon_2$. Then two more such calls leave the memory untouched with probability at most $4\sqrt{\varepsilon_1}+2\varepsilon_1+\varepsilon_2+2^{256-\lambda}$.

The proof is in Section 1 of [the supplement](short-proof-tower-recording.md). The proposition forces only one gate per two sequential calls, which outweighs $2^{65}$ priced queries only from $c=2^{83}$. Our $\mathcal{B}$ pays far more, $2^{97}$ gates at $c=2^{80}$, and the next level counts the gates of each step as at least one query. So with this $\mathcal{B}$ and with time charged, a level that stands above one with round error $2^{-132}$ can bear at most about $2^{65}$ calls. Whether another reduction comes nearer to $2^{83}$ is open.

### What depth costs

The price $g$ should be at most the least amortized cost of a call, which is not known. One pass of an in-place circuit takes under $0.84g_0$ for both BLAKEs and $1.37g_0$ for Keccak-f (Section 7 of [the supplement to graded towers](graded-proof-towers-proofs.md)). We try two guesses. The *first price* is $0.75g_0$ for both BLAKEs and $0.9g_0$ for Keccak-f. For both BLAKEs it is too high on sparse inputs: with 64 free input bits and 64 wanted output bits, [the textbook circuits shrink](../../code/shared/tower-ladder/sparse_inputs.py) to $0.72g_0$ for BLAKE2b, $0.67g_0$ for BLAKE3 and $0.91g_0$ for Keccak-f. The *low price* is $g_0/4$. A cheaper call is worse for the reduction, since $s$ stays the same. At the low price with $e=g$, a caller of the cipher has $\kappa\approx 5$, 25 and 16 at the three levels, about $2^{11}$ in all.

Going down the ladder, Theorem 3 gives each budget from the one above, and the bounds nest, with the constants of Appendix A for the lower modes. The last term is the collision bound $8q^3p/3$, which holds for a random function (K4c of [the oracle lemmas](../quantum-proofs/quantum-oracle-kit.md)) and which we assume for the real hashes. Bits now count the attacker's whole budget $t$, classical gates included, in Keccak calls at the chosen price.

The *idle bound* is what remains when the attacker spends next to nothing, and we evaluate it at $2^{30}$ calls. It is far from zero, because $\mathcal{B}$ does decades of honest work and the next level must count that work as an attack. [We compute](../../code/recursion/short-proof-tower/ladder_bits.py) the following for supply integrity with a history proof. The idle bounds are for callers of the cipher, and are rounded up.

| | Depth 1 | Depth 2 | Depth 3 |
| --- | --- | --- | --- |
| Low price: bits, callers of the hash | 64.3 | 62.4 | 58.8 |
| Low price: bits, callers of the cipher | 63.4 | 60.9 | 55.9 |
| Low price: idle bound | $2^{-7}$ | $2^{-5}$ | $2^{-3}$ |
| First price: bits, callers of the hash | 64.8 | 64.3 | 62.3 |
| First price: bits, callers of the cipher | 64.4 | 63.1 | 59.9 |
| First price: idle bound | $2^{-10}$ | $2^{-9}$ | $2^{-8}$ |

The low figures measure what the reduction loses, and are not attacks. At $g_0/8$ the bound is vacuous at depth 3 for callers of the cipher. Appendix B tabulates other prices and loads, and theft, where the bounds under load are much weaker.

The table rests on these assumptions.

- **Load.** The chain runs for 50 years ($2^{24.3}$ blocks) at 100 payments per second, with two items each. These $2^{38.2}$ items are proved once, and the same number caps the items of the picked lists at each level, including those that a batch holds and its top leaves out. Picked seals, tops and batches are taken to be as full as honest ones. We count that an item costs a level $2^{12.9}$ to $2^{23.5}$ calls and $2^{32.6}$ to $2^{42.7}$ gates, and that the upper levels cost up to $2^{25}$ calls and $2^{47.1}$ gates more per block (Section 4 of [the supplement](short-proof-tower-recording.md)). Mining and wallets' scanning are free, for $\mathcal{A}$ too.
- **One seal or top per block.** If two tops are made per block, the 55.9 falls to 55.6, with six to 52.8, and with seven that bound is vacuous. With 64 seals or tops, so are all the bounds at the low price for depths 2 and 3.
- **Two caps on checking,** which no rule enforces. First, all validators together check at most $2^{30}$ further seals or tops, at $2^{14.9}$ calls and $2^{35.1}$ or $2^{36.1}$ gates each. Second, they spend at most $2^{50}$ calls each on unmined batches and wallet proofs, at $2^{20.2}$ and $2^{22.2}$ gates per call. Suppose instead that $\mathcal{A}$ pays one gate for each bit of the opened columns and paths checked, and that validators reject any list longer than the ledger's limits on a block permit and any proof string below a fixed length, up to which proofs are padded (Section 4 of [the supplement](short-proof-tower-recording.md)). Callers of the cipher at the low price then keep 53.9, 53.8 and 49.4 bits under the first cap alone, and 53.9, 46.6 and 41.0 under neither. With no history proof, lifting both caps costs them 0, 14.2 and 14.8 bits.
- **Quantum RAM,** with $2^{100}$ idle qubits. Without swap gates the bits roughly halve at each level, even with no load (Appendix B). Under load that bound is vacuous.
- **Priced two-way calls.** We take $e=g$, so machines keep priced calls in both directions at every level. To evaluate the background by gates takes two passes if the direction of a call is known, and three if it is in superposition. Such circuits cost $1.66g_0$ to $4.16g_0$ (Section 7 of [the supplement to graded towers](graded-proof-towers-proofs.md)). [With them](../../code/recursion/graded-proof-towers-proofs/priced_ladder.py), callers of the cipher lose 0.5 to 2.0 bits at depths 2 and 3 with no history proof, and up to 3.9 bits with one.
- **Deferred boxes.** Online, with relayed items capped like mined ones, the cases with no history proof [lose](../../code/recursion/tower-step-theorem/step_table.py) up to 2.3 bits.
- **One event for both shapes** of wallet proof, as in Section 5. Charging both shapes' errors would cost the table under half a bit, and the cases with no history proof up to 0.6.
- **Decoding.** Under $G$ we take $t_2\le 2^8t$, since $\mathcal{A}$ paid for the columns under the session id of each list that the game did not make. The history proofs are charged $2^{40.9}$ gates per item, by a count of circuits, and the figures hold up to $2^{56}$. [Our extractor](../../code/sets/pruned-epoch-nonspend/child/decode_times.out) makes $2^{29.6}$ products in $\mathrm{GF}(2^{64})$ on a full proof, or $2^{40.7}$ gates per item as circuits. Its 11 seconds on one core are worth $2^{46.3}$ per item, at the rate in Section 8 of [graded towers](graded-proof-towers.md). At every level we assume that the decoder works within the gates charged (the assumption on the decoder in Appendix A of [the short tower's block proof](../short-proofs/short-tower-block.md)).
- **Bundled cells.** The history proof's challenge cells lie outside Theorem 3. Theorem 4 of [graded towers](graded-proof-towers.md), a sketch, takes them and the squeezed challenges of the other lower modes in, and the figures hold up to $s=2^{26}$ at that level.

### Graded errors

Each level faces a larger attacker than the one above it, so the lower levels should have smaller round errors. Keep $2^{-132}$ under $G$, and take $2^{-136}$ for the batch and for each shape of wallet proof. Take $2^{-160}$ for the history proof, whose field has 192 bits. These are the formats of [graded towers](graded-proof-towers.md), and Section 4 of [the supplement](short-proof-tower-recording.md) gives their loads. The wallet proof's table takes $\rho=2^{-152}$, and the history proof's takes $\mu=72$ and fewer than $2^{102}$ qubits.

With both shapes charged throughout, these errors move callers of the cipher at the low price from 60.8 to 63.9 bits at depth 2 and from 55.8 to 59.4 bits at depth 3. Their idle bounds are 8 and 6 bits lower. The figures also assume that the heuristic holds for the changed circuit files. In its Section 8, the page on graded towers works the idea out under another load. There, relay rules that consensus does not enforce replace most of the caps, and caps remain on mined headers and on honest work.

## 7. A fingerprint from the top's own challenge

A top's table of wire values has a slot for each item of its batches. The top may list only some of these items, in any order, so it has to tie its list to the slots. We use the product test for multisets, as in [Setty's Spartan](https://eprint.iacr.org/2019/550). Give each slot a bit that says whether it is listed. If three slots hold $x,y,z$ and have bits $1,0,1$, the table gives the polynomial $`(\alpha+x)\,\alpha\,(\alpha+z)`$. The list $(z,x)$, padded with one factor $\alpha$, gives the same. We compare the two at a random point, which is one of the top's own challenges and so is derived outside the circuit.

Below, an item has two words, which a second challenge $\beta$ combines, and $\mathrm{eq}$ is the multilinear extension of equality.

**Lemma 6 (fingerprint).** Let $\mathbb{F}=\mathrm{GF}(2^{128})$, and let $M$ be a power of two. Let the prefix before a uniform draw of $\alpha,\beta\in\mathbb{F}$ fix bits $`\mathsf{b}_j`$ and pairs $(u_j,w_j)\in\mathbb{F}^2$ for $`j<M`$, and a list of $M'\le M$ nonzero items $(u,w)$.

(a) Unless the list is the multiset of the nonzero $(u_j,w_j)$ with $`\mathsf{b}_j=1`$, the equation

```math
\prod_j\left(\alpha+\mathsf{b}_j(u_j+\beta w_j)\right)=\alpha^{M-M'}\prod_{\mathrm{list}}(\alpha+u+\beta w)
```

holds with probability at most $2^{-128}M$.

(b) An uncommitted product tree turns a false value of the left side into a false value of $`\sum_j\mathrm{eq}(\mathbf{z},j)\,\mathsf{b}_j(u_j+\beta w_j)`$ at a vector $\mathbf{z}$ of challenges, with error $2^{-127}$ per round.

*Proof.* (a) In $\mathbb{F}[\alpha,\beta]$ the forms $\alpha+u+\beta w$ are monic of degree 1 in $\alpha$, and so irreducible. Distinct items have distinct forms, and the zero item's is $\alpha$. By unique factorization, the two sides agree only if the multisets do. Otherwise their difference is nonzero of degree at most $M$, and the Schwartz–Zippel lemma applies.

(b) Run one sumcheck per layer, as [Thaler](https://eprint.iacr.org/2013/351) does for product trees. Following [Gruen](https://eprint.iacr.org/2024/108), send each round's polynomial without its factor of $\mathrm{eq}$, and take its value at the challenge, again without that factor, as the next claim. The polynomial is quadratic, so a false claim survives a round for at most two challenges. Section 2 of [the supplement](short-proof-tower-recording.md) writes out the rounds. ∎

Grinding brings these errors down to $\varepsilon$, with a union bound if the prefix allows several tables. The circuit must force each $`\mathsf{b}_j`$ to be a bit, or items could be scaled, and it must verify each batch on the same words. If two kinds of slot have an $\alpha$ each, we get two multisets and no matching between them.

## 8. What the figures rest on, and related work

### The round errors

The figures take the tower's formats to be admissible. [The inner protocols](../short-proofs/tower-inner-protocols.md) are shown sound for each fixed table, and correctness of the circuits rests on [a mechanical check](../systems/proof-tower-machine-checks.md), run as compiled code. To tie a table to the committed columns at error $2^{-132}$, we use our own results on Reed–Solomon codes. Wallet proofs need Theorems 1(b), 2 and 3 on [the polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md). The tops, the batch and the history proof fold their commitments in stages, 31 in all, and need Theorem 1 and Section 6 of [the page on folded openings](../short-proofs/folded-tower-openings.md). For 27 of the 31 stages, that page uses a form of Lemma 4 of [the page on multi-level proofs](../short-proofs/multilevel-reed-solomon-rows.md).

Published coding theorems give a much weaker guarantee for the same wallet proofs, 37 to 39 classical bits per round against 132. The test derives its multipliers from several pairs of challenges, and that count uses only one pair. An argument of ours that multiplies probabilities over the pairs gives 45 to 46 (Section 6 of the page on folded openings). Another gives 53 or 54, for an extractor that list-decodes (Appendix F of [the graded tower and the seal](../short-proofs/graded-tower-seal.md)).

### Small checks

[Exact computations on small instances](../../code/recursion/short-proof-tower/README.md) check steps of Lemmas 1 to 4 and of Theorem 1, including that the errors in each group are orthogonal.

### Lean

[Lean](../../lean/recursion/short-proof-tower/README.md) proves the classical core of each level, coding bounds included: an accepted proof rarely fails to *decode*, that is, to yield its children from the log of calls (`FTwoLanes.Fin`, `child_fin`). For seals and tops, $G$ is random and the theorem covers all circuit files at once. For batches and wallet proofs it fixes one set of files, takes the whole cipher or permutation ideal, and has a collision term $5c^2p/6$, with $2c\varepsilon$ for the wallet proofs' rounds. The history proof decodes on its slice, to one of at most 33 tables (`list33`), and that table is valid if eight on/off words of its statement are 0 or 1. In that order, the four bounds [give](../../code/recursion/short-proof-tower/level_bits.py) 128.43, 128.08, 128.03 and 128.49 bits of classical calls. Against quantum queries, `FinQ` gives 64.4 bits for a single top, accepted at the end of the run, with calls counted as queries. Its extractor reads the record of the compressed oracle, and `FinQ_real` states the bound for acceptance under a uniformly random function.

The theorems hold for circuit files that pass a mechanical check, `okBase`, which is their hypothesis (Appendix D of [the short tower's block proof](../short-proofs/short-tower-block.md)). That check says nothing about what the wallet proofs' circuits mean. The history proof has three checks of its own, of which two read no file and are proved. Our files pass all four in [a run](../../code/systems/proof-tower-machine-checks/test.out) of [the compiled checks](../systems/proof-tower-machine-checks.md), so a use of the theorems on those files also trusts Lean's compiler and runtime. Those files have no seal. For our file with the unmasked seal, `okBase` stays a hypothesis. The masked seal falls outside it, and Section 7 of [its page](masked-wallet-aggregation.md) has a check for the form treated there.

`FinYBase` concerns one program on the real hashes. Its bound on the probability of a passing block with an undecoded item is the sum of the first three bounds. The assumption is that each of the program's logs fails to decode no more often than the corresponding log of some ideal program with the same budget, where the budget counts the validators' calls too. Beyond that assumption, Lean supplies `wins`: a block of that kind makes one of the three logs fail. In contrast to the heuristic of Section 5, this is a knowledge assumption, and it does not hold for a program that replays proofs or hashes privately.

Lean's extractors come with no time bound. Its layouts lack some tag fields. They are tied to the real bytes by a mechanical check of the calls and, below the top, also by a reading of the circuits. Lean proves only that each item on a top's list occurs in some slot, leaving unproved the equality of multisets in Lemma 6, the matching of items and the absence of repeats. These theorems leave aside Lemmas 1 to 3 and 5, Lemma 4(b) with calls, this page's theorems and propositions, completeness and the validators' code. [The Lean for the history proof](../../lean/shared/tower-history/README.md) continues from here to the ledger, and Section 9 of [graded towers](graded-proof-towers.md) sets out what Lean has on hiding.

### Related work

The closest work is that of [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166). They prove adaptive straight-line extraction for one BCS proof, with error of order $q^2\varepsilon+q^3p$, by extraction queries that nearly commute with hash queries (their Theorems 6.10, 8.3 and 11.3). That is our case $c=0$, with no box. Their Lemma 5.9 pinches a query, and generalizes Theorem 3.1 of [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2021/280), whose Corollary 4.8 pays $n$ where our Lemma 3(b) pays $\sqrt{n}$. [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) have fact (F), and Lemma 4(b) at $c=0$ for a fixed statement. [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270) and [Rotem and Tessaro](https://eprint.iacr.org/2024/1724) extract at the end of a run. Classically, [Chiesa and Fenzi](https://eprint.iacr.org/2024/724) prove universal composability with a global oracle, whereas our oracle is local.

The classical walk goes back to the extractor of [Valiant](https://doi.org/10.1007/978-3-540-78524-8_1), as [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116) state it (their Section 3.1). Their hash inputs carry no positions, and their Theorem 7.1 has the term $3(c^2+1)p$, for $c$ calls of the prover, where Lemma 4(a) has $c^2p/2$.

Three other pages remove one level at a time. [The tower theorem](tower-theorem.md) and [its quantum form](../quantum-proofs/tower-quantum-theorem.md) do so for the registry design, whose levels are slices of one hash. Theorem 2 of [soundness through recursion](soundness-through-recursion.md) gives each level a hash of its own.

[Rosmanis](https://arxiv.org/abs/2202.11443) found the shape $c+q^2$ for search, and [Hamoudi, Liu and Sinha](https://eprint.iacr.org/2024/360) prove it with the history that we use. Their collision bound, of order $(c^2+cq^2+q^3)p$, is below our $\delta_1^2$, which has a term $qc^2p$. We do not know whether the terms for calls in Lemmas 2 and 3 are tight. Compared with counting calls as queries in those lemmas, these terms raise the limit at $q=2^{64}$ from $c=2^{82}$ to $2^{91}$, and the table of Section 6 does not need them.

Lemma 1 for an injection appears in the proof of Lemma 7 of [Zhandry](https://eprint.iacr.org/2021/288), and [Carolan and Poremba](https://eprint.iacr.org/2024/414) symmetrize a permutation as our proof does. Zhandry, and [Carolan, Poremba and Zhandry](https://eprint.iacr.org/2024/1727), simulate the inverse for a one-block sponge without state when its rate is at most its capacity, whereas our mode $K$ has 1,336 bits against 264. With state, [Alagic, Carolan, Majenz and Tokat](https://eprint.iacr.org/2025/731) prove the sponge quantum indifferentiable, and Theorem 1 of [our page on that question](../quantum-proofs/sponge-quantum-indifferentiability.md) has order $2^{-132}q^{3/2}$ at capacity 264 and any rate. [Unruh](https://eprint.iacr.org/2023/770), [Carolan](https://eprint.iacr.org/2025/1734) and [Kim](https://eprint.iacr.org/2026/2135) develop compressed oracles for whole permutations. [Luykx, Mennink and Neves](https://eprint.iacr.org/2016/827) analyze BLAKE2 on a weakly ideal cipher.

Hops 1 and 2 of Theorem 2 have the terms of [Grilo, Hövelmanns, Hülsing and Majenz](https://eprint.iacr.org/2020/1361) and of [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904), and [Unruh](https://eprint.iacr.org/2014/587) extracts beside simulated proofs. Tables that depend only on their contents, as in Lemma 5, serve the quantum walks of [Bernstein, Jeffery, Lange and Meurer](https://eprint.iacr.org/2013/199) and of [Bonnetain, Chailloux, Schrottenloher and Shen](https://eprint.iacr.org/2022/676).

On recursion, [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show that no succinct argument in the random-oracle model can handle circuits that call the oracle. [Bitansky, Canetti, Chiesa and Tromer](https://eprint.iacr.org/2012/095) extract level by level through a constant depth, because each level may enlarge the extractor by a polynomial. They recall that [Valiant](https://doi.org/10.1007/978-3-540-78524-8_1) handles long computations by a tree of proofs, given an extractor of linear size (their Remark 6.3). Given quantum RAM, Theorem 3 has that linear form, with the factor $\kappa$ and added terms for the honest work. [Chiesa, Ojha and Spooner](https://eprint.iacr.org/2019/1076) recurse by assuming extractors for the real hash. [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) analyze recursion when circuits may call the oracle, and draw from it one classical conjecture for hash-based recursion of any depth. [Drake, Khovratovich, Kudinov and Wagner](https://eprint.iacr.org/2025/055) aggregate signatures with the lower hash left as code. [Bartusek et al.](https://eprint.iacr.org/2019/997) and [Fenzi](https://eprint.iacr.org/2026/1838) give further cases in which Fiat–Shamir fails with a real hash.

## Appendix A. Lower modes, more calls and no aborts

Theorem 1 asks for a fully tagged layout. Beside $2^{64}$ quantum queries, its bound allows only about $2^{91}$ classical calls. And its box lets the adversary abort honest provers. We relax these three limits in turn. In this appendix the letters $a$, $k$, $m$ and $M$ take new meanings.

### Squeezed challenges

A round may need more challenge bits than one call returns. The mode $G$ repeats the call with $j=1,2,\ldots$, and we bundle these points into one cell. The modes $K$ and $H_2$ instead *squeeze*: they take the digest of the round's call and hash it again under other tags. Which points they read now depends on $f$, so we cannot bundle them in advance.

We can fix their values in advance, though. Draw the squeezes of all $2^{256}$ digests, and publish them as a table $\mathsf{Q}$. The whole challenge is then a function of one call's value. The danger is an unlucky table, which sends too many digests to bad challenges. But at $\varepsilon=2^{-132}$ we already allow for $2^{124}$ such digests per prefix, and a count that large is so tightly concentrated that we can afford a union over all prefixes.

**Lemma Q (squeezed challenges).** Let $\varepsilon\ge 2^{-210}$. Write the value of a challenge cell as $(u,r)$, where $u$ is the 256 bits that serve as its digest and $r$ is all other bits that are read. Let the challenge be $(u,r,\mathsf{Q}(u))$, where $\mathsf{Q}(u)$ lists the values of $f$ at points fixed by the round and by $u$. These points are disjoint for distinct $u$, and none of them lies in a challenge cell or has a class that a walk names.

Suppose that every set $\mathrm{Bad}$ lies in one of at most $2^b$ sets of challenges, fixed independently of $f$ and each of density at most $\varepsilon$, where $b\le 2^{218}\varepsilon$. Then, for all but a fraction $2^{-128}$ of the tables, the values $(u,r)$ whose challenge lies in any one of these sets have density at most $(1+2^{-18})\varepsilon$.

*Proof.* Fix a set, and let $X_u$ be the fraction of $r$ for which $(u,r,\mathsf{Q}(u))$ lies in it. The $X_u$ are independent and lie in $[0,1]$, and their means sum to at most $\mu=2^{256}\varepsilon$. By Chernoff's bound,

```math
\Pr\left[\sum_uX_u>(1+2^{-18})\mu\right]\le\exp(-2^{-36}\mu/3)=\exp\left(-\tfrac{4}{3}\,2^{218}\varepsilon\right).
```

The union over the sets costs a factor $\exp(b\ln 2)$, which leaves at most $`\exp(-0.64\cdot 2^{218}\varepsilon)<2^{-128}`$. ∎

This is Lemma 5 of [the one-proof design](../systems/one-proof-design.md), with a slice in place of an ideal cipher. We take one set for each prefix, written out with its round and its earlier challenges, so at $\varepsilon=2^{-132}$ the lemma allows prefixes of under $2^{86}$ bits.

To use it in Theorem 1, put the squeeze points last in the order of $\mathcal{X}$ and treat the table as part of the background. The background is then no longer a family of permutations, but Lemmas 2 to 4 and Theorem 1 use only that it is fixed. The other cells are still uniform. So $\varepsilon$ grows by the factor $1+2^{-18}$, and the unlucky tables add $2^{-128}$ under the root. $\mathcal{B}$ simulates the table by a record of its own, which costs a second $\delta_0$, or a second $c\nu$ at $q=0$.

### The lower modes, as a sketch

With the squeezes set aside, $K$ and $H_2$ have layouts of the kind defined in Appendix A of [the one-proof design](../systems/one-proof-design.md). Their circuit files come from a finite menu that is fixed independently of $f$, so no walk has to find them. In $K$ we make the calls for the menu's circuit digests first. The keys of $H_2$ are computed by background code, and tested to be distinct. Such fixed values are *targets*, and $L_1$ also holds every value whose digest is a target. There are too few targets to move the figures below.

Two constants measure how far a layout falls short of rules (T1) to (T3). Let an old entry contribute at most $k$ digests to $L_1$, and let the walks from a root set name a class at most $m$ times. We run the arguments of Sections 3 and 4 with

```math
\eta=kQp,\qquad v=mnp.
```

At $q=0$, with at most $c_2$ of the calls on challenge cells, the probability that the record is ever bad in $\mathsf{W}$ is then at most

```math
c_2\varepsilon+kc^2p/2+c\nu.
```

Full tags give $k=m=1$, as in $G$, or in $K$ with one shape of wallet proof. The batch's transcript steps are unnumbered, except that the call which ends a round holds the round's number. And only the first block of a column holds the column's index, so one class is named once per column. For the batch we take $k=3$ and $m=2^{27}$. Following the one-proof design, we also add $Mp$ to its $\varepsilon$, where $M$ bounds the positions on a walk. Circuit files with at most $2^{30}$ columns and words have $M\le 2^{35}$. At $q=0$, Lemma 4(d) of that page uses the rounds' numbers to count pairs of calls more closely, and replaces $k=3$ by $3/2$.

At $\varepsilon=2^{-132}$, [we compute](../../code/recursion/tower-step-theorem/step_bounds.py) $\log_2$ of the number of classical calls at which the bound reaches 1, $1/2$ and $2^{-20}$.

| Mode | Collision term | Bound 1 | Bound $1/2$ | Bound $2^{-20}$ |
| --- | --- | --- | --- | --- |
| $G$, or $K$ with one shape | $c^2p/2$ | 128.4 | 127.9 | 111.9 |
| $H_2$ | $3c^2p/4$ | 128.1 | 127.6 | 111.9 |

For quantum queries beside $2^{80}$ classical calls, the three figures are 64.9, 64.4 and 54.9 in both rows.

A second shape of wallet proof costs nothing if a 4-bit field of the tag tells the shapes apart. Without that field, this argument treats each shape separately. That doubles $\varepsilon$, $\eta$ and the collision term, and leaves 127.9 bits of classical calls. The proofs cited at the end of Section 3 avoid both this loss and the batch's.

### More classical calls

The limit on calls comes from pinching them on $L_1$, which costs about $\sqrt{qc^2p}$. Lemmas 3 and 4(b) in Appendix A of [the one-proof design](../systems/one-proof-design.md) pinch only the queries on that set. They let calls disturb the record, and bound directly the amplitude with which calls create collisions and bad challenges. Those lemmas are stated for an ideal cipher, and they carry over to a slice.

**Lemma 7 (database, with more calls).** Let the layout be tagged in the sense of that page, with at most $M$ positions on a walk, and let $cqp\le 1/64$. Its Lemmas 3 and 4(b) then hold for a $(q,c)$-run in $\mathsf{W}$, and their bound can stand in for our $\Phi$. Read its $T$, $C$ and $p'$ as our $q$, $c$ and $p$, and its distance $D_0+D_1$ as our $\delta_0$. Its own $q$, the density of $L_1$, is our $\eta=kQp$, raised by $p$ for each target. Its own $\eta$, which counts plantings, is 0, and its $\varepsilon$ is ours plus $Mp$. Its $\lambda$, which depends on a free threshold $\theta\ge1$, must be below 1.

In the mode $G$, put $\xi_z=0$ whenever the walk from $z$ names a class twice, which loses nothing since the verifier's own chain has no such walk. The lemmas then hold with $k=1$, with their constants $F$ and $m_f$ equal to 1, with no targets, and with $\sqrt{cqp}$ in place of their term for columns, $\sqrt{3m\ell CTp'}$. So there $\lambda=\sqrt{2M'c(c/\theta+q)p}+\sqrt{cqp}$, with $M'=\min(q+1,M)$.

*Proof.* Those proofs use four facts about the run. The first two are the bounds on a single cell and $(\ast)$, which we have from Section 2. The third is its distance from valid states, which for the look-up run is $\delta_0$. The fourth is that backward steps commute with cleanness, with each $\xi_z$ and with the set of entries that the walk from $z$ finds. In the look-up run they do, since they are diagonal in $Z$, apart from the forward call with which a backward call ends. So do the halts and measurements of a plain run.

For $G$, a cell whose walk in $H$ names a class twice has $\xi_z=0$ in every clean record that extends $H$, so we do not count it as a head. The others have one open name of a class at most, and the tags fix how an entry is read. A block's class fixes its tree, column and level, so it is named at one position, like a node. We therefore treat blocks as nodes, and keep incomplete columns in the support of $\xi_z$, which still fixes the prefix. Step 5 of that proof then has only its case for nodes, which gives $\sqrt{cqp}$. ∎

In Theorem 1 we may therefore take for $\Phi'$ the smaller of this bound and that of our Lemma 4(b), each with the distance from valid states raised by $2\delta_2+2\sqrt{v}$.

At $\varepsilon=2^{-132}$, [we compute](../../code/recursion/tower-step-theorem/step_bounds.py) that in the mode $G$ the bound on a bad record now keeps 64.9 bits of quantum queries up to $c=2^{104}$, and 64.0 bits at $c=2^{120}$. Granting the sketch above, $K$ with one shape has the same figures, and $H_2$, with the one-proof design's constants, has 64.9 and 63.6. At all these figures the best $\theta$ leaves $\lambda$ below $2^{-8}$. The loss at $c=2^{120}$ comes from pinching the queries on $L_1$, at about $3.5q\sqrt{\eta}$, which also raises the factor on the main term. These figures are for deferred boxes. Extracting online costs more beside so many calls. At $n=2^{40}$, $q=2^{64}$ and $c=2^{104}$, the amplitude $2\delta_2$ is about $2^{-21.5}$, against $2^{-33.5}$ at $c=2^{80}$. For $H_2$, the factor $m$ raises these to about $2^{-8}$ and $2^{-20}$, and at $c=2^{120}$ to about 1.

These figures leave time free. The $\mathcal{B}$ of Theorem 3 pays at least $2^{17.3}$ gates for each call, and whatever lies below counts those gates as priced queries. Even the collision bound $8q^3p/3$ at the foot of the ladder then [reaches 1](../../code/recursion/short-proof-tower/scale_terms.py) before $c=2^{84}$ at the textbook price, and sooner at a lower one. So with this $\mathcal{B}$ the lemma does not help once time is charged, and the quantum tables of Section 6 and Appendix B do not use it. As stated it also allows no plantings, so it does not cover the masked formats of Theorem 2, where the limit of about $2^{91}$ calls remains.

### A box without aborts

Against $\mathcal{F}$ the adversary can abort every honest proof, so no statement about liveness survives the step. Let $\mathcal{F}^{+}$ be the same box, except that on passing children the adversary must supply a string.

A real prover can fail, on an unlucky challenge or when its search for a nonce runs out. If it is deterministic, an attacker who influences its list can search for one on which it fails. So we let $\mathsf{P}$ make up to $a$ attempts, each under fresh randomness, and ask two things.

- **(Rb)** On passing children, an attempt fails with probability at most $\mathsf{ab}$ if its challenge cells take fresh uniform values.
- An attempt's challenge cells all lie on one chain of at most $2^{13}$ cells, or *links*, where the nonces tried in one round count as a single link. The first link holds 256 uniform bits, which the game draws afresh for this attempt and on which nothing before it depends. Each later link holds the digest of the one before, which shares no bit with the grinding bits beside it, as in our formats. The fresh bits may be the salt of the session id, or come from masks or unused words of the table.

**Corollary 1 (no aborts).** Let $\mathsf{P}$ and the randomness that the game gives to Make meet both conditions, and let the game use Make at most $n_m$ times. Suppose that the links of a chain have distinct classes, as in $G$. Then Theorem 1 holds for $\mathcal{F}^{+}$, with

```math
h=n_m\left(\mathsf{ab}^{\,a}+2^{13}acp\right)\qquad\text{and}\qquad d=2^{6.5}an_m\sqrt{qp}
```

added under the root and outside it, respectively. At $q=0$ the loss grows by $h$.

*Proof.* The adversary $\mathcal{B}$ of Theorem 1 plays against $\mathcal{F}^{+}$ as before until $\mathsf{P}$ aborts, and then answers arbitrarily. So it is enough to show that in a plain run an abort has amplitude at most $d+\sqrt{h}$.

Modify the run just before each link is first called. Halt if $H$ already holds a cell of the link, and discard the part of the state in which $D$ does. Every link now takes fresh uniform values, so by (Rb) a Make aborts with weight at most $`\mathsf{ab}^{\,a}`$. The first link holds 256 fresh bits, and a later one the digest of a fresh value. So an older entry meets a link, with all its nonces, with probability at most $p$. The halts thus weigh at most $2^{13}cp$ per attempt, and aborts and halts together weigh at most $h$.

Take errors on the modified run. Each of the at most $q$ entries of $D$ can meet only the link of its own class. So the parts discarded along one chain weigh at most $qp$ together, and by Cauchy–Schwarz their norms sum to at most $2^{6.5}\sqrt{qp}$. There are at most $an_m$ chains. ∎

If links may share a class, as in $H_2$, each discarded part can weigh $qp$, and $2^{13}$ replaces $2^{6.5}$. The same two terms remove aborts from the deferred box. For a masked format that meets both conditions, the $`P_{\mathrm{ab}}`$ of Theorem 2 is at most $(d+\sqrt{h})^2$, since $\delta_0=0$ in the mode $G$. Bits that come from masks must first be made fresh. For masks as in (Z1) that is hop 1 of Theorem 2 on its first two layers, which adds $4an_m\sqrt{qp}$ to $d$ and $2an_mcp$ to $h$, for the at most $an_m$ attempts. A seed derived by a PRF adds its advantage, over all makers' keys.

As in Theorem 1, $c$ counts the most calls on any branch, so it charges each Make for $a$ attempts that run to the cap. For scale, [the masked seal](masked-wallet-aggregation.md) has $`\mathsf{ab}<2^{-32.4}`$ and $a=4$ (its Proposition 6). At $n_m=2^{31}$, $q=2^{64}$ and $c=2^{80}$ [these give](../../code/recursion/short-proof-tower/scale_terms.py) $`h<2^{-98}`$ and $`d<2^{-56}`$. With a single attempt, the bound on $h$ would be about $2^{-1.4}$.

Lemma 10 of [the supplement to graded towers](graded-proof-towers-proofs.md) removes aborts by another argument, with no term in $q$, for attempts of at most $2^{33}$ calls whose challenges grow from raw fresh randomness. Classically, [Chiesa and Fenzi](https://eprint.iacr.org/2024/724) bound the chance that an adversary makes an honest BCS proof fail, also by showing that salts make the prover's calls unpredictable (their Lemmas 5.9 and 9.5). Their interactive proof is perfectly complete, and their adversary programs the oracle.

## Appendix B. Other prices and loads, theft, and smaller errors

Sections 5 and 6 count the tower's bits for supply integrity. Here we see how those bits move with the price of a hash and with the ledger's load. Then we turn to theft, and to what it would take to pass 65 bits against a quantum attacker.

### Classical calls

With no history proof, [we compute](../../code/recursion/tower-step-theorem/step_bounds.py) $\log_2$ of the number of classical calls at which the sum of the losses reaches three values. The batch is charged the $3c^2p/4$ of Appendix A, which is why depth 3 has 127.3 bits where Section 5, with $c^2p/2$, has 127.4.

| Bound | Depth 1 | Depth 2 | Depth 3 |
| --- | --- | --- | --- |
| 1 | 127.9 | 127.6 | 127.3 |
| $1/2$ | 127.4 | 127.1 | 126.7 |
| $2^{-20}$ | 111.9 | 110.9 | 110.4 |

Near 1 the collision terms dominate. At $2^{-20}$ the round errors do, and depth $j$ costs $\log_2j$ bits.

### Price and load

The rest of this appendix concerns quantum attackers, unless it says otherwise. Its figures are [estimates](../../code/recursion/tower-step-theorem/step_table.py), which rest on Theorem 3, on its sketched form for the lower modes and, unless a row changes one, on the assumptions listed in Section 6. These include 100 payments per second for 50 years, and the two caps on checking that no rule enforces. The cap of $2^{50}$ calls on unmined wallet proofs allows all validators together about 1,000 checks per second. In the next three tables, the lowest level's record takes $\rho=2^{-170}$.

An entry such as "63.0, 62.5 (−10)" gives the bits for callers of the hash and then for callers of the cipher. The number in parentheses is $\log_2$ of the idle bound of Section 6, for callers of the cipher, rounded up. So in this example the bound is already about $2^{-10}$ at $2^{30}$ calls.

| Case | Price | Depth 1 | Depth 2 | Depth 3 |
| --- | --- | --- | --- | --- |
| No history proof | $g_0/4$ | 64.9, 64.9 (−48) | 63.0, 62.5 (−10) | 59.5, 57.8 (−7) |
| | $g_0/2$ | 64.9, 64.9 (−48) | 64.0, 63.2 (−12) | 61.5, 59.5 (−9) |
| | $g_0$ | 64.9, 64.9 (−48) | 64.6, 63.8 (−14) | 62.9, 61.0 (−12) |
| History proof | $g_0/4$ | 64.3, 63.4 (−7) | 62.4, 60.9 (−5) | 58.8, 55.9 (−3) |
| | $g_0$ | 64.9, 64.6 (−11) | 64.6, 63.5 (−10) | 62.9, 60.7 (−9) |

The row with 55.9 is repeated from Section 6. The textbook price $g_0$ lies above the least cost of both BLAKEs, so it is more than the heuristic allows, and every figure at that price is only an optimistic end.

With no history proof, the bits at depth 1 do not feel the price, since all that lies below the reduction is a collision bound with room to spare. At depth 3, each halving of the price in those rows costs 1.4 to 2.0 bits.

The next table changes one assumption at a time, at the textbook price and with no history proof. Its online row caps relayed items like mined ones.

| Change | Depth 1 | Depth 2 | Depth 3 |
| --- | --- | --- | --- |
| 1 payment per second | 64.9, 64.9 (−61) | 64.6, 63.8 (−24) | 63.0, 61.0 (−18) |
| 100 per second (no change) | 64.9, 64.9 (−48) | 64.6, 63.8 (−14) | 62.9, 61.0 (−12) |
| 300 per second | 64.9, 64.9 (−45) | 64.6, 63.8 (−11) | 62.9, 61.0 (−9) |
| 50,000 per second | 64.9, 64.9 (−30) | vacuous | vacuous |
| Round errors of $2^{-136}$ | 66.9, 66.9 (−48) | 66.6, 65.8 (−18) | 64.9, 63.0 (−16) |
| Online boxes at the upper levels | | 63.9, 63.3 (−14) | 61.2, 59.9 (−11) |
| $2^{\mu+17}$ qubits, not $2^{\mu+30}$, at the upper levels | | 63.7, 63.0 (−14) | 60.8, 58.7 (−10) |

Load hardly moves the bits until the bound is close to vacuous. It shows instead in the idle bound, which grows roughly as the square of the work that $\mathcal{B}$ does for the ledger.

Without quantum RAM, the record is the sorted list of Section 6. At the textbook price, with no load and no history proof, depths 1, 2 and 3 then keep 43, 23 and 13 bits. If the lowest level alone has quantum RAM, they keep 64.9, 34 and 18.

### Masking lightens the load

Most of the load is proving and decoding, and we can take both off $\mathcal{B}$.

Against the hiding box of Theorem 2, $\mathcal{B}$ simulates a masked seal or top instead of proving it. For a seal [we count](../../code/recursion/short-proof-tower-recording/loads.py) $2^{14.8}$ Keccak calls' worth of arithmetic per payment, against $2^{20.2}$ for proving. If batches are never published, $\mathcal{B}$ need not make them at all.

For decoding, let $\mathsf{Chk}$ take the undecoded columns and decode them itself. This only moves the work into the game, where we do not charge it, so the heuristic is now assumed for a different game. An attack of $t$ gates on the new game gives one of $t+t_2$ gates on the old.

The table simulates the block proof and moves the decoders of the upper levels. At depth 3 it also assumes that batches are never published, so that validators check none. The rows with a history proof also move the lower levels' decoders, and simulate the wallet proofs, as sketched in Theorem 3 of [graded towers](graded-proof-towers.md).

The masked rows, here and under theft, charge neither $\delta_h$ nor $`P_{\mathrm{ab}}`$. They also count the simulator's calls throughout. That is right for the size and gates of $\mathcal{B}$'s table, but in $\delta_h$ and $\Phi$ Theorem 2 charges the most calls that $\mathsf{P}$ can make. All this is harmless if provers rarely give up. Take four attempts for a block proof, with the rate of failure and the cap on calls of [the masked seal](masked-wallet-aggregation.md) (its Section 6), and one such proof for every $2^{13.9}$ items. Take six for a wallet proof, with the rate and the cap in Section 5 of graded towers. Then [the simulated levels have](../../code/recursion/tower-step-theorem/step_table.py) $`\delta_h<2^{-40}`$ and $`P_{\mathrm{ab}}<2^{-66}`$ in every row, apart from the collision term that the wallet proofs' sketch adds, and no entry moves.

With a single attempt at those rates, every row that simulates wallet proofs would be vacuous, and a seal's $`P_{\mathrm{ab}}`$ would be bounded only by $2^{-8}$ over the $2^{24.3}$ blocks. Batches and history proofs that are never shown add their own $`P_{\mathrm{ab}}`$, which the rows leave out too. Section 3 of [the page on completeness](../systems/honest-prover-completeness.md) lists each prover's rate.

The rows time the hiding box by the remark after Theorem 3, in which $\mathcal{B}$ omits the tests of hop 4. For wallet proofs the first test has four times the weight that it has under $G$, so the omission costs $(4+\sqrt{2})m\sqrt{qp}$. Both terms are below $\delta_h$, and the check above covers them by charging $\delta_h$ twice.

| Case, masked | Price | Depth 2 | Depth 3 |
| --- | --- | --- | --- |
| No history proof | $g_0/4$ | 63.1, 62.5 (−19) | 59.6, 57.9 (−14) |
| | $g_0$ | 64.6, 63.8 (−23) | 63.0, 61.0 (−21) |
| The same, at 50,000 payments per second | $g_0/4$ | 61.8, 61.1 (−1) | 56.1, vacuous |
| | $g_0$ | 64.4, 63.6 (−5) | 62.9, 60.7 (−5) |
| History proof | $g_0/4$ | 62.5, 61.1 (−14) | 59.0, 56.4 (−10) |
| | $g_0$ | 64.6, 63.5 (−19) | 62.9, 60.7 (−18) |

The idle bound falls by 7 to 9 bits. At 50,000 payments per second, where every bound at these depths was vacuous, only one still is.

Masking also bears on the heuristic. Take an event with only honest aggregators, as in Proposition 2, and an attacker that uses both $G$ and $K$ as black boxes. We cannot reroute its calls of $K$ while $\mathcal{B}$ runs the real aggregator, whose circuit would reject wallet proofs made under the random function. But against the hiding box, $\mathcal{B}$'s own code reads no wallet proof. So we expect the rerouting of Section 5 to serve for $K$ as well as for $G$.

### Theft

For theft, the ladder ends in a collision, a preimage of zero or a forgery against [our stateless signer](../signing/stateless-hash-signer.md). Theorem B of that page bounds forgery when the signer's hashes are random functions. For $2^{30}$ keys with $2^{64}$ signatures each, it has the form of a search with error about $2^{-127}$. But the wallet proof's circuit computes the signer's hash, BLAKE3, so applying that bound at the foot of the ladder is a further assumption (Section 5). The signer's page makes it for classical machines, and here we make it for quantum ones too.

In classical calls, theft is close to supply integrity. Take a history proof, the constants of Appendix A with both shapes charged, and collision terms for BLAKE3, TurboSHAKE128 and SHA-256. The generic $cp$ for a preimage of zero is too small to matter. [We compute](../../code/recursion/tower-step-theorem/step_bounds.py) 126.3, 126.2 and 126.2 bits at depths 1, 2 and 3. The end-to-end analysis needs fewer terms, and reaches 126.4 at depth 3.

Against a quantum attacker the signer is badly placed. It has the largest error on the ladder, and it sits at the foot, where the attacker has grown the most.

The table uses the tower design's loads, with the signer in place of the history proof's level. Unlike Section 6, it charges nothing for decoding. For theft, the game need pick only the few lists that lead to the offending spend's witnesses, and not those of the whole chain (Lemma 7 of [the end-to-end analysis](../systems/tower-design-end-to-end.md)). With no honest load, $\mathcal{B}$ still checks the attacker's proofs, up to the two caps. The masked rows are masked at every level, and their batches are never published.

| Honest load | Price | Depth 1 | Depth 2 | Depth 3 |
| --- | --- | --- | --- | --- |
| None | $g_0/4$ | 58.2, 57.0 (−7) | 56.4, 54.6 (−7) | 52.6, 48.4 (−1) |
| | $g_0$ | 60.3, 58.8 (−11) | 60.2, 57.8 (−11) | 58.8, 55.0 (−8) |
| 100 per second | $g_0/4$ | vacuous | vacuous | vacuous |
| | $g_0$ | 58.5, 55.1 (−0.2) | 57.3, vacuous | 54.4, vacuous |
| 100 per second, masked | $g_0/4$ | 58.0, 56.5 (−3) | 55.9, 53.3 (−1) | 52.0, vacuous |
| | $g_0$ | 60.2, 58.7 (−7) | 60.2, 57.7 (−6) | 58.7, 54.8 (−6) |

So under load the quantum bound on theft is vacuous or nearly so unless every level is masked, and at depth 3 it then holds against callers of the cipher only at the textbook price. Even the last row becomes vacuous for them if the cap on unmined wallet proofs rises from $2^{50}$ calls to $2^{56}$. Graded errors would help here as they do in Section 6. With a signer's error of $2^{-140}$, theft at 100 payments per second has at least the bits of supply integrity with a history proof, at both $g_0/4$ and $g_0$. Our bound for this signer cannot reach that error, since the $\varepsilon_2$ of Theorem B is at least $2^{1-n}=2^{-127}$ for its hash values of $n=128$ bits. [The wider signer](../signing/recursive-hash-signer.md) has about $2^{-152}$ (its Theorem B′), with signatures of 29 kB in place of 17. The comparison keeps the loads unchanged, although the wallet proof would then check a larger signature.

### Smaller round errors

Even $2^{65}$ calls is not a large budget when it has to cover the attacker's classical work too. That ceiling is set by the round error. Since $q$ queries contribute about $2q\sqrt{\varepsilon}$ to the amplitude, each halving of $\varepsilon$ buys half a bit, until collisions take over and the digests have to grow.

**Proposition 4 (smaller round errors; a sketch).** Take supply integrity at depth 2, with no history proof and no load, against callers of the cipher. Make the other assumptions of Section 6, with as much quantum RAM as the tables need. Suppose that both levels have admissible formats with the round error in a row below, and that both modes and the ledger's hash have digests of that row's width. Grant the heuristic of Section 5 for these formats too. Then the bound reaches 1 at about the following budgets, counted in priced calls of $G$.

| Round error | Digest | Budget at the low price | Budget at the first price |
| --- | --- | --- | --- |
| $2^{-140}$ | 32 bytes | $2^{65}$ | $2^{67}$ |
| $2^{-170}$ | 32 bytes | $2^{75}$ | $2^{78}$ |
| $2^{-180}$ | 36 bytes | $2^{85}$ | $2^{87}$ |
| $2^{-196}$ | 50 bytes | $2^{93}$ | $2^{95}$ |

*Proof sketch.* [Recording tables](../../code/recursion/short-proof-tower/wide_tables.py) large enough for the last row take up to $2^{128}$ qubits, with $s\approx 1.6g_0$ under $G$ and $s\approx 6g_0$ under $K$. By Theorem 3, each level multiplies the budget by $1+s/g$. Set $p$ by the digest's width, and take $\nu=2^{-8}p$ for $K$. Now add the two levels' losses to the collision bound at the foot, and [solve for the budget](../../code/recursion/tower-step-theorem/step_table.py). ∎

The second row is held down by collisions of the ledger's hash, and the others mainly by the round error. The proposition says nothing about how large such proofs would be. From the second row on, a round whose challenges lie in $\mathrm{GF}(2^{128})$ would need 42 or more grinding bits, so the formats need a larger field.

The last two rows also need [other modes](../../code/recursion/short-proof-tower/scale_terms.py). To have $\nu=2^{-8}p$, the mode $K$ must fix 296 or 408 input bits in place of 264, which leaves 163 or 149 bytes of a call free. In $G$, two 50-byte digests and the tag leave 20 of the 128 bytes, too few for a 256-bit salt in the session id. Lemma Q must be read at the row's width. With $u$ of 256 bits it would allow prefixes of only $2^{38}$ and $2^{22}$ bits. With $u$ as wide as the row's digest, the same proof allows $2^{70}$ and $2^{166}$.

Every row prices the ledger's hash as a BLAKE3 call. Standard BLAKE3 chains through 32-byte values, so 36-byte digests need another mode, which carries all 36 bytes from call to call. If the ledger's hash keeps 32 bytes, the last two rows [fall](../../code/recursion/tower-step-theorem/step_table.py) to the budgets of the second. With 50-byte digests, moreover, the relation would hash with the code of $K$ itself, so the wallet proof's circuit would compute its own hash. Those calls would need tags of their own, to keep them off the slice (Section 5).
