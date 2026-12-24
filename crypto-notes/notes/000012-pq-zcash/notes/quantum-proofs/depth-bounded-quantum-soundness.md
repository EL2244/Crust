# Quantum soundness against depth-bounded attackers

In our hash-based designs, modeled on [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, supply integrity (that no value is created) rests on a proof compiled with Merkle trees and Fiat–Shamir. Suppose that in each round of this proof, a random challenge rescues a cheating prover with probability at most $\varepsilon$, the *round error*. A quantum attacker can hunt for such a challenge with Grover's algorithm, and the usual bound for $T$ hash queries and $\sigma$-bit digests is $O(T^2\varepsilon+T^32^{-\sigma})$. To cover $2^{128}$ queries it needs a round error below $2^{-256}$, which makes proofs large.

But Grover's algorithm gets its full speedup only from queries made one after another, and even at one query per nanosecond a century holds fewer than $2^{62}$. An attacker with $2^{128}$ queries has to make them side by side, in *batches*. The number $D$ of batches is its *depth*. If $k$ machines each run Grover's algorithm for $D$ queries, so that $T=kD$, each succeeds with probability of order $D^2\varepsilon$. Together they get $DT\varepsilon$, far less than $T^2\varepsilon$. Can a cheating prover do better, given that it has Merkle trees to play with as well as challenges?

We show that it cannot, up to a constant and terms that longer digests make small. Take a proof that is verified outside any circuit, model its hash as a quantum random oracle, and tag each hash input with its *position*, the node of the prover's Merkle trees or transcript at which it sits. Put $p=2^{-\sigma}$, and let $Tp\le 2^{-20}$. By Theorem 1, the probability that some accepted proof fails to yield a witness is at most

```math
\left(\sqrt{6DT\varepsilon}+\sqrt{cDT^2p}\right)^2+2Tp,
```

where $c$ is about $6N$ for trees of ordinary height, and $N$ is the number of positions, opened or not. To stay below 1 at $2^{128}$ queries within a century, this asks for a round error of $2^{-193}$ instead of $2^{-259}$. We compute that the *block proof*, which covers all the payments in a block, shrinks from 236 kB to 140 kB. Theorems 1 and 2 are proved in Lean.

## The idea

Take the smallest case. The prover's message is two symbols, each hashed to a digest, and the challenge is the hash of the two digests. Call the place where a digest goes a *slot*.

A cheating prover has three hopes. It can try messages until the challenge is lucky. It can find two symbols with one digest, and choose between them after seeing the challenge. Or it can put an arbitrary value in a slot, see the challenge, and only then look for a convenient symbol with that digest. The first two are search and collision finding, whose parallel costs are well understood. The third changes the message under a challenge that has already been drawn, and in a tall tree it takes most of our work.

We watch the attacker through a *compressed oracle*, a quantum version of the table of queries made so far. The message behind a challenge can be read out of this table by following digests down the tree. Each batch moves a little amplitude into tables that allow cheating. These amplitudes add up over the batches, and the square of the sum bounds the probability of success.

Everything depends on how the amplitude grows with the *width* $k$ of a batch. If we take its queries one at a time, each adds about $\sqrt{\varepsilon}$, the total is $T\sqrt{\varepsilon}$, and we are back at $T^2\varepsilon$. We want the whole batch to add about $\sqrt{k\varepsilon}$. Then the total is $D\sqrt{k\varepsilon}$, whose square is $DT\varepsilon$.

The obstacle is that one batch can rewrite a tree at every height at once, and an answer high in the tree decides which slots matter lower down. But the queries of a batch commute, so the analysis may sort them by their tags and apply one height at a time. While we apply the queries for a challenge, the tree below is fixed, and each query is a plain guess at a lucky value.

While we apply the queries at a lower height, everything above is fixed, so the reading from a given challenge asks for at most one digest at each position. A slot then has many candidate preimages but one target. That is a search again, and $k$ candidates change its outcome with amplitude of order $\sqrt{kp}$ (Lemma 3). We add these amplitudes over the positions, which is where the factor $N$ comes from. The table may also hold up to $T$ challenges, each with its own reading and its own targets, and this gives the term $cDT^2p$ its second factor $T$.

## What it buys

The table takes $N=2^{25.5}$, enough for the block proofs that we cost, so a tag adds 26 bits to each hash input. Here and below, a figure for $T$ is the number of queries to an ideal oracle at which our bound reaches 1. The last row is [our profile P1](../../conventions.md), whose round error is sized for about $2^{128}$ classical queries.

| Attacker's depth | Round error | Digest | $T$ | Block proof |
| --- | --- | --- | --- | --- |
| Any | $2^{-259}$ | 49 bytes | $2^{128}$ | 236 kB |
| $2^{62}$ | $2^{-193}$ | 44 bytes | $2^{128}$ | 140 kB |
| $2^{62}$ | $2^{-128}$ | 32 bytes | $2^{63}$ | 53 kB |

Bounding the depth takes 41% off the proof, which is still 2.65 times its size at P1. The first two rows match only where the bound reaches 1. Below that, the first bound falls as $T^2$ and the second as $T$, so they stay under $2^{-20}$ up to $2^{118}$ and $2^{108}$ queries. At P1 itself we gain almost nothing, $2^{63.4}$ queries against $2^{62.7}$ at any depth, because a century is nearly long enough to make that many in sequence. Section I has the calculations and the count of bytes.

We can also give the attacker much less than a century. Suppose that every proof must hash in a *salt*, a public string drawn by an honest party, and must be accepted soon after the draw. Then a search for a lucky challenge cannot usefully begin before the salt is known. Theorem 2 replaces the system's lifetime by this window in the leading term, at the cost of a factor 4. With a window of eight days, a round error of $2^{-184}$ is enough in place of $2^{-193}$. With two hours, $2^{-177}$ is enough. The difficulty is where the salts come from. Section F argues that mined blocks will not do in this model, since an attacker who is granted $2^{128}$ queries can spend them on mining.

## Where it stops

The theorems cover one layer of proof. A block proof verifies other proofs inside its circuit, down to the *wallet proofs* that payers make, and a hash that a circuit computes [is no longer an oracle](../../07-recursion.md). The sizes above give these inner layers the same parameters as the outer one, which is a heuristic. Salts help only the outer layer. The extractor is too slow for a reduction from its witnesses to collisions of the hashes inside circuits, at least at $T=2^{128}$ (Section E). Zero knowledge and the internal structure of the hash also lie outside the theorems (Section H).

The count $T$ includes the queries of honest parties. Honest block provers alone leave the last row little margin. Honest wallets can make more than $2^{63}$ queries over a century, and at that load the row says nothing about their proofs (Section I).

Parallel Grover search comes within a factor 11 of the term $6DT\varepsilon$, provided that some attack attains the round error and that the challenge's input has a long free nonce (Proposition 4). Neither is known to hold for the proofs that we cost. The digest term counts all $N$ of the prover's hashes, and whether the few that the verifier recomputes would do, for every proof of this kind, is open (Section G).

## Related work

[Fluhrer](https://eprint.iacr.org/2017/811) proposes limiting a quantum attacker's time as well as its work, and finds that about 192 bits then suffice against search where 256 are usually asked. The argument rests on [Zalka's](https://arxiv.org/abs/quant-ph/9711070) bound for search with parallel oracles. NIST's security categories also limit depth, and [Jaques, Naehrig, Roetteler and Virdia](https://eprint.iacr.org/2019/1146) cost key search under that limit. We carry the same reasoning from keys to proofs.

Our compiler follows that of [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116), but tags each input with its position and reads each challenge from the chain's own query. [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) prove the bound $O(T^2\varepsilon+T^32^{-\sigma})$ for succinct arguments, using the compressed oracle of [Zhandry](https://eprint.iacr.org/2018/276). [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270) give tight extraction for commit-and-open protocols, and [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166) treat succinct reductions. These analyses allow all $T$ queries to be sequential. [Chung, Fehr, Huang and Liao](https://eprint.iacr.org/2020/1305) extend the compressed oracle to batches, with bounds for parallel search and collision finding. They also treat a Merkle tree with Fiat–Shamir, in a proof of sequential work, where their bound has a term of the form $T^2\varepsilon$.

Salts are a known defense against quantum preprocessing, analyzed by [Chung, Guo, Liu and Qian](https://eprint.iacr.org/2020/693), by [Liu](https://eprint.iacr.org/2022/1384), and by [Dong, Liu and Wu](https://eprint.iacr.org/2024/831). Scafuro, Siniscalchi and Visconti take challenges from the blocks of a blockchain, assuming that enough of them are honest, for [witness-indistinguishable](https://eprint.iacr.org/2019/066) and [zero-knowledge](https://eprint.iacr.org/2020/1435) proofs.

Two of these notes work in the same setting. [The bounds from one proof layer to the ledger](quantum-layer-ledger-bounds.md) lower the leading constant from 6 to 2 and price classical queries separately, without salts. [The analysis of one compiled proof](one-layer-fold-quantum.md) treats a concrete format, with and without salts. [Note 000001](../../../000001-threshold-ml-dsa/proofs/aggregate-quantum-extraction.md) proves a bound like the first, on paper and in Lean, for the proofs that aggregate its signatures. Its Theorem 7, mostly on paper, covers hash inputs that are tagged only with their kind and not with their position, at the price of larger digest terms.

## A. Definitions

All sets are finite, and the *density* of a subset is the fraction of the whole that it takes up.

### A.1 Round errors

We start from a public-coin interactive oracle proof with $R$ rounds, for a polynomial-time relation $\mathcal{R}$. The prover sends $f_1$, which contains the statement $\xi$, and receives a uniform challenge $y_1\in Y_1$. This goes on up to $f_R$ and $y_R$, and then the prover sends a last message $`f_{R+1}`$. The verifier is deterministic. It reads $\xi$, all the challenges, all of $`f_{R+1}`$ and some symbols of $f_1,\ldots,f_R$. Write $\tau_r=(f_1,y_1,\ldots,f_r)$ for the transcript just before the $r$-th challenge.

*Grinding*, a small proof of work that makes each try at a challenge more expensive, fits this form. The nonce is a symbol of $f_r$, and the verifier rejects unless certain bits of $y_r$ are zero.

All that we need of the oracle proof is that a prover without a witness has to be lucky in some round.

**Definition.** The proof has *round errors* $\varepsilon_1,\ldots,\varepsilon_R$ with extractor $\mathsf{Ext}$ if every $\tau_r$ has a set $B(\tau_r)\subseteq Y_r$ of lucky challenges, of density at most $\varepsilon_r$, with the following property. Every accepted full transcript $\tau$ in which $y_r\notin B(\tau_r)$ for all $r$ has $(\xi,\mathsf{Ext}(\tau))\in\mathcal{R}$. Put $\varepsilon=\max_r\varepsilon_r$.

**Lemma 1 (the usual notions suffice).** The definition follows from each of these, if its errors hold for all statements:

(a) round-by-round soundness, a notion of [Canetti et al.](https://eprint.iacr.org/2018/1004), with an unbounded $\mathsf{Ext}$;

(b) round-by-round knowledge (Definition 8.5 of [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834));

(c) relaxed round-by-round knowledge (Definitions 3.5 and 3.6 of [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166)) at proximity parameter 0, for the proof viewed as a reduction whose output witness is $`f_{R+1}`$.

*Proof.* Throughout, the empty transcript keeps $\xi$. In (a), if $\xi$ is true, we let every $B(\tau_r)$ be empty and let $\mathsf{Ext}$ output any witness. In (a) for false $\xi$, and in (b), every partial transcript has a state bit, which is 0 on the empty transcript, is not raised by the prover's moves and is 1 on accepted transcripts. So an accepted transcript has a first round $r$ in which $\tau_r$ has state 0 and $y_r$ lies in the flip set $`\{y:\text{state}(\tau_r,y)=1\}`$.

Let $B(\tau_r)$ be the flip set if $\tau_r$ has state 0 and the flip set has density at most $\varepsilon_r$, and let it be empty otherwise. If $y_r\notin B(\tau_r)$ at the first flip, the density must exceed $\varepsilon_r$. In (a) this cannot happen for a false $\xi$. In (b) it means that the round extractor outputs a witness from $\tau_r$, and $\mathsf{Ext}$ tries every prefix.

In (c) the state also takes a candidate witness $w$. It is 1 on the empty transcript exactly for witnesses, is not raised by the prover's moves, and is 1 at $(\tau_R,y_R)$ exactly for the last messages $w$ that make the verifier accept. Let $B(\tau_r)$ be the set of $y$ for which some $w$ has state 1 at $(\tau_r,y)$ while the round extractor's output $e(\tau_r,y,w)$ has state 0 at $\tau_r$. Its density is at most $\varepsilon_r$ by definition.

Now work backward from $`w_R=f_{R+1}`$, which has state 1 at $(\tau_R,y_R)$, and put $`w_{r-1}=e(\tau_r,y_r,w_r)`$. If $w_r$ has state 1 at $(\tau_r,y_r)$ and $y_r\notin B(\tau_r)$, then $`w_{r-1}`$ has state 1 at $\tau_r$. Removing the prover's move $f_r$, it has state 1 at $`(\tau_{r-1},y_{r-1})`$. Hence $\mathsf{Ext}(\tau)=w_0$ is a witness. ∎

### A.2 The compiled argument

**Positions.** The honest prover's hashes, in all its Merkle trees and in the Fiat–Shamir transcript, form one rooted tree. Its $N$ nodes are the *positions*. Each has a *class* in $`\{1,\ldots,h\}`$, strictly larger than the classes of its children; height is the natural choice. Class $j$ has $N_j$ positions.

The *hash chain*, or just the chain, is the part that absorbs the transcript. It is a path $`c_1,\ldots,c_{\ell}`$, with $c_i$ a child of $`c_{i+1}`$ and $`c_{\ell}`$ the root. The *challenge positions* $`e_1,\ldots,e_R=c_{\ell}`$ lie on the chain in this order, so their classes $`j_1<\ldots<j_R`$ differ. Our two-symbol example has two leaves of class 1 and a root of class 2, which is the whole chain and the only challenge position.

**The oracle.** An input $x$ consists of a position $a=\mathrm{pos}(x)$, which is its *tag*, one $\sigma$-bit slot for each child of $a$, and a data symbol from an alphabet fixed by $a$. The value $H(x)$ is uniform in $`Y_x=\{0,1\}^{w_a}`$ with $w_a\ge\sigma$, and $Y_x=Y_r$ at $e_r$. The digest $\mathrm{dig}(y)$ is the first $\sigma$ bits of $y$, so each digest has density $p=2^{-\sigma}$, and $1/|Y_x|\le p$.

A long output that is produced block by block, from the same input and a counter, counts as one value $H(x)$. A query for one block is then a special case of one query to $H$.

**Messages.** The message $f_r$ is the list of data symbols at the positions in the subtree of $e_r$ and outside the subtree of $`e_{r-1}`$. The statement is the data at a fixed set of positions in the subtree of $e_1$, for example the leaves of a tree of its own. A leaf that needs several hashes is a path of positions. Randomness that hides a leaf is data that the verifier ignores.

The honest prover evaluates $H$ once per position, from the bottom up. It fills each slot with the child's digest, and takes $y_r$ from the query at $e_r$.

**Records.** A *record* $\pi$ is a proof written out in full, with the slots that a wire format would leave the verifier to recompute. It consists of a set $I$ of positions, pairs $`(x_a,y_a)_{a\in I}`$ with $\mathrm{pos}(x_a)=a$, and $`f_{R+1}`$. The set $I$ contains the chain, the statement's positions and the parent of each non-root member.

A record is *accepting* if two conditions hold. For every non-root $b\in I$, the digest $\mathrm{dig}(y_b)$ equals the slot for $b$ in the parent's input. And the oracle proof's verifier, given the challenges $`y_{e_r}`$, reads only symbols at positions in $I$ and accepts. The argument's verifier computes $y_a=H(x_a)$ and checks both.

**Salts.** For Theorem 2, picture a running hash of block headers, to which a proof can attach at any height. In the *salted argument* the first $u$ chain positions $c_1,\ldots,c_u$ have no children outside the chain, and the data of each is a $\kappa$-bit *salt field*. The position $`c_{u+1}`$ is at or below $e_1$. The data of an input there includes an index $`b_{*}\in\{1,\ldots,u\}`$, which says where the proof attaches: the input's chain slot is the slot for $`c_{b_{*}}`$ instead of $c_u$.

In a record that uses this input, or in a walk (A.4), $`c_{b_{*}}`$ counts as the child of $`c_{u+1}`$. The positions $`c_{b_{*}+1},\ldots,c_u`$ are removed from the tree, are not in $I$, and carry a default symbol in transcripts. The oracle proof's verifier ignores the salt fields and $`b_{*}`$. A record is *under* $\rho$ if one of its $`b_{*}`$ salt fields equals $\rho$.

### A.3 The game

One attacker plays everybody, provers, miners and verifiers alike. It is a quantum algorithm with unlimited computation, and only its use of the oracle is bounded. It starts in a state that does not depend on $H$, so its queries and batches count from the first, which may come before the system is launched. It may choose the width of each batch as it goes, so we have it keep a classical *log* of its choices.

The attacker chooses the statements, but the relation, the oracle proof and the tree of positions are fixed before $H$ is drawn and make no queries to it. A digest that names a fixed circuit may be data if it is computed under other tags, since those values can be fixed first.

Time runs as stage 1, batch 1, stage 2, batch 2, and so on, ending with a stage. *Stage* $s$ is an isometry on the attacker's registers that also writes a log register $\Lambda_s$. Every later operation is block diagonal in the computational basis of $\Lambda_s$, which is what makes the log classical. The register $\Lambda_s$ holds the width $k_s\ge 0$ of batch $s$, and that batch maps $|x_i,\eta_i\rangle$ to $|x_i,\eta_i\oplus H(x_i)\rangle$ for $i\le k_s$. Put $C_s=k_1+\ldots+k_s$.

A query is *logged* if it is made classically and in the open: its input is in $\Lambda_s$, and the game itself supplies an answer register that starts at zero and copies the answer to $`\Lambda_{s+1}`$. At any stage the attacker may append to the log accepting records whose pairs are logged pairs. These are the proofs that some verifier has checked and accepted.

There are four budgets: $T$ queries in total, $L\le T$ nonempty batches, $Q$ records and $n$ salts. We call $L$ the *lifetime depth*. The game refuses any log entry that exceeds a budget, and any record that is not accepting or has a pair that is not logged. It can tell all this from the log, so these conditions hold on every log.

In the *salted game* the attacker may ask for salts at any stage. Each request is logged first. The game then writes a salt $\rho$ to the log, from a distribution $\mu(\rho\mid\lambda)\le 2^{-\kappa}$ that depends only on the log $\lambda$ so far. Here $D$ is the length of the *window*: a salt drawn at stage $s$ is *live* at stages $s,\ldots,s+D$, and a record is appended only if it is under a live salt. The number of stages is fixed, and no salt is drawn in the last $2D$ of them, which padding with empty batches ensures.

Batches model real time. If every query takes at least time $\theta$, then queries started within one interval of length $\theta$ cannot depend on each other, and they form one batch. So a bound on depth applies to every sequence of dependent queries, classical or quantum.

### A.4 The compressed oracle and the extractor

A classical proof would inspect the table of the attacker's queries. To get Zhandry's quantum counterpart, we first hold $H$ in superposition. Each input $x$ has a register $`\mathbb{C}[Y_x\cup\{\perp\}]`$, which starts in the uniform state $\phi$ on $Y_x$. We then change basis so that an untouched register reads $\perp$. Let $\alpha=\phi-|\perp\rangle$, and conjugate every register by $S=1-|\alpha\rangle\langle\alpha|$, the reflection that swaps $\phi$ and $|\perp\rangle$. This does not change the attacker's view.

A basis state of these registers is a *database* $\Gamma$. Its support $`\mathrm{supp}\,\Gamma=\{x:\Gamma(x)\ne\perp\}`$ is its set of *entries*, and is empty at the start.

In the Fourier basis $\hat{\eta}$ of the answer registers, a batch is block diagonal in $(\vec{x},\hat{\eta})$. On each block it is a product $\bigotimes_xU_x$ over the distinct queried inputs, with

```math
U_x=SO_xS,\qquad O_x|y\rangle=(-1)^{\hat{\eta}_x\cdot y}|y\rangle,\qquad O_x|\perp\rangle=|\perp\rangle,
```

where $`\hat{\eta}_x`$ is the sum of the $`\hat{\eta}_i`$ with $x_i=x$. A batch touches only the queried registers, so during batch $s$ every $\Gamma$ with nonzero amplitude has $`|\mathrm{supp}\,\Gamma\cup\vec{x}|\le C_s`$.

**The walk.** We read a transcript out of $\Gamma$ by following digests downward. The *walk* from an input $z$ begins by assigning $z$ to $\mathrm{pos}(z)$. Suppose that $a$ is assigned, and that the slot for its child $b$ holds $v_b$. Then the walk *names* $v_b$ at $b$, and a *match* is an entry $x$ at position $b$ with $\mathrm{dig}(\Gamma(x))=v_b$. A single match is assigned to $b$. With no match, $b$ and its subtree stay unassigned. With two or more, the walk is *ambiguous*. The walk reads only registers of class below that of $z$.

For $z$ at $e_r$, the walk is *complete* if it is unambiguous and assigns every chain position below $e_r$. It then gives a partial transcript $`\tau_{\Gamma}(z)`$. The messages hold the data of the assigned inputs, and a fixed default symbol at unassigned positions. For $`r'<r`$, the challenge $`y_{r'}`$ is the value in $\Gamma$ of the input assigned to $`e_{r'}`$.

**The extractor.** It simulates the compressed oracle, which Zhandry shows how to do in time polynomial in the number of queries, and measures $\Gamma$ once, at the end. For each record, with pair $`(x_{*},y_{*})`$ at the root, it outputs $`\mathsf{Ext}(\tau_{\Gamma}(x_{*}),y_{*},f_{R+1})`$.

**Predicates.** We identify a predicate on basis states with the projector onto the states that satisfy it. Three predicates of the database concern a given record $\pi$.

- $`\mathrm{fail}_{\pi}`$ says that the walk from $`x_{*}`$ is not complete, or that the extractor's output is not a witness for the record's statement.
- $`\mathrm{match}_{\pi}`$ says that the database contains the record: $\Gamma(x_a)=y_a$ for all $a\in I$.
- $`F_{\pi}=\mathrm{fail}_{\pi}\wedge\mathrm{match}_{\pi}`$ says that extraction fails although the record is there.

We want to bound the probability $P$ that $`\mathrm{fail}_{\pi}`$ holds for some record in the final log. A record with a false statement always fails, so $P$ also bounds the soundness error.

The other predicates describe a database that allows cheating. They use a *filter* $\Phi$, a predicate of the inputs at the salt positions of a chain. The filter lets Theorem 2 look only at chains with a recent salt, and for Theorem 1 it is always true.

- $\mathrm{CL}$ says that there is a collision: two entries have the same position and digest.
- $g_z$, for $z$ at a challenge position, says that $z$ has a lucky challenge: the walk from $z$ is complete, its inputs satisfy $\Phi$, and $`\Gamma(z)\in B(\tau_{\Gamma}(z))`$.
- $G_r$ is the union of $g_z$ over the inputs $z$ at $e_r$.
- $\mathrm{Bad}=\mathrm{CL}\vee G_1\vee\ldots\vee G_R$.

## B. Theorems

In both theorems, an oracle proof with round errors at most $\varepsilon$ is compiled as in A.2, with $N$ positions, $h$ classes and $p=2^{-\sigma}$, and the attacker plays the game of A.3. Put $c=6.03N+27h$ and assume $Tp\le 2^{-20}$. A bound on $\sqrt{P-2Tp}$ means that $P\le 2Tp+(\text{bound})^2$.

**Theorem 1 (no salt).**

(a) If at most $D$ batches are nonempty, $\sqrt{P-2Tp}\le\sqrt{6DT\varepsilon}+\sqrt{cDT^2p}$.

(b) For any depth, $P\le 6T^2\varepsilon+6.02T^3p+2Tp$.

Part (b) has the form of the bound $6(T^2\varepsilon+4T^3p)$ in Section 8.5 of [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834). It lets us compare bounded and unbounded depth in one model.

**Theorem 2 (salts).** In the salted game with window $D\ge 1$, and with $N$ and $h$ counting the salt positions,

```math
\sqrt{P-2Tp}\le\sqrt{24DT\varepsilon}+\sqrt{4cDT^2p}+n\sqrt{T2^{-\kappa}}+\sqrt{cQLTp}+\sqrt{12LT^2p}.
```

The first two terms are those of Theorem 1(a) at depth $4D$. The third pays for guessing a salt before it is drawn. The fourth pays for queries that disturb a record's walk after its window has closed, since the extractor measures only at the end. The fifth pays for a collision found at any time. The lifetime depth $L$ thus appears only beside $p$, and never beside $\varepsilon$.

In neither theorem is $\varepsilon$ multiplied by the number $R$ of rounds.

Both proofs follow one course. A failed extraction almost always leaves the database in $\mathrm{Bad}$ (Lemmas 7 and 8). One batch moves little amplitude into $\mathrm{Bad}$ (Lemma 5), and it remains to add up the batches (Lemmas 9 and 10).

## C. Lemmas on one batch

For a predicate $G$ and a unitary $U$, the norm $\Vert GU(1-G)\Vert$ is the largest amplitude that $U$ can move into $G$ from a unit vector outside it. Its square plays the part of a probability. There is also a union bound, because a union of predicates is at most the sum of their projectors.

We begin with one query. Classically, a fresh answer lands in a set of density $q$ with probability $q$. The quantum version costs a factor 6.

**Lemma 2 (one register).** Let $U=SOS$ act on one register as in A.4, and let $J$ project on a subset of $Y$ of density $q$. Then $\Vert JU(1-J)\Vert^2=\Vert(1-J)UJ\Vert^2\le 6q$, and the off-diagonal part of $JUJ$ has norm at most $6q$.

*Proof.* If $\hat{\eta}=0$, then $U=1$ and all these norms vanish. Otherwise $\langle\phi|O|\phi\rangle=0$, so $\langle\alpha|O|\alpha\rangle=1$ and

```math
U=O-|\alpha\rangle\langle O\alpha|-|O\alpha\rangle\langle\alpha|+|\alpha\rangle\langle\alpha|.
```

Put $\beta=O\alpha-\alpha=O\phi-\phi$. Since $JO(1-J)=0$, $J\alpha=J\phi$ and $JO\alpha=JO\phi$, we have

```math
JU(1-J)=-\left(|J\phi\rangle\langle\beta|+|JO\phi\rangle\langle\alpha|\right)(1-J).
```

The matrix with columns $J\phi$ and $JO\phi$ has squared Frobenius norm $2q$. The Gram matrix of $\beta$ and $\alpha$ has diagonal entries 2 and off-diagonal entries $-1$, so its norm is 3. The product of the two is the bound $6q$. The equality holds because $U$ is self-adjoint.

Finally, $J(U-O)J$ is a sum of three rank-one terms of norm $q$. So it has norm at most $3q$, and so does its diagonal. Since $JOJ$ is diagonal, the off-diagonal part of $JUJ$ has norm at most $6q$. ∎

Now aim $k$ queries at one slot, which holds $v$. The walk depends on which candidate matches $v$, and on its full value, so we must bound every way in which these can change. A match can appear, and since a compressed oracle can forget, it can also vanish. Those changes have amplitude of order $\sqrt{kp}$. A lone match can also pass to another candidate, or change the rest of its value, but only with amplitude of order $kp$.

**Lemma 3 (one slot, many candidates).** Let $U=U_1\otimes\ldots\otimes U_k$, with each factor as in Lemma 2. Let $J_i$ say that register $i$ holds a value with digest $v$, and let $\Omega$ say that at most one $J_i$ holds. Split $\Omega$ into *cells*: $\Omega_0$, where no $J_i$ holds, and $`\Omega_{i,y}`$, where only $J_i$ holds, with value $y$. Then

(a) $\Omega U\Omega=M+A$, where $M$ preserves every cell, $\Vert M\Vert\le 1$ and $\Vert A\Vert\le\sqrt{6kp}+6kp$, so $\Vert A\Vert^2\le 6.03kp$ if $kp\le 2^{-20}$;

(b) $\Vert(1-\Omega)U\Omega\Vert^2\le 21kp$;

(c) $\Vert(1-\Omega_0)U\Omega_0\Vert^2\le 6kp$.

*Proof.* The bounds of Lemma 2 survive tensoring with contractions, that is, with operators of norm at most 1. Let $`\Omega_i=\sum_y\Omega_{i,y}`$, and let $\psi=\psi_0+\sum_i\psi_i$ be a unit vector in $\Omega$, with $\psi_i=\Omega_i\psi$.

(c) We have $1-\Omega_0\le\sum_iJ_i$, and $\psi_0$ lies outside every $J_i$. So Lemma 2 gives $\Vert(1-\Omega_0)U\psi_0\Vert^2\le 6kp\Vert\psi_0\Vert^2$.

(a) Let $M$ be the sum of $\Omega'U\Omega'$ over the cells $\Omega'$, which is a direct sum of contractions. Since $U$ is self-adjoint, the rest is $A=(A_1+A_1^{\dagger})+A_2+A_3$, with one term for each kind of change.

- A match appears under $A_1=(\Omega-\Omega_0)U\Omega_0$, and vanishes under its adjoint. The sum $A_1+A_1^{\dagger}$ is off-diagonal for the two blocks $\Omega_0$ and $\Omega-\Omega_0$. So its norm is $\Vert A_1\Vert$, which is at most $\sqrt{6kp}$ by (c).
- The match passes to another candidate under $`A_2=\sum_{i\ne l}\Omega_lU\Omega_i`$, where $i,l\ge 1$. Each term is $J_lU_l(1-J_l)\otimes(1-J_i)U_iJ_i$ tensored with contractions, and has norm at most $6p$. A block matrix has at most the norm of its matrix of block norms, so $\Vert A_2\Vert\le 6(k-1)p$.
- The match changes its value under $`A_3=\sum_i(\Omega_iU\Omega_i-\sum_y\Omega_{i,y}U\Omega_{i,y})`$. The $i$-th term is the off-diagonal part of $J_iU_iJ_i$, tensored with the contractions $(1-J_l)U_l(1-J_l)$ for $l\ne i$. The terms form a direct sum, so $\Vert A_3\Vert\le 6p$.

The three norms add up to the bound on $\Vert A\Vert$, and $`6(1+\sqrt{6\cdot 2^{-20}})^2<6.03`$.

(b) We have $`1-\Omega\le\sum_{i<l}J_iJ_l`$. For each pair, write $\psi=\psi_i+\psi_l+\chi$. Here $\psi_i$ lies outside $J_l$, $\psi_l$ lies outside $J_i$, and $\chi$ lies outside both, so

```math
\Vert J_iJ_lU\psi\Vert\le\sqrt{6p}\left(\Vert\psi_i\Vert+\Vert\psi_l\Vert\right)+6p.
```

The square is at most $18p(\Vert\psi_i\Vert^2+\Vert\psi_l\Vert^2)+108p^2$, and the sum over pairs is at most $18kp+54k^2p^2$. This is below $21kp$ if $kp\le 1/21$, and otherwise the claim is trivial. ∎

A [script](../../code/quantum-proofs/depth-bounded-quantum-soundness/bounds.py) also checks Lemma 2 and Lemma 3(a) and (b) numerically, on small cases with up to seven parallel queries.

The next three lemmas share a setting. Fix distinct inputs $x_1,\ldots,x_k$, and let $`U=\bigotimes_iU_{x_i}`$. Fix also the values of $\Gamma$ on all other inputs. Of these, $t$ are not $\perp$, and we call them the *fixed entries*. Predicates then act on the $k$ queried registers alone. We assume $t+k\le T$ and, as in the theorems, $Tp\le 2^{-20}$.

Lemma 4 is where sorting by class pays off. When all the queries have one class, the walk above that class is fixed, so each position of the class has at most one target. We can then apply Lemma 3 at all these positions at once. Think of $\Omega$ as saying that no target has two matches.

**Lemma 4 (a walk across one class).** Let all $x_i$ have class $j$, and let $z$ have a higher class. Either the walk from $z$ is ambiguous for all values of the $k$ registers, or there is a predicate $\Omega$ such that

(i) an unambiguous walk implies $\Omega$, and $\neg\mathrm{CL}$ implies $\Omega$;

(ii) $\Vert(1-\Omega)U\Omega\Vert^2\le 21kp$;

(iii) $`\Vert G\,\Omega U\Omega(1-G)\Vert^2\le 6.03\min(N_j,k)\,kp`$ for every predicate $G$ that depends only on the walk (its ambiguity, assigned inputs and their values);

(iv) $\Vert GU(1-G)\Vert^2\le(6.03N_j+21)kp$ if moreover $G$ implies an unambiguous walk.

*Proof.* All ancestors of a class-$`j`$ position have higher class, so the fixed entries decide the walk on the classes above $j$. They name at most one value $v_b$ at each class-$`j`$ position $b$, because $b$ has one parent.

This remains true in the salted argument. The index $`b_{*}`$ is read from a class above all salt positions. Then $c_i$ can be named only from $`c_{u+1}`$ if $`i=b_{*}`$, only from $`c_{i+1}`$ if $`i<b_{*}`$, and not at all if $`b_{*}<i\le u`$.

If the walk above class $j$ is ambiguous, or two fixed entries match some $v_b$, the first alternative holds. Otherwise group the $x_i$ by position, with $k_b$ inputs and unitary $U_b$ at $b$. There are at most $\min(N_j,k)$ groups, and we give each a predicate $\Omega_b$.

- If the walk names no value at $b$, put $\Omega_b=1$, with one cell.
- If one fixed entry matches $v_b$, let $\Omega_b$ be the $\Omega_0$ of Lemma 3, with one cell.
- If none does, let $\Omega_b$ be the $\Omega$ of Lemma 3, with its cells.

Let $\Omega=\bigotimes_b\Omega_b$. Outside $\Omega$ some $v_b$ has two matches, which is both an ambiguity and a collision. This is (i). Since $1-\Omega\le\sum_b(1-\Omega_b)$, parts (b) and (c) of Lemma 3 give (ii).

For (iii), look inside $\Omega$. The tuple of cells fixes the input assigned to each class-$`j`$ position, and its value, and the fixed entries then decide the lower classes. So $G\Omega$ is a union of tuples of cells, and $G$ cannot change unless some cell does. Write $\Omega_bU_b\Omega_b=M_b+A_b$ as in Lemma 3(a), with $A_b=0$ for groups with one cell. Then $G(\bigotimes_bM_b)(1-G)=0$. All $M_b$ and $M_b+A_b$ are contractions, so replacing one factor at a time gives

```math
\Big\Vert\bigotimes_b(M_b+A_b)-\bigotimes_bM_b\Big\Vert\le\sum_b\sqrt{6.03k_bp}\le\sqrt{6.03\min(N_j,k)\,kp}.
```

For (iv), we have $G\le\Omega$ by (i). Split a vector $\psi$ outside $G$ into $\Omega\psi$ and $(1-\Omega)\psi$. The first part is still outside $G$, so (iii) applies to it. The second must enter $\Omega$ to enter $G$, and (ii) applies because $\Omega U(1-\Omega)$ is the adjoint of $(1-\Omega)U\Omega$. By Cauchy–Schwarz on the norms of the two parts, the squared bounds add. ∎

The displayed sum is the source of the factor $N$, since it adds amplitudes over the positions rather than their squares. A batch of width 1 touches only one position, which is why Theorem 1(b) has no such factor.

We can now price the cheating prover's three hopes. Part (a) of the next lemma is the collision. In part (b), the term with $\varepsilon$ is a fresh lucky challenge. The term with $t_r$ is a change to the transcript under a challenge that is already in the database.

**Lemma 5 (growth of Bad).**

(a) For inputs of any classes, $`\Vert\mathrm{CL}\,U(1-\mathrm{CL})\Vert^2\le kp(6t+12(k-1))\le 12k(t+k)p`$.

(b) Let the inputs have class $j$, and take any filter. Let $t_r$ be the number of fixed entries at $e_r$ if $`j<j_r`$, and 0 otherwise. With $[j=j_r]$ equal to 1 if $j=j_r$ and 0 if not,

```math
\Vert G_rU(1-G_r)\Vert^2\le k\left(6\varepsilon[j=j_r]+(6.03N_j+21)\,t_rp\right).
```

(c) For $k=1$, $`\Vert\mathrm{Bad}\,U(1-\mathrm{Bad})\Vert^2\le 6\varepsilon+12.03\,tp`$.

*Proof.* (a) If the fixed entries collide, then $1-\mathrm{CL}=0$. Otherwise a collision involves one queried input or two, so $`\mathrm{CL}\le\sum_iJ'_i+\sum_{i<l}E_{il}`$. Here $`J'_i`$ says that register $i$ has the digest of a fixed entry at its position, and $`E_{il}`$ says that $x_i$ and $x_l$ share a position and have equal digests. A vector outside $\mathrm{CL}$ is outside each of these.

Each $`J'_i`$ has density at most $tp$, so Lemma 2 bounds its term by $6tp$. For $`E=E_{il}`$, once the value of one register is fixed, $E$ is a set of density at most $p$ in the other. Inserting $1=(1-E)+E$ between the two factors gives

```math
\Vert EU_{x_i}U_{x_l}(1-E)\Vert\le\Vert EU_{x_i}(1-E)\Vert+\Vert EU_{x_l}(1-E)\Vert\le 2\sqrt{6p}.
```

The $k(k-1)/2$ pairs therefore contribute at most $12k(k-1)p$.

(b) Let $\psi$ be a unit vector outside $G_r$. Then $\Vert G_rU\psi\Vert^2\le\sum_z\Vert g_zU(1-g_z)\psi\Vert^2$, summed over the inputs $z$ at $e_r$. These are of three kinds.

- If $z$ is not queried, and either $j_r\le j$ or $\Gamma(z)=\perp$, then $g_z$ is constant and the term is 0.
- If $z=x_i$, then $j=j_r$ and the walk from $z$ is fixed. So $g_z$ is a set of density at most $\varepsilon$ in register $i$, and the term is at most $6\varepsilon$ by Lemma 2.
- There remain the $t_r$ fixed entries of higher class. For these, $g_z$ depends only on the walk and implies that it is unambiguous. In the first alternative of Lemma 4 it is 0, and otherwise part (iv) bounds the term.

(c) Let $\psi$ be a unit vector outside $\mathrm{Bad}$, and sum over $\mathrm{CL}$ and all $g_z$. Part (a) gives $6tp$, and $z=x_1$ gives at most $6\varepsilon$. For each of the at most $t$ fixed entries of higher class, Lemma 4(i) gives $g_z\le\Omega$ and $\psi=\Omega\psi$, so Lemma 4(iii) bounds the term by $6.03p$. ∎

Only Theorem 2 needs the next lemma. There a record's window may close long before the extractor measures, and later batches could spoil its extraction. But by then there is only one walk to protect for each record, so the factor $t_r$ disappears.

**Lemma 6 (growth of failure for a fixed record).** For inputs of class $j$, $`\Vert F_{\pi}U(1-F_{\pi})\Vert^2\le(6.03N_j+27)kp`$.

*Proof.* Split a vector $\psi$ outside $`F_{\pi}`$ into orthogonal parts, $\psi_1$ outside $`\mathrm{fail}_{\pi}`$ and $\psi_2$ outside $`\mathrm{match}_{\pi}`$.

The predicate $`G=\mathrm{fail}_{\pi}`$ depends only on the walk from $`x_{*}`$. If $j$ is not below the class of the root, or the walk is always ambiguous, then $G$ is constant and $GU\psi_1=0$. Otherwise $\psi_1=\Omega\psi_1$, and parts (ii) and (iii) of Lemma 4 give

```math
\Vert GU\psi_1\Vert^2\le\Vert(1-\Omega)U\psi_1\Vert^2+\Vert G\Omega U\psi_1\Vert^2\le(21+6.03N_j)kp\Vert\psi_1\Vert^2.
```

The predicate $`\mathrm{match}_{\pi}`$ is either constant or equal to $\Pi=\bigotimes_i|y_i\rangle\langle y_i|$, on the queried inputs that occur in $\pi$. In the second case Lemma 2, for sets of one point, gives

```math
\Vert\Pi U(1-\Pi)\Vert^2=1-\prod_i|\langle y_i|U_{x_i}|y_i\rangle|^2\le\sum_i\left(1-|\langle y_i|U_{x_i}|y_i\rangle|^2\right)\le 6kp.
```

By Cauchy–Schwarz on $\Vert\psi_1\Vert$ and $\Vert\psi_2\Vert$, the two squared bounds add. ∎

## D. Lemmas on the whole run

First we show that the cheating prover has no fourth hope. If the database holds an accepting record, with no collision and no lucky challenge, then the extractor finds a witness.

**Lemma 7 (failure implies Bad).** If $\pi$ is accepting and its inputs at salt positions satisfy $\Phi$, then $`F_{\pi}`$ implies $\mathrm{Bad}$.

*Proof.* Assume that $`\mathrm{match}_{\pi}`$ holds and $\mathrm{Bad}$ does not. Without collisions no walk is ambiguous. By induction from the root, the walk from $`x_{*}`$ assigns $x_b$ to every $b\in I$, since $x_b$ is a match and is the only one. So the walk is complete, and $`\tau=(\tau_{\Gamma}(x_{*}),y_{*},f_{R+1})`$ has the record's challenges and the record's symbols on $I$, the statement among them. The deterministic verifier reads the same values and accepts $\tau$.

The walk from $`x_{e_r}`$ is a restriction of this walk, so $`\tau_r=\tau_{\Gamma}(x_{e_r})`$, and $`\neg g_{x_{e_r}}`$ gives $y_r\notin B(\tau_r)$. No challenge is lucky, so by the definition in A.1 the output is a witness. ∎

A compressed oracle can forget, so the database need not still hold a record at the end. But it almost always keeps an answer that has been copied to the log.

**Lemma 8 (records are in the database).** Let $`F=\bigvee_{\pi}F_{\pi}`$, over the records in the final log, and let $`\psi_{\mathrm{end}}`$ be the final state. Then $`P\le\Vert F\psi_{\mathrm{end}}\Vert^2+2Tp`$.

*Proof.* Before conjugation by $S$, the final state is $\sum_H|H\rangle|\psi_H\rangle$, and every logged pair in $|\psi_H\rangle$ has $y=H(x)$. So the component with log $\lambda$ is $\bigotimes_i|y_i\rangle$ on the at most $T$ distinct logged inputs, tensored with a state of the rest. After conjugation these registers hold $S|y_i\rangle$, and $|\langle y_i|S|y_i\rangle|^2=(1-1/|Y|)^2\ge 1-2p$. So except with probability $2Tp$, all logged pairs are in $\Gamma$, and then $`\mathrm{fail}_{\pi}`$ equals $`F_{\pi}`$. ∎

### Adding up the batches

The attacker chooses its widths as it goes, and this makes the plain triangle inequality wasteful. Suppose that it makes a single nonempty batch, at one of a hundred times chosen at random. Each time carries a tenth of that batch's amplitude, so the sum over times is ten times too large. But the hundred vectors have different logs, so they are orthogonal and their squares add. We therefore put them in one *group*, such as "the first nonempty batch", and use the triangle inequality only between groups.

In the next lemma, $Z_v$ is the predicate that we follow, and $\epsilon_v$ is the vector that enters it at step $v$.

**Lemma 9 (accumulation).** Let $`\psi_v=V_v\psi_{v-1}`$ for $v=1,\ldots,\bar{v}$, with contractions $V_v$. Let $Z_v$ be projectors with $Z_0\psi_0=0$, and put $`\epsilon_v=Z_vV_v(1-Z_{v-1})\psi_{v-1}`$. Assume that all $`V_{v'}`$ and $`Z_{v'}`$ with $v'>v$ commute with predicates of the log written up to step $v$. Let $`E_{v,\gamma}`$ be such predicates, indexed by groups $\gamma$, with $`\epsilon_v=\sum_{\gamma}E_{v,\gamma}\epsilon_v`$. Assume that for each $\gamma$, no log satisfies $`E_{v,\gamma}`$ for two values of $v$. Then

```math
\Vert Z_{\bar{v}}\psi_{\bar{v}}\Vert\le\sum_{\gamma}\sqrt{\sum_v\Vert E_{v,\gamma}\epsilon_v\Vert^2}.
```

*Proof.* We have $`Z_v\psi_v=Z_vV_v(Z_{v-1}\psi_{v-1})+\epsilon_v`$. Unrolling gives $`Z_{\bar{v}}\psi_{\bar{v}}=\sum_{\gamma}\sum_vX_vE_{v,\gamma}\epsilon_v`$, with the contractions $`X_v=Z_{\bar{v}}V_{\bar{v}}\cdots Z_{v+1}V_{v+1}`$. Each $X_v$ commutes with $`E_{v,\gamma}`$, so for fixed $\gamma$ the vectors lie in orthogonal ranges. ∎

To use Lemmas 5(b) and 6, we split batch $s$ into $h$ *steps* $(s,j)$. On each block of A.4, step $(s,j)$ applies the factors $U_x$ of class $j$. The factors commute, so the product of the steps is the batch. Let $`K_{s,j}`$ be the number of $i\le k_s$ with $x_i$ of class $j$. It is a function of $\vec{x}$, and $`\sum_jK_{s,j}=k_s`$.

For a function $X$ of the log and $\vec{x}$, write $\langle X\rangle_s$ for its expectation in the state before batch $s$, which is the same before each step of the batch. Stages and draws of salts count as steps too, and so do the projections that we will insert in the run, after which we do not renormalize. Every $Z_v$ below is a predicate of the log and $\Gamma$. We still assume $Tp\le 2^{-20}$, and we use three facts.

**(F1) A step can be bounded block by block.** In step $v=(s,j)$, everything is block diagonal in the log, $\vec{x}$, $\hat{\eta}$ and the registers that the step does not touch. Suppose that $`Z_vV_v(1-Z_{v-1})`$ has squared norm at most $a$ on every block where the state is nonzero, with $a$ a function of the block. Then for a predicate $E$ of the log, $\Vert E\epsilon_v\Vert^2$ is at most the expectation of $Ea$ in $`\psi_{v-1}`$.

**(F2) Little happens between batches.** A stage, a draw, an identity step or a projection on a predicate does not change $\Gamma$ in the computational basis. It has $\epsilon_v=0$ if the new predicate implies the old one on the range of the step. For a step $V$ that draws a salt $\rho$, let $\mathrm{Hit}$ say that the salt was guessed: some entry of $\Gamma$ already has $\rho$ in its salt field. Then $`\Vert E\,\mathrm{Hit}\,V\psi\Vert^2\le T2^{-\kappa}\Vert E\psi\Vert^2`$ for predicates $E$ of the earlier log. Indeed, $\Gamma$ has at most $T$ entries, with at most one salt field each, and $\rho$ has amplitude $\sqrt{\mu(\rho\mid\lambda)}$ whatever $\Gamma$ is.

**(F3) Budgets hold in expectation.** Let $\omega_s(\lambda)$ be the squared norm of the component with log $\lambda$ at time $s$. The steps are contractions that commute with the log, so the sum of $`\omega_{s+1}`$ over the extensions of $\lambda$ is at most $\omega_s(\lambda)$. Hence $\omega$ is the distribution of a random log that may be stopped early, and every budget holds along it. For example, $\sum_s\langle k_s\rangle_s\le T$.

A union bound over the rounds of the proof would now multiply $\varepsilon$ by $R$. But a query at $e_r$ is a guess at the challenge of round $r$ only, so the rounds have to share the attacker's queries. [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166) split the queries among the rounds in this way (their Section 2.4). In the next lemma, read $`E_{s,d}`$ as "batch $s$ is the $d$-th batch that matters".

**Lemma 10 (all rounds at once).** Take a run of the game up to a state $`\psi_{*}`$, possibly with projections on predicates of the log and $\Gamma$ inserted between batches. The filter may depend on the log written so far. Let $`E_{s,d}`$, for $d\le D'$, be predicates of the log up to stage $s$, such that no log satisfies two of them with the same $s$ or the same $d$. Suppose that for every $r$, with $Z_v=G_r$, all steps outside batches have $\epsilon_v=0$, and the steps of batch $s$ have $`\epsilon_v=\sum_dE_{s,d}\epsilon_v`$. Put $`T'=\sum_{s,d}\langle E_{s,d}k_s\rangle_s`$ and $c_0=6.03N+21(h-1)$. Then

```math
\sqrt{\sum_r\Vert G_r\psi_{*}\Vert^2}\le\sqrt{6D'T'\varepsilon}+\sqrt{c_0D'T'Tp}.
```

*Proof.* The predicate $G_r$ is false on the empty database, so we can use Lemma 9, with groups $(d,j)$. The expected number of queries in a group is $`\nu_{d,j}=\sum_s\langle E_{s,d}K_{s,j}\rangle_s`$, and $`\sum_{d,j}\nu_{d,j}=T'`$.

The number $t_r$ of Lemma 5(b) is a function of the block. Let $`m_{d,j,r}`$ be the sum over $s$ of the expectation of $`E_{s,d}K_{s,j}(6.03N_j+21)t_rp`$ in the state before step $(s,j)$. Lemma 5(b) and (F1) bound each group. Splitting the square roots and using Cauchy–Schwarz over $d$, we get

```math
\Vert G_r\psi_{*}\Vert\le\sqrt{6\varepsilon D'T_r}+\sum_{d,j}\sqrt{m_{d,j,r}},\qquad T_r=\sum_d\nu_{d,j_r}.
```

The rounds share both terms. Their classes $j_r$ differ, so $\sum_rT_r\le T'$. Their positions $e_r$ differ, so $\sum_rt_r\le T$, and since the state does not depend on $r$, this gives $`\sum_rm_{d,j,r}\le(6.03N_j+21)Tp\,\nu_{d,j}`$. Also $`m_{d,h,r}=0`$, as no class lies above $h$. The triangle inequality in $\ell_2$ over $r$ therefore bounds the left side of the claim by

```math
\sqrt{6\varepsilon D'T'}+\sum_{d,\,j<h}\sqrt{(6.03N_j+21)Tp\,\nu_{d,j}},
```

and Cauchy–Schwarz over $(d,j)$ finishes the proof. ∎

## E. Proofs of the theorems

### Theorem 1

*Proof.* Take the filter that is always true. By Lemmas 7 and 8, $`P\le\Vert\mathrm{Bad}\,\psi_{\mathrm{end}}\Vert^2+2Tp`$.

(a) We have $\mathrm{Bad}\le\mathrm{CL}+\sum_rG_r$. For $d\le D$, let $`E_{s,d}`$ say that batch $s$ is the $d$-th nonempty batch. For collisions, use Lemma 9 with $Z_v=\mathrm{CL}$, one step per batch and groups $d$. By Lemma 5(a) and (F3),

```math
\Vert\mathrm{CL}\,\psi_{\mathrm{end}}\Vert\le\sum_d\sqrt{12Tp\sum_s\langle E_{s,d}k_s\rangle_s}\le\sqrt{12DT^2p}.
```

For the $G_r$, Lemma 10 applies with $D'=D$ and $T'\le T$. The two digest terms combine, since $(a+b)^2+b^{\prime 2}\le(a+\sqrt{b^2+b^{\prime 2}})^2$ and $c_0+12\le c$.

(b) Apply the queries of each batch one after another, and pad with queries that have $\hat{\eta}=0$. This gives an attacker with exactly $T$ batches of width 1, and with the same final records and database. Treat each batch as one step and one group, with $Z_v=\mathrm{Bad}$. Before query $s$ there are at most $s-1$ fixed entries, so Lemma 5(c) bounds every block by $a_s=6\varepsilon+12.03(s-1)p$. Then $(\sum_s\sqrt{a_s})^2\le T\sum_sa_s\le 6T^2\varepsilon+6.02T^3p$. ∎

### Theorem 2

Unless the attacker guessed it, a salt is in no hash chain at the moment of its draw. So if we watch only chains with a recent salt, the amplitude of a lucky challenge starts from zero, and it has little time to grow before the window closes. After that, a new lucky challenge is of no use, and we need follow only the walks of the records already accepted.

*Proof.* Let $\psi'$ be the run in which we apply $1-\mathrm{CL}$ after every batch, and $1-\mathrm{Hit}$ after every draw, for the salt just drawn.

**Removing collisions and guesses.** By telescoping, $`\psi_{\mathrm{end}}-\psi'_{\mathrm{end}}`$ is the sum of the removed vectors, each carried on by the real evolution, which commutes with the earlier log. After batch $s$ we remove $`\mathrm{CL}\,\mathcal{U}_s\psi'_s`$, where $`\mathcal{U}_s`$ is the batch, and the state $`\psi'_s`$ before it is outside $\mathrm{CL}$. Group these vectors by the $d$-th nonempty batch, for $d\le L$. Those in one group are orthogonal, and the computation in Theorem 1(a) bounds the total by $\sqrt{12LT^2p}$. Group the draws by their index $l\le n$. By (F2) and (F3), each of these groups has norm at most $\sqrt{T2^{-\kappa}}$. So

```math
\Vert F\psi_{\mathrm{end}}\Vert\le\Vert F\psi'_{\mathrm{end}}\Vert+n\sqrt{T2^{-\kappa}}+\sqrt{12LT^2p}.
```

**Cutting time into slabs.** Many salts are live at once, so we treat together those that are drawn close in time. *Slab* $i\ge 0$ consists of the stages $iD+1,\ldots,(i+1)D$. Assign each record to the slab of the earliest salt that it is under and that was live when it was appended. The records of slab $i$ are all appended by stage $(i+2)D$. Let $F^{(i)}$ be the union of $`F_{\pi}`$ over these $q_i$ records, so that $\sum_iq_i\le Q$ on every log and $F\le\sum_iF^{(i)}$. Fix $i$, and let $`\psi_{*}`$ be the state of the run $\psi'$ after stage $(i+2)D$.

**While the slab's salts are live.** Let the filter say that some salt field equals a salt drawn so far in slab $i$. Since $`\psi_{*}`$ is outside $\mathrm{CL}$, Lemma 7 gives $`\Vert F^{(i)}\psi_{*}\Vert^2\le\sum_r\Vert G_r\psi_{*}\Vert^2`$. Before stage $iD+1$ the filter is false, and $G_r=0$.

Treat a draw and its projection as one step. If $g_z$ becomes true at the draw of $\rho$, the walk from $z$ assigns an input with field $\rho$. That input is an entry, so $\mathrm{Hit}$ holds and the projection removes this part of the state. The step therefore has $\epsilon_v=0$. So Lemma 10 applies with $`E_{s,d}=[s=iD+d]`$ and $D'=2D-1$, and its $T'$ is the sum $`T'_i`$ of $\langle k_s\rangle_s$ over these batches:

```math
\Vert F^{(i)}\psi_{*}\Vert\le\sqrt{12DT'_i\varepsilon}+\sqrt{2cDT'_iTp}.
```

**Afterward.** From $`\psi_{*}`$ on, the slab's set of records no longer changes. Use Lemma 9 with $Z=0$ up to $`\psi_{*}`$, then an identity step, and $Z=F^{(i)}$ from there on. The identity step is one group, of norm $`\Vert F^{(i)}\psi_{*}\Vert`$. Stages, draws and projections have $\epsilon_v=0$. The other groups are $(d,j)$, for the $d$-th nonempty later batch, with $d\le L$. By $`F^{(i)}\le\sum_{\pi}F_{\pi}`$ and Lemma 6, a block has squared norm at most $`q_i(6.03N_j+27)K_{s,j}p`$. With $`T''_i`$ the sum of $\langle q_ik_s\rangle_s$ over the later batches, Cauchy–Schwarz gives

```math
\Vert F^{(i)}\psi'_{\mathrm{end}}\Vert\le\Vert F^{(i)}\psi_{*}\Vert+\sqrt{cLT''_ip}.
```

**Adding up the slabs.** A batch counts toward at most two of the $`T'_i`$, so $`\sum_iT'_i\le 2T`$. This factor 2 and the one in $D'$ make the theorem's factor 4. Also $`\sum_iT''_i\le QT`$, by (F3). The triangle inequality in $\ell_2$ over $i$ and Lemma 8 finish the proof. ∎

### Lean

[The Lean development](../../lean/quantum-proofs/depth-bounded-quantum-soundness/) establishes Theorems 1 and 2 together with their constants (`theorem_1a`, `theorem_1b`, `theorem_2`), starting from Lemmas 1 through 10. The attackers it considers hold finite registers. The game's rules on logged queries and on salts are imposed as conditions on the attacker: every logged pair is a pair of $H$, and no salt carries more than a fraction $2^{-\kappa}$ of its draw's weight. When output lengths vary, the extractor simulates the longest one and truncates the values it reads (`short_outputs`). The extractor's running time is left unmodeled. If $H$ is uniform, Theorem 1's bounds extend to any attacker producing an accepted proof of a false statement, provided the verifier's queries are treated as an additional batch (`sound`). In Section I's table of round errors, the first, second and fourth rows are bounded by 0.774, 0.991 and 0.6 (`row_any`, `row_depth`, `row_salted`). For the first two rows and for P1, `rows_reach` brackets where the bounds reach 1. A Merkle-tree spot check satisfies the hypotheses of the second, and its failure probability is at most $0.991\,T/2^{128}$ (`spot_check`). In a toy proof, a single attempt without a witness succeeds with probability $\varepsilon$, while a cheater succeeds with certainty when the digests go unchecked, or when the tags go unchecked and leaves return values shorter than the root's (`two_lucky`, `digests_needed`, `tags_needed`). Section F, Proposition 4 and Section H are argued on paper.

### Using the witnesses

All the witnesses come from one measurement of one run, so they can be used together, as arguments for supply integrity and against double spending require. Those arguments also turn witnesses into collisions of the hashes that circuits evaluate. To rule these out by a depth-bounded assumption, we would need an extractor that preserves the attacker's depth, and for its simulation of the oracle we claim only polynomial time.

That time is of order $T^2$, times a polynomial in the lengths of inputs and outputs, as in Theorem 5.2 of [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270), with memory for $T$ entries. With [a quantum dictionary at unit cost](logged-pcd-quantum-bound.md) it is nearer $T$, still one query after another. So at $T=2^{128}$ an assumption on running time does not help either. With the dictionary the extractor takes $2^{128}$ steps, while a collision of the 41-byte digests of Section I takes [about $2^{109}$](../../code/quantum-proofs/depth-bounded-quantum-soundness/bounds.out) quantum queries. Without it the extractor takes $2^{256}$ steps, against about $2^{131}$ for the collision search of [Chailloux, Naya-Plasencia and Schrottenloher](https://eprint.iacr.org/2017/847), which needs no such memory. At P1, with $T=2^{63}$ and 32-byte digests, the two comparisons are $2^{63}$ against $2^{85}$ and $2^{126}$ against $2^{102}$. So at P1 such a reduction has content only with the dictionary.

## F. Salts from block headers

Theorem 2 needs each proof to be under one fresh, honest salt, but nobody has to know which one. So a proof can absorb a running hash over the whole blockchain, and a single recent honest contribution is enough.

Give each block header a $\kappa$-bit field, and let $u$ bound the height of the blockchain. Validators keep the running hash, whose input at $c_i$ holds the field of block $i$ and the digest for block $i-1$. This costs one hash outside the circuit and one stored digest per block. A proof names a height $`b_{*}`$. The validator requires the proof's slot for $`c_{b_{*}}`$ to be the running digest at that height of the accepted blockchain, and rejects a $`b_{*}`$ that is more than a fixed validity period below its tip.

**Corollary 3 (salts from headers).** Assume that whenever a validator accepts a proof naming $`b_{*}`$, some block of height at most $`b_{*}`$ has a field that an honest party drew uniformly at most $D$ batches earlier. Then Theorem 2 holds, with $n$ the number of all strings that honest parties draw.

*Proof.* Treat block producers and the choice among forks as part of the attacker, and each honest draw as a request for a uniform salt. The other fields are the attacker's data. A record may use pairs logged at any earlier time, which covers the running hash. By the assumption, each accepted record is under a live salt. ∎

So the window $D$ is the real time from the last honest draw at height at most $`b_{*}`$ until acceptance. It adds up the delay from a draw to its inclusion, the time spanned by the longest run of blocks without an honest field, and the age of block $`b_{*}`$ at acceptance.

The assumption does not follow from the oracle model, and it takes three things. The validator must know how old a block really is, and measure the validity period on its own clock, since an attacker who produces the blocks can let the tip grow stale. One that syncs from genesis without a checkpoint cannot do this. Each honest field must be tied to its time, as a beacon's value is by its round number, or a producer could hold it back. And the honest fields must come from a source that queries cannot buy, such as finalizers or a randomness beacon with post-quantum authentication. If the assumption can fail, as when a signature on a field is forged, the probability of that is added to $P$, since the game can leave out the records that are under no live salt.

Honest fields may also be derived rather than drawn. Let each be the value of a second random oracle at an input of its own, which names the party and holds that party's uniform 256-bit seed, and let the seeds be used nowhere else. Let the attacker make at most $T$ queries to this oracle, in at most $L$ batches. Give it fresh values at the inputs that hold the named party's seed. The fields are then uniform draws, and each input is changed with probability at most $2^{-256}$. So one-way to hiding, Theorem 3 of [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904) in the form of Lemma K1 of [the oracle lemmas](quantum-oracle-kit.md), adds $2\sqrt{LT2^{-256}}$ to $P$. At $T=2^{128}$ this is $2^{-32}$ for $L=2^{62}$. For $L=T$ it is above 1, and the seeds must be longer.

### Mined blocks as the source

Under the budget that we grant the attacker, proof of work is a source that queries can buy. The argument is heuristic, and it concerns only where salts come from.

Our game bounds queries and depth but not width, so the attacker can spend its queries on mining. Let the mining puzzle use a function other than $H$, let the honest network call it $w$ times per batch, and let the attacker pay for mining and for queries to $H$ from one budget $T$. Suppose that excluding honest blocks for $D$ batches costs $wD$ calls, ignoring any quantum speedup. The attacker can then choose the window $D\le L$, and keeps $T-wD$ queries for its search. The leading term of Theorem 2 becomes $24D(T-wD)\varepsilon$.

If $T\le2wL$, the best choice spends half of the budget on each task, and the term is $6T^2\varepsilon/w$. The square of $T$ is back, and salts gain at most $\frac{1}{2}\log_2w$ bits of $T$ over Theorem 1(b). Otherwise the attacker takes $D=L$, and the term exceeds that of Theorem 1(a). At $T=2^{128}$ and $L=2^{62}$, salts thus gain nothing over Theorem 1(a) unless $w>2^{66}$. At P1 some gain may remain. There $6T^2\varepsilon/w$ reaches 1 at about $2^{62.7}\sqrt{w}$ queries, which is $2^{72.7}$ for an assumed rate $w=2^{20}$, against $2^{63.4}$ without salts.

A salt made of only the last few mined fields is worse than the running hash. The attacker fixes those fields first, searches at depth $L$, and then mines the short run of blocks that holds them.

A statement that contains a recent *anchor*, the digest of the ledger against which a payment is proved, is also hard to predict. But anchors are hashed inside circuits, so our theorems give no credit for them.

## G. Tightness

### The leading term

Suppose that a cheating prover can reach a round in which a fraction $\varepsilon$ of the challenges lets it win, and can redraw that challenge by changing a nonce. Then parallel Grover search over the nonce nearly matches our bound.

**Proposition 4 (parallel search).** In the unsalted argument, fix a false statement, a round $r$ and a deterministic prover strategy. Suppose that the data at $e_r$ includes a free nonce with at least $DT$ values. Suppose also that, for all earlier challenges and every nonce, a set of $y_r$ of density exactly $\varepsilon$ makes the verifier accept for all later challenges. Let $D$ be odd, with $D^2\varepsilon\le 1$, and let $T=kD$. Then an attacker with $T+N$ queries and depth $D+Rh$ produces an accepted proof of the false statement with probability at least $`1-\exp(-0.7\,(1-D^2\varepsilon)DT\varepsilon)`$.

*Proof.* Evaluate the positions below $e_r$ message by message and, within a message, class by class, so that a message takes at most $h$ batches. Take $k$ disjoint sets of $D^2$ nonces. Call a nonce marked if its challenge lies in the winning set. The marks are independent, each with probability $\varepsilon$. So a set has exactly one marked nonce with probability $D^2\varepsilon(1-\varepsilon)^{D^2-1}\ge(1-D^2\varepsilon)D^2\varepsilon$.

On each set, in parallel, run $(D-1)/2$ Grover iterations of two queries each, measure, and make one logged query. With one marked nonce, this succeeds with probability $\sin^2(D\vartheta)$, where $\sin\vartheta=1/D$. Then $1\le D\vartheta\le\pi/2$, and so $`\sin^2(D\vartheta)\ge\sin^21>0.7`$. The $k$ sets thus succeed independently, each with probability at least $0.7(1-D^2\varepsilon)D^2\varepsilon$. Given a marked nonce, evaluate the remaining positions as before. ∎

When $6DT\varepsilon\le 1$ we have $D^2\varepsilon\le 1/6$, and this lower bound is at least $`0.55\,DT\varepsilon`$. So under these hypotheses, and apart from the cost of making one proof, the term $6DT\varepsilon$ of Theorem 1(a) is tight within a factor 11. Theorem 2 has a further factor 4.

Neither hypothesis is known to hold for the proofs that we cost. They test that a committed word is close to a code, and their round errors are proved at the [Johnson radius](../../06-short-proofs.md), within which the Johnson bound allows only a few codewords. These errors are not known to be attained. And at $T=2^{128}$ and $D=2^{62}$ the nonce needs 190 bits, while ours have 64. An attacker could instead search over free data one position lower. Each try then takes two hashes in sequence, which doubles both queries and depth, so we expect a factor 44 in place of 11.

### The digest term

The shape $DT^2p$ is that of parallel collision search, by Theorem 5.29 of [Chung, Fehr, Huang and Liao](https://eprint.iacr.org/2020/1305). The factor $N$ arises because the extractor reads the whole tree, while the verifier checks only a few paths. The sequential bound of [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270) for Merkle trees without tags (their Theorem 5.2) also has the number of leaves as a factor in its digest term. Theorem 1(b), with tags, has no such factor.

**Open problem.** Can the factor $N$ in Theorem 1(a) be replaced, for every oracle proof, by the number of queries that the argument's verifier makes?

A sharper bound on one step, for all predicates of the walk, seems unlikely to do it. Make one query at each of $k$ positions, and take as the predicate the parity of the number of matches. For $k$ up to 7, [we compute](../../code/quantum-proofs/depth-bounded-quantum-soundness/bounds.py) that the squared norm in Lemma 4(iii) reaches $6k^2p$, against the lemma's bound of $6.03k^2p$.

It does help to assume that the oracle proof has *slack*. Roughly, outside a small set of positions, a single change can make a challenge lucky only if it was already lucky by a looser standard. Under this hypothesis, Theorem 2 of [the bounds from one proof layer to the ledger](quantum-layer-ledger-bounds.md) replaces $N$ by a smaller count in the leading digest term. Theorem 4 of [the analysis of one compiled proof](one-layer-fold-quantum.md) establishes slack for [our hiding binary-field proof](../zero-knowledge/hiding-binary-iop.md), building on that proof's own analysis, and its Theorem 3 then has a count near $2^{14}$ in place of $N$ in that term.

## H. Scope

**Several proof types.** Theorem 1(a) extends to several types of proof that use disjoint tags and one digest length. Let $`T_{\iota}`$ be the expected number of queries with the tags of type $\iota$, so that $`\sum_{\iota}T_{\iota}\le T`$. Fix a type, and split each batch into the steps for its classes and one more step for the queries of all other types. That step touches no register that the type's walks read, so it has $\epsilon_v=0$. The proof of Lemma 10 then counts only the type's own queries, and gives the lemma with $`T'\le T_{\iota}`$. The triangle inequality in $\ell_2$ over $\iota$, with one term for $\mathrm{CL}$, gives Theorem 1(a) with the largest $\varepsilon$ and the largest $c$. If we ask about one type alone, the leading term is $`6DT_{\iota}\varepsilon`$. Each shape of proof is a type of its own, so the tag names the shape as well as the position.

Theorem 2 extends too, to types that share the salt positions and nothing else. Give these positions the classes $1,\ldots,u$, and all others higher ones. A walk starts in one type, so it still names at most one value at each salt position, and Lemma 4 holds. In the proof of Lemma 10, the steps for the classes up to $u$ are common to all types. All the challenge positions differ, so the numbers $t_r$ sum to at most $T$ over all types and rounds, and these classes are paid for once. The higher classes are treated type by type, as above, and Cauchy–Schwarz joins the two parts. After the window, take the records of each slab and type apart. This gives Theorem 2 with the largest $\varepsilon$ and the largest $c$.

**Many trees under one challenge.** A challenge above the trees of $n'$ clients is covered if each tag also says which client's slot it lies under. Then $N$ counts all the trees, which costs $\log_2n'$ bits of digest. Lemma 4 needs each position to have one parent, so it does not cover trees that share tags, or links that pass through a polynomial commitment instead of a slot.

**What is not covered.** The theorems do not apply to:

- hashes evaluated inside a circuit, as in recursion;
- challenges expanded from a short seed, rather than from the same input and a counter;
- challenges taken from proof-of-work headers;
- a hash modeled as a sponge or built from an ideal cipher;
- zero knowledge, or extraction in the presence of simulated proofs.

Nor do they gain from a separate, smaller bound on the depth of the attacker's quantum computations. [Hamoudi, Liu and Sinha](https://eprint.iacr.org/2024/360) and [Cojocaru, Garay, Liu and Song](https://eprint.iacr.org/2025/1743) study that model.

A salt's window applies only to a proof that is verified outside the circuit within that window. Proofs that are kept for later or wrapped in another proof, as wallet proofs are, fall under Theorem 1 at best. Supply integrity is only as strong as the weakest layer.

**Which function is the oracle.** We cost two choices. The first is the *whole hash*, either BLAKE2b with the tag in its parameter block or keyed BLAKE3 with the tag as its key. One block of input then holds two children. The second is the *raw* compression function, which fits more children because digests also go in through its chaining input. Either is an [assumption about the hash](../systems/hash-modes.md), and the second treats a function built from a block cipher as a quantum random oracle. [Luykx, Mennink and Neves](https://eprint.iacr.org/2016/827) prove BLAKE2's compression function indifferentiable from a random function, in their weakly ideal cipher model and against classical queries.

## I. Parameters

### Round errors and digests

We assume at most one batch per nanosecond. This is generous to the attacker. A BLAKE3 compression has a chain of 56 dependent additions, each followed by an exclusive or, and BLAKE2b's has 96. With adders of depth $\log_22w$ for $w$-bit words, [these circuits are](../../code/quantum-proofs/depth-bounded-quantum-soundness/bounds.py) about 390 and 770 gates deep, so each gate would have to act in less than 3 picoseconds. A century then has $2^{61.5}$ batches, eight days have $2^{49.3}$ and two hours have $2^{42.7}$. We round these up to $2^{62}$, $2^{50}$ and $2^{43}$, and use the last two as windows. [Fluhrer](https://eprint.iacr.org/2017/811) arrives at a similar $2^{61}$, from 200 years at 3 ns. NIST limits depth in gates, to between $2^{40}$ and $2^{96}$ (see [Jaques, Naehrig, Roetteler and Virdia](https://eprint.iacr.org/2019/1146)), and $2^{62}$ calls are about $2^{71}$ gates deep. We also try $2^{40}$, read here in queries.

We take $N=2^{25.5}$ and $h\le 2^{10}$, so $\log_2c=28.1$. The block proofs counted below have $2^{22.4}$ to $2^{24.1}$ positions, in at most 439 classes. That leaves more than $2^{24}$ for the statement's tree, enough for $2^{23}$ leaves of one hash each, or 1 GB in BLAKE2b's 128-byte blocks.

With salts, a century of 75-second blocks adds $u=2^{25.4}$ (rounded up) to both $N$ and $h$. Then $\log_2c=30.7$, and a tag takes 27 bits instead of 26. We allow $Q=2^{48}$ records, which covers 50,000 proofs per second for a century, and take $n=2^{32}$, $L=2^{62}$ and $\kappa=256$.

For $T=2^{128}$, [we compute](../../code/quantum-proofs/depth-bounded-quantum-soundness/bounds.py) the least whole number of digest bytes that keeps the digest terms below 1, and then the least whole number of bits of round error that makes the bound at most 1. The last two columns keep 32-byte digests instead, and give the $\log_2T$ at which the bound reaches 1, first with P1's round error of $2^{-128}$ and then from the digest terms alone. Logarithms of $T$ and $N$ are rounded down.

| Bound | Depth or window $D$ | Round error | Digest bytes | $\log_2T$ at P1 | $\log_2T$, 32-byte digest terms alone |
| --- | --- | --- | --- | --- | --- |
| Theorem 1(b) | Any | $2^{-259}$ | 49 | 62.7 | 84.4 |
| Theorem 1(a) | $2^{62}$ | $2^{-193}$ | 44 | 63.4 | 82.9 |
| Theorem 1(a) | $2^{40}$ | $2^{-172}$ | 41 | 85.4 | 93.9 |
| Theorem 2 | $2^{50}$ | $2^{-184}$ | 43 | 73.4 | 86.6 |
| Theorem 2 | $2^{43}$ | $2^{-177}$ | 42 | 80.4 | 90.1 |
| Theorem 2, $L=T$ | $2^{50}$ | $2^{-184}$ | 49 | 73.4 | 83.9 |

The second row, [our profile PD](quantum-oracle-kit.md), only just fits: its bound is $(\sqrt{6\cdot 2^{190-193}}+\sqrt{2^{28.1+318-352}})^2=0.99$. It allows $N\le 2^{25.6}$, and halving the round error would allow $N\le 2^{28.6}$. The first row is slightly stronger than [our profile P2](../../conventions.md), whose round error of $2^{-256}$ and 384-bit digests give $T=2^{126.4}$ by Theorem 1(b).

The rows of Theorem 2 need the assumption of Corollary 3, from a source other than proof of work, and describe only the outer layer. With unsalted inner layers, a system at P1 heuristically stays at about $2^{63}$. The last row drops the bound on lifetime depth, which lengthens the digests and leaves the round error alone.

**Comparison with key search.** Parallel Grover search for an ideal 128-bit key succeeds with probability of order $DT2^{-128}$, which is optimal (see [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904), or Chung, Fehr, Huang and Liao). Our bound at P1 has the same shape. With $\varepsilon=2^{-128}$, $\sigma=256$ and $T\le 2^{102}$, we have $cTp\le 2^{-125.9}\le 6\varepsilon$. So for every $D$, Theorem 1(a) gives

```math
P\le 24DT2^{-128}+2Tp\le 25DT2^{-128}.
```

From depth $2^{22}$ up, this reaches 1 before $T=2^{102}$. At all those depths, counted in oracle queries, P1 tracks 128-bit key search. In the same count, the table's second row has the leading term $`0.75\,DT2^{-190}`$, close to 192-bit key search, which defines NIST's category 3.

**Honest queries.** These count toward $T$, and grinding puts many at challenge positions. The block proofs below grind 32 bits in each of two or three rounds, so at one proof per block [a century of them makes](../../code/quantum-proofs/depth-bounded-quantum-soundness/sizes.out) at most $2^{59}$ queries, which is within every row. At P1 the count is $2^{58.3}$, which leaves little margin. For these queries alone Theorem 1(b) gives $2^{-8.8}$, and Theorem 1(a) stays under $2^{-20}$ only up to depth $2^{47}$.

Wallets can make far more. At the ceiling of $Q=2^{48}$, wallet proofs with 22 grinding bits make over $2^{70}$ queries, and the P1 bound at depth $2^{62}$ then says nothing about them. It still applies to block proofs, as a type with its own $`T_{\iota}`$ (Section H). The parameters for $T=2^{128}$ are unaffected. [The bounds from one proof layer to the ledger](quantum-layer-ledger-bounds.md) avoid these losses by pricing classical queries separately.

**Hashes inside circuits.** Nullifiers (which mark notes as spent), note commitments and anchors need collision resistance at the lifetime depth. For an ideal hash, the computation in Theorem 1(a) gives $12LT^2p$. At $T=2^{128}$ this is below 1 from 322 bits on, so about 41 bytes are enough. Applying that figure to extracted witnesses is a heuristic, for the reason at the end of Section E.

### Sizes

We size the proofs of [our binary-field proof system](../zero-knowledge/hiding-binary-iop.md), which commits to the trace of a circuit of hash calls, in Reed–Solomon codes analyzed at the Johnson radius. Its Theorem 1 gives the error of every round, and its Section 3.5 covers the wider fields and hashes that we need. The rounds that combine several words into one rely on *mutual correlated agreement*: for all but a few challenges, if the combination agrees with a codeword on a large set of places, then each word agrees with some codeword there. That theorem counts those challenges by Theorem 5.12 of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056), a bound that is also part 2 of the theorem in [our short proof of it](../short-proofs/johnson-correlated-agreement.md).

**What is counted.** For a given shape of proof, [a model](../../code/quantum-proofs/depth-bounded-quantum-soundness/) counts the bytes of the longest proof, and the hash calls, field multiplications, linear constraints and 64-bit words of a circuit that verifies it. The unit costs are those of the protocol.

- A hash call takes one word for each 64 bits of its additions. BLAKE3 has 336 additions of 32 bits and BLAKE2b has 576 of 64 bits, so they take 168 and 576 words, a ratio of 3.4. With inputs, outputs and control words, a call takes 196 words, or 620 to 623.
- A multiplication takes one constraint, and the 3, 4 or 5 words of its product. These go in the spare words beside the calls.
- The transcript has the messages of steps 0 to 11 of the protocol. A circuit that verifies a proof also folds the claims about circuit matrices into one accumulator (Section 4.8 there), which we size for eight circuits of up to $2^{16}$ calls, and the block proof carries it.

On test shapes for BLAKE3 and for BLAKE2b with 32-byte and 48-byte digests, [these counts equal](../../code/quantum-proofs/depth-bounded-quantum-soundness/check_model.out) those of [the prototype with a choice of hash](../../code/short-proofs/blake3-leaf-proof/hashes), apart from the siblings that three-child nodes sometimes let a proof omit. That prototype chains single calls and fills a power of two of them. We count the whole hash, digests that do not fill their last word, and circuits of other lengths by the same rules.

**Search.** We keep a block proof small by wrapping it a few times: each layer verifies the previous one in a smaller circuit. [Our search](../../code/quantum-proofs/depth-bounded-quantum-soundness/sizes.py) starts from a circuit of $2^{14}$ calls and, at each layer, takes the non-hiding shape that costs least to verify, with 30 bits of grinding. It carries on while the circuit keeps shrinking, and the circuit where it stops is the *last circuit*. The block proof proves the last circuit in as few bytes as the search finds, using binary trees under either oracle and grinding 32 bits before each round of openings. The first tree of any of these proofs has at most $2^{30}$ encoded bytes, and each tree after it has at most half as many as its predecessor.

A wallet proof is shaped instead to be cheap to verify in a circuit. It is hiding, with salts twice as long as a digest, has room for 2,048 calls of the row's hash, less those that its masks displace, and grinds 22 bits. Its first tree holds up to $2^{29}$ encoded bytes ($2^{28}$ at P1). In every shape, each round meets the row's round error.

| Parameters | Field element | Oracle, children per call | Last circuit | Block proof | Wallet proof | Calls to verify a wallet proof |
| --- | --- | --- | --- | --- | --- | --- |
| Any depth: $2^{-259}$, 49 bytes | 40 bytes | Whole hash, 2 | 3,459 | 236.2 kB | 271 kB | 3,333 |
| | | Raw, 3 | 2,491 | 220.6 kB | 298 kB | 2,613 |
| Depth $2^{62}$: $2^{-193}$, 44 bytes | 32 bytes | Whole hash, 2 | 2,115 | 140.1 kB | 179 kB | 2,397 |
| | | Raw, 4 | 1,307 | 127.2 kB | 208 kB | 1,606 |
| P1: $2^{-128}$, 32 bytes | 24 bytes | Whole hash, 2 | 1,418 | 52.8 kB | 75 kB | 1,679 |
| | | Raw, 3 | 996 | 48.7 kB | 83 kB | 1,361 |

Circuits are counted in hash calls, to BLAKE2b in the first four rows and to BLAKE3 in the last two. Their raw inputs have 192 and 96 bytes. A whole BLAKE2b call returns 64 bytes, of which the digest is the first part. The last column leaves out the folding of claims, which a merge shares among its children. Where the children fill the input, as in the fourth and last rows, the tag goes in the counter words.

Bounding the depth shrinks the wallet proof as well as the block proof, and cuts the cost of verifying it in a circuit from 3,333 calls to 2,397. The raw oracle takes 7% to 9% more off the block proof by shrinking its circuit, while wallet proofs grow, since their paths have more siblings. All of this gives the inner layers the parameters that Theorem 1 justifies for the outer one. That choice is a heuristic, and it sets the size of the last circuit, and so of the block proof.

Salts save a little more. Over inner layers at $2^{-193}$, a salted outer layer brings the block proof from 140 kB to 132 kB with a window of eight days, and to 127 kB with two hours. With the raw oracle it goes from 127 kB to 118.5 kB and 114 kB.
