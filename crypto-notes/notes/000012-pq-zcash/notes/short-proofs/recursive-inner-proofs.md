# Soundness of the recursive design's four inner proofs

In [Tachyon](../../01-tachyon.md), validators forget old *nullifiers*, the values that mark notes as spent. A note has a different nullifier in each *epoch*, a fixed stretch of blocks, and whoever spends it must prove that none of the past ones appeared on chain ([Chapter 5](../../05-sets.md)). Our [recursive design](../systems/recursive-design.md), which checks sums and signatures inside hash-based proofs that anyone can merge, gives that job to a second proof system, whose proofs its circuits verify. A *history proof* H shows that the nullifiers under a key are absent from past epochs. A *service proof* Sv shows the same for a list of values, so that a *sync service* can do the work for a wallet without holding its key. The design's bounded-depth variant has two more such *inner proofs*, the *wallet proofs* V, for value, and S, for signatures. Its block proof, the final proof that a miner puts in a block, verifies them.

This page specifies all four, as changes to the protocols of our tower design, which stacks four fixed levels of proof. We show that an accepted proof yields a witness, if the attacker is classical and the hash calls that build the proof's trees and derive its challenges are ideal. For each proof, our bound on failure reaches 1/2 at about $2^{128}$ queries, as the birthday bound for the digests does. The design's circuits compute the real hash, which takes them out of this model. So the design assumes extraction, and these theorems are the evidence for that assumption.

## 1. The idea and the results

**One line per epoch.** When an epoch closes, the ledger sorts its values into a Merkle tree. It then writes a *record*, which holds the top of that tree and the hash of the previous record. A value is absent from the epoch if it falls strictly between two neighbors in the tree.

Suppose that we are in epoch 10, and want to spend a note created in epoch 7. The witness for H is a table, of which we use three lines:

| Line | Opens the record of | Which must hash to | And shows a gap around |
|-|-|-|-|
| 0 | epoch 9 | the digest in the statement | our nullifier for epoch 9 |
| 1 | epoch 8 | the predecessor shown on line 0 | our nullifier for epoch 8 |
| 2 | epoch 7 | the predecessor shown on line 1 | our nullifier for epoch 7 |

Each line takes the epoch's number from its record and derives the nullifier from the key. Every line obeys the same constraints, and flags say where a run of lines starts and ends. Lemma 1 shows that however a prover sets the flags, the table must contain an unbroken run like this one.

A service has no key from which to derive nullifiers. So each line of Sv takes any value, shows the gap around it, and hashes it into a running digest. The wallet later proves that its own nullifiers give the same digest.

**The rounds carry over.** [The page on the tower design's protocols](tower-inner-protocols.md), which we call *the tower page*, proves a smaller history proof sound. Its argument uses only the form of the constraints, so it applies to H and Sv too, and what remains is to count the errors again. V and S are likewise the tower's wallet proofs at new sizes, with some new constraints.

A *round error* is the fraction of the verifier's challenges that rescue a cheating prover in one round. It includes the effect of *grinding*, in which the verifier also requires some further bits of the hash to be zero. Theorems 1 and 3 give these bounds:

| Proof | Size | Hash calls to verify | Round error |
|-|-:|-|-:|
| H | 168 kB | 2,797 of BLAKE3 | $2^{-160}$ |
| Sv | 133 kB | 2,264 of BLAKE3 | $2^{-140}$ |
| V | 79 kB | 716 of SHAKE128 | $2^{-136}$ |
| S | 79 kB | 717 of SHAKE128 | $2^{-136}$ |

They rest on our theorems for [the folded opening test](folded-tower-openings.md) and [the polynomial-multiplier test](reed-solomon-polynomial-multipliers.md), which combines the committed Reed–Solomon codewords with random polynomials rather than random numbers. Published Reed–Solomon bounds do about as well for H and Sv. For V and S they give a much weaker guarantee, about 39 bits per round against our 136. Further arguments of ours raise it to between 46 and 55 (Section 5).

**One place for each digest.** To extract a witness, we rebuild the committed tables from the log of hash queries. This works as long as no later query changes what an earlier root stands for. In H and Sv, every hash call carries a tag that gives its position in the proof, and its digest can be used in only one slot of one other position. So a new digest is a danger only if it repeats an older digest with the same tag, or fills that slot in an older query. Each older query rules out at most one value.

After $c$ queries, with round error $\epsilon$, extraction then fails with probability at most

```math
c(\epsilon+\nu)+c^2/2^{257}
```

(Theorem 2). The term $\nu\le 2^{-208}$ pays for an attacker who runs the hash's cipher backward. For V and S together, the bound is larger by $c/2^{256}$ (Theorem 3). Both bounds count classical queries, and Section 5 ends with the figures for quantum ones.

**Where this stops.** The extractor needs the prover's queries, and an outer circuit holds only the verifier's. All four proofs also leave wires uncommitted, and the constraints of H and Sv compute the very hash that derives their challenges. That is the setting of an attack on Fiat–Shamir by [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118), which our theorems do not exclude for real hashes (Section 6). We do not treat completeness, hiding, or what the constraints of V and S mean.

## 2. Statements and constraints

We use the notation of Sections 2, 3 and 7 of the tower page. A *word* has 64 bits, and is read as an element of the field $`K=\mathbb{F}_2(\theta)`$, so addition is XOR. A *quad* is four words, the size of a digest. The challenges of H and Sv lie in an extension $F'$ of $K$, with $q'=2^{192}$ elements. We put $p=2^{-256}$. Other letters are local to their section, and figures in bits are rounded down.

### Where the proofs are checked

The recursive design has [a *cycle* of sixteen circuits](../recursion/self-verifying-proof-format.md), twelve of which verify the cycle's own proofs. Three of the other four verify an inner proof. The circuit `pay` proves a payment and verifies H. A wallet may instead keep a *cache* of proved facts about absence, and pay from it with `val`, which verifies no inner proof. Facts enter the cache through `hs`, which verifies H, and `hv`, which verifies Sv.

In the bounded-depth variant, [the block proof](../recursion/masked-wallet-aggregation.md) verifies V and S, and V verifies H. The constants are the same, so one H serves both variants.

The sizes on this page are those of the 81 kB, 104 kB and bounded-depth variants. The 128 kB and 270 kB variants [rest on simpler coding bounds](self-verifying-proof-coding.md) and resize H and Sv. Theorem 1′, at the end of Section 4, covers those sizes.

### Epoch trees

The trees and records are those of Sections 2 and 3 of [the page on non-spend proofs](../sets/pruned-epoch-nonspend.md). To close epoch $f$, the ledger takes the quads that it stored for that epoch, nullifiers among them. It sorts them as numbers, with word 3 highest, between the sentinels 0 and all ones. In the *epoch tree* over this list, leaf $a$ hashes entries $3a$ to $3a+3$, so that any two neighbors share a leaf. A node hashes four digests or zeros, under another domain. Every hash is one call of TurboSHAKE128, whose permutation is twelve rounds of Keccak ([Bertoni et al.](https://eprint.iacr.org/2023/342)).

A record holds a predecessor, four top digests or zeros, $f$, and a field $\mathrm{lo}$. We use that page's default, the *one-word rule*. Under it $\mathrm{lo}=f$, and the predecessor is the hash of the record of epoch $f-1$, or 0 if there is none.

### The statement and the table

H and Sv have a statement of 54 words: a quad $\mathrm{hist}$, two free words, and eight *ports* $`(\chi_j,\mathrm{lo}_j,\mathrm{on}_j)`$. A port is a quad and two words, and carries one claim to the outer circuit. If $`\mathrm{on}_j=1`$, it claims a run from the record that hashes to $\mathrm{hist}$ back to epoch $`\mathrm{lo}_j`$. The quad $\chi_j$ is the run's key in H, and its final digest in Sv. All 54 words are wires of the outer circuit, which must test that each $`\mathrm{on}_j`$ is a bit, as `pay`, `hs`, `hv` and V do.

The witness is a table of bits $W(i,m,z)$, for line $`i<2^o`$, word $m$ and bit $`z<64`$. H has $o=14$ and 416 words per line, and Sv has $o=12$ and 480. A line has $2^{\pi}$ *positions* for constraints, with $\pi=8$ in H and 9 in Sv. Those below 128 hold constraints over $K$, and we write $(\lambda,q)$ for position $\lambda+16q$. The others hold constraints on bits, or nothing. Appendix A lists them all. H has the same constraints as the tower's history proof.

A line is *live* or *dead*. A live line is a *read* of a quad $g$. Its TurboSHAKE128 calls lead from a leaf, which holds neighbors $`\mathrm{zl}<g<\mathrm{zh}`$, up to a record. The record shows its predecessor $\mathrm{pv}$, and shows $f$ and $\mathrm{lo}$ as bytes 0–2 and 3–5 of a word $\mathrm{pc}$. (Only the hash constrains byte 6.) The line also has a key, and computes one BLAKE3 compression:

- In H, $g$ is the compression of $f$ under the key, with length 32, flags 10 and counter 0. This is the last block of the hash that derives a nullifier.
- In Sv, $g$ is free, and the line computes $\mathrm{out}=\mathrm{kh}(\mathrm{key};g,f)$. This is keyed BLAKE3 on 40 bytes, of which $f$ takes 8, low byte first. A chain of these calls starts from a constant quad $\mathrm{k0}$, [one of the ledger's hashes](../recursion/self-verifying-proof-relations.md) of 0.

The flags $`\mathrm{st}_j`$, $`\mathrm{id}_j`$ and $`\mathrm{en}_j`$ say that the line starts, lies in or ends the run of port $j$. The flag $\mathrm{sa}$ says that its record hashes to $\mathrm{hist}$, and $\mathrm{ct}$ that it hashes to the $\mathrm{pv}$ of the line before. Everything after the last line reads as zero. This forces $\mathrm{pv}=0$ on the last line, and in Sv also $\mathrm{out}=0$, so that line is of use only to H, for a read of epoch 0.

**Lemma 1 (runs of reads).** Suppose that a table meets all the constraints, that the eight words $\mathrm{on}$ are bits, and that $`\mathrm{on}_j=1`$. Then there are consecutive live lines $i_0,\ldots,i_1$, each a read with $g$ and $\mathrm{out}$ as above, such that:

- the record on line $i_0$ hashes to $\mathrm{hist}$, each later record hashes to the $\mathrm{pv}$ before it, and the record on line $i_1$ shows $`\mathrm{lo}_j`$;
- in H, all these lines have key $\chi_j$;
- in Sv, line $i_0$ has key $\mathrm{k0}$, each later key is the $\mathrm{out}$ before it, and the last $\mathrm{out}$ is $\chi_j$.

*Proof.* We first find the run. By constraint (15,2), an odd number of lines have $`\mathrm{st}_j=1`$. Let $s$ be the last of them. By $(j,7)$ it has $`\mathrm{id}_j=\mathrm{sa}=1`$. No later line starts a run for this port, so (15,1) keeps $`\mathrm{id}_j=1`$ up to the first line $i_1\ge s$ with $`\mathrm{en}_j=1`$. There is such a line, since $`\mathrm{id}_j`$ is zero after the table's end. By $(j,5)$ the lines from $s$ to $i_1$ are live, so by (15,0) each has exactly one of $\mathrm{ct}$ and $\mathrm{sa}$. Let $i_0$ be the last of them with $\mathrm{sa}$.

Now (14,1) gives the claims about line $i_0$. The links between lines come from (14,0) with (15,1), and in Sv with (15,4). The keys of H come from $(j,5)$. The claims about line $i_1$ come from $(8+j,5)$, as $\theta^{24}$ is invertible.

Next we check the compression. An adder with operands $x,y$ and result $\mathsf{s}$ has the carry word $\mathsf{k}=\mathsf{s}+x+y$. Its constraints say that bit 0 of $\mathsf{k}$ is zero, and that bit $z+1$ is the majority of $x$, $y$ and $\mathsf{k}$ at bit $z$. So $\mathsf{s}$ is the true sum. With the inputs fixed by (15,6) and (11,7), and the output read by (15,3), these sums make up the compression.

Last, each live line is a read, as in Appendix A.2 of the page on non-spend proofs. Call 0 hashes the leaf and call 14 the record, and selector bits let a short path skip the calls between. Write $`O_{\lambda}`$ for the output of call $\lambda$, and $`\rho_{\lambda}`$ for the XOR of its selectors $`\mathrm{sel}_{4\lambda},\ldots,\mathrm{sel}_{4\lambda+3}`$, with $`\rho_{13}=0`$ and $`\rho_{-1}=\mathrm{live}`$. By $(\lambda,6)$, the exit flag is $`\mathrm{ex}_{\lambda}=\rho_{\lambda}+\rho_{\lambda-1}`$. So it is set at the first $\lambda$ with $`\rho_{\lambda}=0`$, which forces $`O_{\lambda}`$ to equal the quad $\mathrm{tt}$. Each lower call has a selector set, so its output is a quad of the next call's input.

By (15,0), some flag $`\mathrm{e}_a`$ is set, which makes $\mathrm{tt}$ a top digest of the record. Some $`\mathrm{u}_a`$ is set, which makes $\mathrm{zl}$ and $\mathrm{zh}$ neighbors in the leaf. The subtractions $\mathrm{zl}-g$ and $g-\mathrm{zh}$ both end in a borrow, so $`\mathrm{zl}<g<\mathrm{zh}`$. Finally, (11,7) fixes the calls' keys, domains and padding. ∎

The proof uses hash outputs on live lines only. So its links hold for any function in place of the compression, even if the outputs on dead lines, which some constraints do read, are left free.

### What a run means for the ledger

Suppose that $\mathrm{hist}$ is the hash of the true record of epoch $e-1$. No constraint of H or Sv ensures this. The outer circuit ties both $\mathrm{hist}$ and $e$ to an *anchor*, a digest of the ledger's state (Sections 1 and 2 of [the cycle's relations](../recursion/self-verifying-proof-relations.md)). Suppose too that no TurboSHAKE128 call in the run collides with one of the ledger's, or gives 0.

Then, from the record down, every call on a path has its true input. The domains fix where the path ends, so $\mathrm{zl}$ and $\mathrm{zh}$ are adjacent in the sorted list (Lemma 3 of [the page on non-spend proofs](../sets/pruned-epoch-nonspend.md)). The lines therefore read the epochs from $e-1$ down to $`\mathrm{lo}_j`$, and each $g$ is absent from its epoch's tree. For H, this is what `pay` and V need (Lemma 4 there).

The cache takes a little more. It is a Merkle tree whose leaves are zeros and hashes of facts $`(\text{kind},\mathrm{lo}_j,e,\chi_j)`$, and we suppose that its calls and the hash of the ports neither collide nor give 0. A fact of kind H, from `hs`, says that the nullifiers under the key $\chi_j$ are absent. A fact of kind Sv, from `hv`, says only that the quads chained into $\chi_j$ are absent. The kinds must be kept apart, because H accepts any quad as a key, even the end of a chain over spent nullifiers. So the kind is a hash tag, which is constant in each circuit and is kept when caches merge.

One more circuit, `bd`, binds a service's fact to a key. It chains that key's nullifiers from epoch $e-1$ down to $\mathrm{lo}$, at most 928 of them, in eight lanes of [116](../../code/shared/recursive-proof/ledger/src/net.rs). It finds $(\text{Sv},\mathrm{lo},e,\text{end})$ in the cache, for the end of its own chain, and writes $(\text{H},\mathrm{lo},e,\text{key})$. Only `hv` makes facts of kind Sv, and no step extends them, unless someone has the design's *simulation trapdoor*. (This is [the technique of Feige, Lapidot and Shamir](../../08-zero-knowledge.md). The trapdoor is a hash preimage of a public constant, so nobody generates a secret, but whoever found one could forge proofs.)

So the service's chain and the wallet's both have $e-\mathrm{lo}$ steps, and they end in the same value. Walk them backward together. Either their inputs are equal at every step, and the key's nullifiers are absent, or two calls of $\mathrm{kh}$ collide, possibly under different keys. The service therefore relies on the assumption that $\mathrm{kh}$ resists collisions in key and message together. Under that assumption, the fixed start $\mathrm{k0}$ serves only completeness. [The design's end-to-end analysis](../systems/recursive-design-end-to-end.md) and Lean's chain theorem `rec_all` exclude collisions only on chains from $\mathrm{k0}$, and there it serves soundness too.

All of this concerns only the run that Lemma 1 finds for each port in use. Other live lines have free keys, and we claim nothing about them.

## 3. The protocol of H and Sv

The prover commits to its table as Reed–Solomon codewords. A protocol $\Pi$ reduces the constraints to one linear claim about the table, and an opening test checks that claim against the commitment.

### From the constraints to one claim

$\Pi$ consists of the three steps in Section 7 of [the tower page](tower-inner-protocols.md). Step 1 weighs all the constraints by one challenge $\zeta$, and runs a sumcheck on their sum. Step 2 carries the claim back through Keccak's twelve rounds, one *layer* for each, so that their states need not be committed. Step 3 reduces it to one value $w$ of the table's multilinear extension. The prover then sends 32 values $s_c$, and a challenge $\varsigma$ turns these claims about bits into one about the committed 32-bit symbols. Seven *folds* end $\Pi$, each combining the committed polynomials in pairs.

A round has *degree* $d'$ if, for one fixed table, a cheater's error is a nonzero polynomial of degree at most $d'$ in the challenge, so that at most a fraction $d'/q'$ of the challenges erase it. An *eq round* is a sumcheck round with the weight $\mathrm{eq}(r,\cdot)$ factored out.

Where the tower page has 20 variables for line and position, we have $n=o+\pi$, which is 22 in H and 21 in Sv. The orders of variables are in Appendix B. There are three changes.

- **(H1)** The round of $\zeta$ has degree $3\cdot 2^n$. Step 1 has $n+6$ eq rounds, and each layer has $o+4$. So $\Pi$ has 377 rounds in H and 352 in Sv, and the whole proofs have 399 and 372.
- **(H2)** In H only, the message with the $s_c$ and the messages of all $7+4+4$ folds end in a nonce word, and each has 8 grinding bits.
- **(H3)** The opening has the three levels in the table below. The *index mask* $\mu$ has $o-6$ bits, which the verifier tests.

The mask lets a prover pay only for the lines that it uses. When only the first lines are nonzero, the codewords repeat, and $\mu$ says which of a point's low bits are needed to find its column (Lemmas 5 and 6 of [the page on non-spend proofs](../sets/pruned-epoch-nonspend.md)).

### The opening

A *level* commits to polynomials of degree below $k$, on $N=t2^d$ points that form $t$ equal *strata*. A *column* holds the values of all the polynomials at one point. The level's folds reduce them to a single polynomial, which is cut into pieces and committed as the next level. Write $v$ for the value of the current claim. After the folds of level $l$:

1. If $`l<2`$, the prover sends the Merkle roots of the next level. The verifier draws $\zeta'$, and the prover sends the folded polynomial's value at $\zeta'$ and a nonce. If $l=2$, the prover sends the folded polynomial $\mathsf{f}$ itself and a nonce.
2. The verifier draws $\gamma$ and one point in each stratum. Point $`j<t`$ is $\omega(2^dj+x)$, for a uniform $`x<2^d`$.
3. It adds to $v$ the value at $\zeta'$, if there is one, times $\gamma$, and the folded column at each point $j$, times $\gamma^{j+2}$.
4. Cross rounds follow, which are sumcheck rounds in the monomial basis. There are 4 if $`l<2`$, and they are the next level's folds. There are $o-5$ if $l=2$.

Let $y_b$ be the challenge for variable $b$. Let $`\bar{\xi}_b=\xi_b/(1+\xi_b)`$, where $\xi$ is the point reached in step 3 of $\Pi$. The verifier ends by checking

```math
v=\sum\mathsf{f}_Iy^I\cdot\Big[\sum_{e<32}\varsigma^{2^e}\prod_b(\bar{\xi}_b^{2^e}+y_b)+\sum_{(\lambda,P)}\lambda\prod_b(\sigma_b(P)+y_b)\Big].
```

Here $(\lambda,P)$ runs over all the points, each $\zeta'$ included, with their weights. The variable $b$ runs over the bits of the coefficient index at that level.

These are the levels. The last three columns belong to the analysis, which comes next.

| Level | $k$ | Polynomials | Words per column | $t$ | $d$ | Grinding bits at the points | $a$ | $\mathcal{J}$ | $(\varrho,d_1,d_2)$ |
|-|-:|-:|-:|-:|-:|-:|-:|-:|-|
| H, 0 | 106,496 | 128 | 64 | 56 | 16 | 19 | 640,793 | 99 | (24, 143, 2631) |
| H, 1 | 8,192 | 13 | 39 | 36 | 16 | 16 | 147,456 | 135 | (11, 193, 1792) |
| H, 2 | 512 | 16 | 48 | 25 | 16 | 17 | 31,084 | 388 | (10, 589, 4192) |
| Sv, 0 | 30,720 | 128 | 64 | 45 | 15 | 20 | 232,229 | 34 | (7, 50, 273) |
| Sv, 1 | 2,048 | 15 | 45 | 32 | 14 | 16 | 35,734 | 86 | (7, 118, 827) |
| Sv, 2 | 128 | 16 | 48 | 24 | 13 | 18 | 5,800 | 128 | (4, 172, 796) |

### Round errors

The challenges that rescue a cheater form a round's *bad set*, and the round error is that set's density. $\Pi$ is *sound for tables* if, for each fixed table that violates the constraints, every prefix of the transcript has a bad set, and when the challenges avoid these sets, a check fails or the last claim is false.

A commitment need not hold one fixed table. So the analysis picks an *agreement* $a$, and follows all the tables that agree with the commitment on at least $a$ points. We use Theorem 1 of [the folded opening test](folded-tower-openings.md), in its way (iii), with Lemma 5 there. In our letters, it says the following.

Let a level hold $2^R$ polynomials of degree at most $d_0=k-1$. Take $k\le a\le N$ with $a^2>Nd_0$, so that Johnson's bound on the number of such tables is $\mathcal{J}=\lfloor N(a-d_0)/(a^2-Nd_0)\rfloor$. Take integers $\varrho,d_1\ge 1$ and $d_2\ge\max(d_1,\varrho-1)$, with $\varrho a>d_0d_1$ and

```math
\sum_{i\le d_1}(\varrho a-d_0i)(d_2+1-i)>N\sum_{i<\varrho}(\varrho-i)(d_2+1-i).
```

Put $N_0=2d_1d_2+d_1(1+4d_0d_2)\frac{N-d_0}{a-d_0}$. Let $\mathcal{J}^{+}$ be the next level's $\mathcal{J}$, or 1 at the last level. If $\Pi$ is sound for tables, then each prefix of the whole proof has a bad set. Before grinding, its density is at most:

| Round | Density |
|-|-|
| A round of degree $d'$ | $\mathcal{J}d'/q'$ |
| A fold, in addition | $(N_0+d_1(1+N-a))/q'$ |
| $\zeta'$ | $\binom{\mathcal{J}^{+}}{2}d_0/q'$ |
| The points | $((a-1)/N)^t+\mathcal{J}^{+}(t+1)/q'$ |
| The last $o-5$ rounds | $2/q'$ |

An extractor, Ext, maps each accepted transcript with no bad challenge to a witness, which lies in a list of at most $\mathcal{J}$ tables fixed by the first commitment.

The tower page's proof that $\Pi$ is sound for tables asks only that the constraints have this form:

- They are the same on every line.
- A position is empty, or holds 64 constraints $\mathsf{AB}=\mathsf{C}$ on XORs of committed bits, or holds up to nine constraints $`\mathsf{AB}_j=\mathsf{C}_j`$ over $K$, where $\mathsf{A}$ is an XOR of bits. No position holds both kinds.
- Each $`\mathsf{B}_j`$ is a $K$-linear combination of the line's bits, constants, the statement and the outputs of Keccak calls. Each $`\mathsf{C}_j`$ is a $K$-linear combination of the bits of this line and the next.
- The outputs of Keccak calls enter only $\mathsf{B}$, at positions equal to the call's number mod 16, and in the same way for all calls.
- The next line enters only $\mathsf{C}$, and one position holds nothing but a sum over all lines, which must equal a public word.

**Theorem 1 (round errors of H and Sv).** In both proofs, $\Pi$ is sound for tables. With uniform challenges and grinding counted, each prefix has a bad set of density at most $\epsilon=2^{-160}$ in H and $\epsilon=2^{-140}$ in Sv. Ext maps every accepted transcript with no bad challenge to a table that meets the constraints. That table lies in a list of at most 99 for H and 34 for Sv, fixed by $\mu$ and the commitment of level 0.

All this still holds if, before $\zeta$ is drawn, the constraints are changed within the form above, or are given public summands. Only the summands may vary from line to line. They are bits in the constraints on bits, and words in the others.

*Proof.* The constraints of Appendix A have the required form, so we follow the proof of Theorem 4 of the tower page. The first round's weights are $\zeta^J(1+\zeta)^{2^n-1-J}\zeta^{2^nj}$, for $`J<2^n`$ and $`j<3`$. They have degree below $3\cdot 2^n$, and their lowest terms are distinct, so they are linearly independent. Public summands move into the first $v$.

The opening is an instance of the theorem above. Its folds are in the monomial basis, with $R=7,4,4$. Its equations are merged by distinct powers of $\gamma$, absent polynomials are read as zero, and each point comes from its own bits. The mask $\mu$ is sent before $\zeta$, so reading columns through it changes no error (Section 5 of the page on the folded test). Each grinding bit halves a density (Lemma 1 of the tower page).

It remains to evaluate each round, which [a script](../../code/short-proofs/recursive-inner-proofs/levels.py) does in exact arithmetic. For example, H's first points have $19+56\log_2(3670016/640792)=160.00006$ bits. The weakest round of each kind has these bits:

| | $\zeta$ | $\varsigma$ | Folds | $\zeta'$ | Points | Other rounds |
|-|-:|-:|-:|-:|-:|-:|
| H | 161.7 | 162.3 | 160.04 | 162.1 | 160.00 | 182.7 |
| Sv | 164.3 | 155.9 | 158.4 | 165.2 | 140.00 | 184.3 |

None falls below its target. ∎

The points sit exactly on the target because we took each $a$ as large as the target allows. A smaller $a$ helps the points but raises the count of bad challenges at the folds, so it would gain H less than 0.02 bits. Without (H2), the best $a$ would give H 155 bits. Sv has more room: it reaches 143 bits with a list of 72, and 143.8 at best.

Our count of the bad challenges at a fold follows [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056), and their own bound does almost as well. Their Theorem 5.12 allows $\frac{8}{3}(m+\frac{1}{2})^3N^2/d_0$ bad challenges when $a\ge(1+\frac{1}{2m})\sqrt{Nd_0}$ and $m\ge 3$, and [Jo](https://eprint.iacr.org/2026/891) shows that one such count serves all the polynomials at once. With that count in the same opening theorem, and the best $a$, we compute 158.9 bits for H and 143.7 for Sv. The exact form of their bound gives 159.3 and 143.8 (Sections 2 and 3 of [the page on the cycle's coding step](self-verifying-proof-coding.md)).

### What the extractor needs

Ext is deterministic. It starts from $\mathsf{f}$ and works back through the levels, each time interpolating on the points where the folded polynomial agrees with the folded commitment. It reads the hashed messages and the three commitments in full, which span fewer than $2^{26}$ hash calls. It does not read $w$, the opened columns and paths, or any hint that helps the verifier compute. Plain interpolation takes fewer than $2^{42}$ products in $K$ for H, and $2^{39}$ for Sv. With additive FFTs, [an extractor for H](../../code/short-proofs/recursive-inner-proofs/extract_full.out) took $2^{31.4}$ on a full table. Two proofs with the same first commitment and mask may yield different members of the list.

Could the columns in the proof itself be enough? A port in use makes the table nonzero, so its columns are nonzero on at least $a-d_0$ of the agreeing points. Through the mask, one hashed column serves at most $2^{o-6}$ points. So Ext needs at least 2,088 first-level columns for H, where the verifier opens 56, and 3,149 for Sv, where it opens 45. It has to see the prover's queries.

## 4. Hash format and extraction

### The format

Every hash call of H and Sv is one BLAKE3 compression, on a key of 4 words and a block of 8, with length 64 and flags 27. Its counter is the call's *tag*,

```math
\tau=\mathsf{i}+2^{32}\kappa+2^{36}l+2^{40}b+2^{48}C.
```

The fields are an index $\mathsf{i}$, a kind $\kappa$, a level $l$, a block number $b$, and a constant $C$, which is 0x333 for H and 0x332 for Sv. As $`64\tau<2^{64}`$, the call is output block $\tau$ of standard keyed BLAKE3 on a 64-byte message. Of its 8 output words, 0–3 are the *digest*, 4–6 are the challenge, and 7 holds the grinding bits, low first. There are four kinds of call.

**Steps** ($\kappa=1$) hash the transcript. A step has its number as $\mathsf{i}$, and $l=b=0$. Its key is the digest of the step before, or for step 0 a constant FD, a digest of the format that we call the *start string*. Each message starts a new block, and its last step gives the challenge. The statement and $\mu$ fill steps 0 to 6, and give no challenge. The roots of level 0 fill steps 7 to 62 in H, and 7 to 29 in Sv. The value $w$ of $\Pi$ is not hashed.

**Squeezes** ($\kappa=2$) draw the points. A squeeze repeats the $\mathsf{i}$, $l$, key and block of its step, has a number $`b<\lceil t/32\rceil`$, and gives 8 words. Number these words $8b,\ldots,8b+7$. Point $j$ takes field $j\bmod 4$, of $d$ bits, from word $\lfloor j/4\rfloor$.

**Columns** ($\kappa=4$) are hashed in a chain of blocks $b=0,1,\ldots$. The first takes 12 words of the column, as key and block, and each later one takes the previous digest and 8 more. Point $x$ of stratum $j$ reads the column with $\mathsf{i}=2^dj+x'$, where $x'=x\wedge(\mu+2^d-2^{o-6})$ applies the mask.

**Nodes** ($\kappa=5$) hold three quads, the first as the key. In stratum $j$, a node has $\mathsf{i}=2^dj+\text{index}$. Eight children take two tiers of nodes, which use up three bits of $x'$, starting from the high bits at the bottom of the tree. There is a pair of tiers for each $e=0,1,\ldots$ with $h=d-3-3e\ge 0$. With $u=x'\bmod 2^h$, its nodes are these:

| $b$ | Index | Children's $b$ | Children's indices |
|-|-|-|-|
| $2e+1$ | $u$ | $2e$ | $u+2^h\cdot(0,1,5)$ |
| $2e$ | $u$ | $2e-1$ | $u+2^h\cdot(0,1,2)$ |
| $2e$ | $u+2^h$ | $2e-1$ | $u+2^h\cdot(4,5,6)$ |
| $2e$ | $u+5\cdot 2^h$ | $2e-1$ | $u+2^h\cdot(3,7)$ |

The children at $b=0$ are the last blocks of columns. For $d=15$ a stratum ends in one root, number $j$. Otherwise it has two, numbered $`2j+x'_0`$. For $d=14$ each is one more node, with $b=8$ and index $`x'_0`$, which splits bit 1.

The unused words at the ends of messages and columns, and the unused quads of nodes, are *fillers*. A circuit leaves them free. Outside a circuit, a proof is a string: $\mu$, and then the words sent, in the order of calls and slots. Each column comes before its path, and $w$ comes before the $s_c$. The string takes fillers to be 0, except that it carries the quad beside children 3 and 7.

We count [the bytes](../../code/short-proofs/recursive-inner-proofs/sizes.py) and [the calls](../../code/short-proofs/recursive-inner-proofs/levels.py) from this description:

| | Bytes | Calls to verify | Of which steps | Mean grinding, in calls |
|-|-:|-:|-:|-:|
| H | 168,008 | 2,797 | 844 | $2^{19.5}$ |
| Sv | 132,792 | 2,264 | 634 | $2^{20.4}$ |

### What the start string leaves out

FD is a chain of TurboSHAKE128 calls over $o$, each level's folds, $t$ and $d$, the grinding bits, and the terms and adders of Appendix A with their constants. It does not describe the whole format. It omits the borrow constraints, the lanes of the Keccak calls, the terms $`O_{\lambda}`$, the number of words in a line, $C$ and the fields. It also omits the network, the consensus branch, the ledger's rule and the source code. Our theorems do not need these, because the constraints are fixed first, and the outer circuits' digests cover the verifiers.

So formats that one ledger verifies, at any time, must differ in $C$, and any change of constraints, lanes, line width or fields needs a new value. Otherwise two formats share tags. Where FD misses the change they share challenges too, and their bad sets add. The rule is a duty of whoever sets the constants, which no circuit checks. It binds one ledger only. The tower design, a separate ledger, gives 0x332 to its own history proof, under another FD, and to the theorems below such calls are the attacker's queries.

### Each digest has one slot

We treat a step together with its squeezes as one *cell*, and every other call as a cell by itself. A cell's *class* is its tag, or its step's tag, if a verifier can use that tag. Other cells play no part. A *slot* is a quad of a cell's input that is meant for a digest of some class, and we say that the cell *names* that class. For example, the key of step 8 is a slot that names the class of step 7.

**Lemma 2 (layout).** (a) Every tag exceeds $2^{32}$ and determines its fields, and H and Sv share no tag.

(b) Rank columns below nodes and nodes below steps, and rank within each kind by $b$ or by step number. Every class except the last step's has one parent class, of higher rank, and one slot there. So a cell names each lower class at most once, and names no other class.

(c) FD, the statement, $\mu$ and the first roots precede all challenges, and each challenge follows its message.

*Proof.* (a) The fields do not overlap, as $`\mathsf{i}<2^{22}`$, $`l<3`$ and $`b<10`$, and the two values of $C$ differ.

(b) Step $n$ is named by the key of step $n+1$, and block $b$ of a column by the key of block $b+1$. The keys of step 0 and block 0 name nothing. In a pair of tiers, the indices are below $2^{h+3}\le 2^d$, so strata do not meet. A child's index determines its parent's $u$ and its own digit from 0 to 7, and distinct digits go to distinct slots. Root number $\rho$ is half $\rho\bmod 2$ of step $\lfloor\rho/2\rfloor$ of its message.

(c) This follows from the order of the steps. The only value of $\Pi$ left unhashed is $w$, which the $s_c$ determine. ∎

The lemma still holds for the format's classes if one adds, before the roots, a step that names an outside class of lowest rank.

### Extraction

We assume that the tagged calls act as random, although they are keyed by public data or earlier outputs, tagged by counter and read to 64 bytes. [The page on hash modes](../systems/hash-modes.md) discusses this assumption. We allow either of two models:

- In the *compression model*, the random slice of Section 9 of the tower page, a uniform function answers on the cipher states that hold BLAKE3's IV, our length and flags, and $C$. They are a fraction $\nu=2^{-208}$ of all states. The attacker may also make inverse queries.
- In the *whole-call model*, each triple of key, message and output block has 512 uniform bits, and $\nu=0$.

The constraints and FD are fixed before any query. All other hashing is fixed code, or counts as further queries. The *log* lists the cells that anyone has queried.

[A variant on plain, unkeyed calls](plain-hash-calls.md) has its own analysis. Verifying H then [costs](../../code/short-proofs/plain-hash-calls/calls.out) 27% more calls, 3,558, more than the 3,104 blocks of V, and verifying Sv 26% more.

**Theorem 2 (extraction for H and Sv).** Fix H or Sv, with the $\epsilon$ of Theorem 1, and either model. Let all parties together make $c$ classical queries. Except with probability $c(\epsilon+\nu)+c^2p/2$, the following holds at every moment. Each proof that is accepted on logged queries, with any fillers, is read from the log as an accepted transcript with no bad challenge, and this reading never changes. So Ext, given the log, finds a table for the proof's statement.

*Proof.* Answer inverse queries from the log, which costs $c\nu$. A compression's output is $(s+s',s'+\mathrm{key})$, a bijection of the final state $(s,s')$, so it is uniform. Draw all of a cell's outputs at its first query.

Say that an older cell *bars* a value for the new cell's digest. It bars its own digest if it is in the same class, and the content of the new class's slot if it is in the parent class. By Lemma 2(b), each older cell bars at most one value. So the probability that some cell ever draws a barred digest is at most $c^2p/2$. Until that happens, each slot matches at most one cell, and that cell is older than the slot's holder.

To *read* a step, follow the keys back to a step 0 under FD. If that fails, the step has no reading. Otherwise collect the messages and challenges on the way. Then read each point $x$ of each commitment by descending from its root along the tags of $x'$, so that each $x'$ gives one column. A column is 0 if a lookup fails.

This reading ignores fillers, descends in rank, and meets only older cells. So it is fixed before the step's own outputs are drawn, and so is its bad set. The challenge, grinding bits and squeezes then fall in that set with probability at most $\epsilon$. Finally, the chain, paths and column blocks that a verifier checks are matches, so they agree with the reading. ∎

This is the argument of Lemma 4(a) of [the extraction theorem for a short tower](../recursion/short-proof-tower.md), with the reading made explicit. Queries for other formats count as the attacker's, so for H and Sv together the bounds add. Free fillers make a proof in a circuit malleable, which is why we extract for statements and not for strings.

### Inside a circuit

Theorem 2 applies to a proof inside an outer circuit if the outer constraints force the verifier, and the tagged calls in the outer witness are in the log, with the same answers. The design's circuits do not meet the second condition. They compute BLAKE3 with gates, so they accept on the real function, about which Theorem 2 says nothing. This is [the usual gap in recursion](../../07-recursion.md), and the design bridges it by clause (E2) of [its extraction assumption](../systems/recursive-design-end-to-end.md).

The cycle's [*twins*](../recursion/proof-cycle-twins.md) are designed to meet both conditions. They are non-succinct versions of it, made for the analysis, whose verifier repeats the circuits' hash calls as oracle queries. Lean treats such twin circuits, assuming that they pass a mechanical check and that their calls are true and logged (Section 10 there). [The cycle's own verifier](../recursion/self-verifying-proof-format.md) uses counters below 32, far from our tags.

The page on twins imports Lemma 2 as its fact (R3), and uses the last part of Theorem 1. It also handles summands that a prover chooses, which Theorem 2 does not cover, since it fixes the constraints first.

### Other decoding radii

The opening needs just one fact about its folds. In the words of [the page on the cycle's coding step](self-verifying-proof-coding.md), Fact M$`(a,E)`$ says that at most $E$ challenges are bad for a line of words at agreement $a$. Lemma 4(i) there gives it at the cube-root radius, and Lemma 5 for unique decoding. The 128 kB and 270 kB variants size H and Sv for those counts. The constraints and $\Pi$ stay as they are, apart from (H2) in one format. These are the levels, written $(k,t,d,\mathsf{g})$ with $\mathsf{g}$ the grinding bits at the points:

| Proof | $C$ | Levels | Agreements $a$ | Bytes | Calls to verify |
|-|-|-|-|-:|-:|
| H, cube root | 0x335 | (106496, 76, 16, 20), (8192, 55, 15, 18), (512, 46, 13, 15) | 1,389,200; 301,029; 42,389 | 226,832 | 3,721 |
| Sv, cube root | 0x334 | (30720, 61, 15, 19), (2048, 44, 14, 16), (128, 34, 13, 15) | 505,423; 102,216; 21,785 | 172,952 | 2,904 |
| H, unique decoding | 0x337 | (106496, 132, 13, 18), (8192, 127, 10, 17), (1024, 121, 8, 17) | $\lceil(N+k)/2\rceil$ | 354,256 | 5,785 |
| Sv, unique decoding | 0x336 | (30720, 125, 12, 18), (2048, 137, 7, 17) | $\lceil(N+k)/2\rceil$ | 296,704 | 4,850 |

The cube-root formats need no further change. For unique decoding, H omits (H2) and has $7+4+3$ folds, cutting its second folded polynomial by the top three bits of $I$, while Sv has two levels with $7+4$ folds. In steps 1 and 4 of the opening, the last level replaces $l=2$ and has $\log_2k$ cross rounds, 10 in H and 11 in Sv. Each word of a squeeze holds $\lfloor 64/d\rfloor$ fields (four in the format above), and the squeezes are only as many as the $t$ points need. For any $d$, a stratum ends in one root if $3$ divides $d$ and in two otherwise. When $d\equiv2\pmod 3$, each of the two roots is an extra node, with $b=2\lfloor d/3\rfloor$.

**Theorem 1′ (other radii).** Theorem 1, Lemma 2 and Theorem 2 hold for these formats. At the cube root, $\epsilon=2^{-160}$ in H and $2^{-140}$ in Sv, with lists of at most 4 tables. With unique decoding, $\epsilon=2^{-132}$ in both, with one table.

*Proof.* Let Fact M$`(a,E)`$ hold for the number of polynomials left by each fold of a level, and call a fold's challenge bad if it is bad for that fact. Suppose that none is, and that a polynomial agrees with the folded commitment on a set $S$ of at least $a$ points. Undo the last fold. Some pair of tables agrees with the two halves of the commitment on $S$, and its fold is the given table, since the two agree on $a\ge k$ points. By induction, the polynomial is the fold of a table that agrees with the commitment on all of $S$, and interpolation finds it. At most $\mathcal{J}$ tables agree on $a$ points, and only one if $2a\ge N+k$ (Lemma 3 there). This is the conclusion of Lemma 2 of the page on the folded test, which is all that the proof of its Theorem 1 takes from the three ways. So the densities of Section 3 hold with $E/q'$ for a fold. [A script](../../code/short-proofs/self-verifying-proof-coding/rounds.py) evaluates them in exact arithmetic. The points are the weakest round in each format, with 160.00, 140.00, 132.11 and 132.18 bits, the last two under either count of Lemma 5.

In Lemma 2(a) the fields still do not overlap, as $`\mathsf{i}<2^{23}`$, $`l<3`$ and $`b<10`$, and the six values of $C$ differ. The proofs of (b) and (c) do not use the sizes, and $d\ge o-6$ at every level, so the mask acts within a stratum. The proof of Theorem 2 uses only Lemma 2 and the bad sets. ∎

## 5. The wallet proofs

V and S follow Section 4 of [the tower page](tower-inner-protocols.md), and the SHAKE128 format in its Section 9. We use that page's letters. Each commits to $w$ polynomials of degree below $k$, and opens them with [the polynomial-multiplier test](reed-solomon-polynomial-multipliers.md). The verifier draws $r_0+1$ pairs of 64-bit *seeds*, which give each polynomial a multiplier of degree at most $r_0$. The prover sends the weighted sum $g$, the *response*, and later a second polynomial $g_2$, of degree below $k_2=k+127$. The verifier checks both at $t_0$ points, and the analysis uses an agreement of $n_1$ points.

| | V | S |
|-|-:|-:|
| $(m_0,k)$ | (312, 1584) | (288, 1712) |
| Polynomials $w$ | 644 | 596 |
| Points $t_0$ | 26 | 27 |
| $(n_1,r_0)$ | (2225, 208) | (2441, 218) |
| Grinding bits at the points | 17 | 15 |
| Bytes, with the statement | 78,670 | 79,326 |
| Calls to verify | 716 | 717 |

The last two rows are those of [the compiled verifiers](../../code/recursion/masked-wallet-aggregation-layouts/lemma-check/run.out), plus 64 and 32 bytes of statement. The verifier is the tower's, with the changes (L1) to (L4). Item (L5) fills in details.

- **(L1)** The sizes are those of the table. There are $t_0$ strata of $2^{11}$ points, where the tower has 25, so $n_0=2^{11}t_0$. The *glue*, the constraints that join blocks, keeps the layout of the tower's constraints (ii), with other coefficients.
- **(L2)** Each round in the tower page's Appendix A has 4 more grinding bits. The points have those of the table, and the seeds have none.
- **(L3)** V's statement has 64 bytes. Its constraints (iii), which tie words to public values, gain four more: the chaining value of block 0 (words 54–57) equals the statement's last 32 bytes. At $l=3$ the verifier also draws $\gamma_6$, and adds $\gamma_6(\gamma_3,\gamma_4)^i$ times the new constraint $i$.
- **(L4)** In V, the statement, a column key of 172 words and 52 roots fill 25 steps, and the seeds take 21 squeezes. In S, the statement, a key of 160 words and 54 roots fill 24 steps, and the seeds take 22 squeezes. FD covers the shape, consensus branch, gates and glue, and differs between V and S.
- **(L5)** These details are shared with the tower's wallet proofs. In the last five rounds, the multiplier $z_i$ keeps its formula for $`i<768`$ and is 0 above, and absent $`\mathsf{U}_i`$ are 0. The type numbers are 8 for V and 10 for S, and four empty steps follow $g$. A tag has an index of four bytes, a kind of one and a number of two, and points and nodes are indexed across all the strata.

**Theorem 3 (the wallet proofs).** Theorem 1 of the tower page holds for V and S with $\epsilon=2^{-136}$. That is, each prefix has a bad set of at most this density, and an extractor maps each accepted transcript with no bad challenge to a table that meets the constraints. If the seeds are not bad, this table is unique, given the tree, the column key, the seeds and a response that agrees on $n_1$ points.

Theorem 5 of the tower page holds for V and S together. After $c$ classical queries by all parties, extraction fails with probability at most $c(\epsilon+\nu+p)+c^2p/2$. Here $\nu=2^{-264}$ in that page's model, where a uniform function replaces Keccak-f on the format's tagged states and inverse queries are allowed. If instead SHAKE128 is itself random on the inputs with those tags, which FD does not use, then $\nu=0$.

*Proof.* We follow the proof of Theorem 1 there, and first check what it takes from the sizes. There are $2(k-32)$ blocks, 3,104 in V and 3,360 in S, which is below $2^{12}$. Sixteen divides $k$, with $H=k/16$ equal to 99 and 107. Both $k+r_0$ and $k_2$ are below $2^{11}$, as in the tower, and $w\le768$. The $n_0$ points, 53,248 and 55,296, are numbered below $2^{16}$ and so lie in $B$. The proof uses the glue only through its layout, which fixes the weights and degrees of step 1, and through the fact that it is linear in the bits. So (L1) changes no degree but that of $\zeta$.

Only (L3) changes the algebra. In the round that follows $a$ at $l=3$, the error of the claim gains $`\gamma_6\sum(\gamma_3,\gamma_4)^ie'_i`$, where the $`e'_i`$ are the errors of the new constraints. These monomials are new and have degree at most 3, so they cancel nothing and do not raise the round's degree. (L5) changes no term of the sum.

By (L2), a round with $\mathsf{g}$ grinding bits has degree at most $2^{\mathsf{g}-8}$, which gives error at most $2^{-136}$ in a field of $q=2^{128}$ elements. This includes the round of $\zeta$, which has 17 grinding bits and degree $H+r_0-1$, that is, 306 in V and 324 in S.

For the seeds and points, we have $n_1\ge k+3r_0$ and $n_1\ge k_2+r_0$. So Theorems 1(b), 2 and 3 of [the polynomial-multiplier test](reed-solomon-polynomial-multipliers.md) apply, as restated in Section 2 of the tower page. [We compute](../../code/short-proofs/recursive-inner-proofs/levels.py) that the seeds give 137.5 bits in V and 137.4 in S, without grinding. The points give 136.04 and 136.16, with the term $t_0/q$ for merging their tests. The table is read from the fractions of Theorem 1(b), which are unique.

The proof of Theorem 5 takes three things from a format. First, nodes, first steps and first column blocks must show their places. A node's tag holds its height and index, and a first block's tag holds its point. These fit their fields, since indices stay below $2^{16}$, and step and squeeze numbers below 717. A place of this kind means the same in V and S, and the further stratum of S only adds places. A first step shows its format by FD, which differs between V and S by (L4). Second, any other step or block must get its place from the entry that it continues, a rule that does not depend on the sizes.

Third, there is condition (G). It says that, apart from the digest that it continues, a query holds at most one digest for each place in the proof, and none for its own class. (There all steps form one class, as do all column blocks.) A placed step knows its format and number. Count the absorbed data in digests, four to a step. By (L4), root $\rho$ is at position $45+\rho$ in V and $41+\rho$ in S, so a step holds at most four roots, all distinct, and these are nodes. A node holds four children with distinct indices, one height lower. At the bottom, each of its fields is meant for the last block of one column. The columns have 11 blocks in V and 10 in S, as in the tower, so that field serves the same two places as there, and no other field does. So (G) holds, and facts (1) to (4) of that proof follow word for word. ∎

These 136 bits rest on our analysis of the multiplier test. For the same protocol, published Reed–Solomon bounds give a weaker guarantee. Applied to one pair of seeds, they give 38.9 bits per round for V and 39.0 for S. Two arguments of ours get more from them. A product over pairs gives 46 (V′ and S′ in Section 6 of [the page on the folded test](folded-tower-openings.md)). Forgiving the loss of some points gives 55.0 for V and 54.8 for S, with an extractor that list-decodes (the seal's V and S in Appendix F of [the page on the graded tower](graded-tower-seal.md)).

Like Theorem 2, this theorem speaks of proofs that are checked by queries. The block proof checks V and S with Keccak's gates.

**Quantum queries.** Theorems 2 and 3 count classical queries, against which the birthday term sets the level of all four proofs. Against quantum queries the round error sets it. Theorem 1 and Proposition 1 of [graded towers](../recursion/graded-proof-towers.md) extend the extraction to such queries, under that page's conditions (V1) to (V3) and with one format for each $C$. Beside up to $2^{80}$ classical queries, with extraction at the end of the run, their bounds reach 1 at $2^{78.9}$ quantum queries for H, $2^{68.9}$ for Sv, $2^{66.9}$ for V and S together, and $2^{64.9}$ for the formats with unique decoding (Section 6 there).

## 6. Uncommitted layers

[Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) attack Fiat–Shamir for the GKR protocol, which leaves a circuit's inner wires uncommitted, using circuits built from the hash that derives the challenges. They propose countermeasures, and leave their security as an open question. [Fenzi](https://eprint.iacr.org/2026/1838) extends the attack to instances that a program generates. Section 8 of the tower page says more. All four of our proofs have uncommitted wires:

| Proof | Uncommitted | Hashes in its constraints | Challenges from |
|-|-|-|-|
| H, Sv | 12 Keccak rounds, in 16 calls per line | Those calls, and one BLAKE3 compression with its sums committed | BLAKE3 |
| V, S | BLAKE3's wires at 3 of every 4 bit positions | BLAKE3; in V, this includes all the calls of H's verifier | SHAKE128 |

The BLAKE3 call in the constraints of H and Sv lies in no class of Lemma 2. On a live line it has counter 0, and length 32 or 40. On a dead line its IV, counter, length and flags are all 0. But it is still the function that derives the challenges.

The hashes also overlap between one proof and another. The outer proofs of `pay`, `hs` and `hv` draw their challenges from BLAKE3 too. Sv's call is a whole keyed call, of the kind that [the cycle's analysis](../recursion/self-verifying-proof-format.md) treats as random, while H's is only a last block. H's Keccak rounds are the last 12 of the permutation behind the challenges of V and S, and FD is a value of those rounds.

Theorems 2 and 3 exclude the attack only because, in their model, the constraints are fixed gates that never query the random function. For real hashes they do not exclude it. [Arnon and Yogev](https://eprint.iacr.org/2025/329) guard three-message protocols by adding a proof of work to the transform. Our proofs have many rounds, and do not use it.

## 7. Lean, tests and related work

**Lean.** [The Lean development](../../lean/shared/recursive-ledger) proves variants of most of these results. Its hypotheses are mechanical checks. The checks `okAll` and `omOk` read only Lean's text of a verifier; for H as in Theorem 1 they are proved (`okAll_chid`, `omOk_true`), and otherwise they run as compiled code, as does `checkAsk`, which compares that text with an outer circuit. All three are parts of the checks `recAll` and `svOk`, which [pass on the design's circuit files](../../code/shared/recursive-proof/checks.out) at [the test parameters](../systems/recursive-machine-checks.md).

For H and Sv, `know_sound` gives the round errors of Theorem 1, and `list99` and `list34` its lists, with the coding bounds proved in `HiddenFolds.mca_hcChild` and `mca_hcs`. [Built with the cube-root levels](../../lean/short-proofs/self-verifying-proof-coding), the same names give that half of Theorem 1′, at its agreements and with lists of 4. The variants of Theorem 2 are `H_know` and `Sv_know`, in [this page's folder](../../lean/short-proofs/recursive-inner-proofs). The theorem `child_know`, with `child_extract` and `got_one`, carries them to witnesses of an outer circuit whose tagged calls are answered from the log of queries, and gives Lemma 1's run of reads if the flags in the statement are bits. The theorem `bothK` adds the two bounds. In all of these BLAKE3's whole cipher is ideal and $c\le 2^{131}$. Inverse queries are charged $\epsilon$ like any other, so the bound is $(1+2^{-256})(c\epsilon+c^2p/2)$. The conclusion is about the final log, missing columns are erased, and decoding is a relation with no running time. Lemma 1 is `child_srv` for Sv, and a step inside `end_bytes` for H. `HiddenChild.off`, `ServiceTables.off` and `wires0` describe the live and dead lines of Section 6. Under the further checks `firstOk` and `mixAllFirst`, the theorems `firstCoins` and `firstM` give the first half of Lemma 2(c). For H, `firstOk` is a part of `recAll`.

For V and S, `Lf.safeSliceX` bounds the round errors, (L3) included, by another proof of the opening. Its bound is $2^{-132-\mathsf{m}}$, for a margin $\mathsf{m}$ that is read from the circuit files, and $\mathsf{m}=4$ gives Theorem 3's value. The numerical part of its hypothesis holds at the sizes of Section 5 (`shape_V`, `shape_S`). Under the check `okX`, `FTwoLanes.FinSeal` gives extraction for an ideal Keccak-f, with the birthday term $\frac{5}{6}c^2p$ and the factor $1+2^{-256}$ squared. In [another folder](../../lean/systems/trusting-proximity-bound), `TowerLevels.leaf_built` proves the rounds of the multiplier test at these sizes, without grinding, assuming that the tower page's protocol $\Pi_0$ is sound.

Lean does not cover the formats for unique decoding, public summands, Lemma 2(a) and (b) as stated, or the claim that readings never change. It has the whole-call model only for twin circuits.

**Tests.** The theorems concern the protocols as written here, and the mechanical checks and tests tie them to programs. [The constraints of Appendix A](../../code/short-proofs/recursive-inner-proofs/rows.py) have 764 terms and 240 adders in H, and 788 and 344 in Sv.

[The code for non-spend proofs](../../code/sets/pruned-epoch-nonspend) has two provers, a verifier and an extractor for H, as its format of 16,384 rows. Its terms, adders and Keccak inputs [equal those of Appendix A](../../code/short-proofs/recursive-inner-proofs/compare_rows.py), and its proofs have 168,008 bytes. [Its tests](../../code/sets/pruned-epoch-nonspend/child/child.out) accept honest proofs, and refuse false commitments, statements and witnesses. [The extractor](../../code/sets/pruned-epoch-nonspend/child/extractor.out) recovers the table from a prover's log in which columns are spoiled until the agreement is down to $a$, and fails below $k$.

[The recursive design's code](../../code/shared/recursive-proof/inner) proves and verifies H and Sv in all six formats, at [the sizes stated here](../../code/short-proofs/recursive-inner-proofs/times.out). At the Johnson levels it [refuses](../../code/short-proofs/recursive-inner-proofs/faults.out) false statements, and a flipped bit in any word of a proof. On 900 honest and altered proofs at the Johnson and cube-root levels, of which 428 are accepted, [its verdicts equal](../../code/short-proofs/recursive-inner-proofs/lean_agreement.out) those of Lean's text. [Small scripts](../../code/short-proofs/recursive-inner-proofs) test the logic of Lemma 1, Lemma 2 and Theorem 2 at toy sizes.

**Related work.** The sources of the protocols are given on the tower page and the pages on the folded test and non-spend proofs. Counting one barred value per query follows the analysis of tree hashing by [Bertoni, Daemen, Peeters and Van Assche](https://eprint.iacr.org/2009/210). [Chiesa and Yogev](https://eprint.iacr.org/2021/188) tag each Merkle node with its position to get tight bounds for Micali's proofs, and [Herold et al.](https://eprint.iacr.org/2026/016) analyze the effect of grinding on round errors (Corollary 3).

[Bowe and Miers](https://eprint.iacr.org/2025/2031) propose evolving nullifiers, the setting for the service. [Dachman-Soled et al.](https://eprint.iacr.org/2024/1139) and [O'Grady, Meier and Policharla](https://eprint.iacr.org/2026/1987) also spare servers a growing list of spent tokens, and [Soóki-Tóth, Glasz, Kavousi and Seres](https://eprint.iacr.org/2026/832) privately delegate the updating of non-membership proofs.

## Appendix A. The constraints of H and Sv

A line's words are laid out as follows.

| Words | Contents |
|-|-|
| $16\lambda$ to $16\lambda+15$, for $`\lambda<15`$ | The data $`D_{\lambda}`$ of Keccak call $\lambda$, as four quads $`D_{\lambda}[a]`$ |
| From 240 | The quads $g$, zl, zh, tt, pv, nx, pk |
| From 268 | The words pn, pl, pc, ww, sel, fl, id, st, en |
| 280 to 287 | BLAKE3's first state, in which the key is words 284, 285, 282, 283 |
| From 288 | The adders' sums |
| 408 to 415 | The borrows |
| From 404 and from 472 | In Sv, the quads out and nk |

The word fl holds the flags: $`\mathrm{ex}_{\lambda}`$ at bit $\lambda$, $`\mathrm{u}_a`$ at $16+a$, $`\mathrm{e}_a`$ at $20+a$, and live, ct and sa at 24, 25 and 26. The lanes of call $`\lambda<15`$ are pk, $`D_{\lambda}`$, pn and zeros. Call 0 has pl in place of pn, and call 14 has pv and pc in place of pk and pn. For every $`\lambda<16`$, the output quad $`O_{\lambda}`$ is in components 0–3 of $\mathsf{B}$ at all positions $(\lambda,q)$ with $q\le 4$, even where $\mathsf{A}=0$.

Each entry below has the form $`\mathsf{A}\cdot(\mathsf{B}_j)=(\mathsf{C}_j)`$, with components numbered from 0. A prime marks the next line, and $\mathrm{pc}[\ldots]$ keeps the named bytes in place. PK is a constant quad of the ledger, which the Lean theorems take as a parameter. They fix the value of $\mathrm{k0}$, as `KA0`.

| Position | Constraint | Change for Sv |
|-|-|-|
| $(\lambda,a)$, $`\lambda<13`$, $`a<4`$ | $`\mathrm{sel}_{4\lambda+a}\cdot(O_{\lambda}+D_{\lambda+1}[a])=0`$ | |
| $(\lambda,4)$, $`\lambda<14`$ | $`\mathrm{ex}_{\lambda}\cdot(O_{\lambda}+\mathrm{tt})=0`$ | |
| $(\lambda,6)$, $`\lambda<14`$ | $`0=\mathrm{ex}_{\lambda}+\sum\mathrm{sel}_z`$, over the $z$ from $4\lambda-4$ to $4\lambda+3$ with $0\le z\le 51$, plus live if $\lambda=0$ | |
| (14,0) | $`\mathrm{ct}\cdot(O_{14}+\mathrm{nx})=0`$ | Append $\mathrm{key}+\mathrm{nk}$ |
| (14,1) | $`\mathrm{sa}\cdot(O_{14}+\mathrm{hist})=0`$ | Append $\mathrm{key}+\mathrm{k0}$ |
| $(j,5)$, $`j<8`$ | $`\mathrm{id}_j\cdot(\mathrm{key}+\chi_j,\ \mathrm{live}+1)=0`$ | The first quad is 0 |
| $(8+j,5)$ | $`\mathrm{en}_j\cdot(\theta^{24}\mathrm{lo}_j+\mathrm{pc}[3,4,5])=0`$ | Prepend $\mathrm{out}+\chi_j$ |
| $(j,7)$ | $`\mathrm{st}_j\cdot(\mathrm{id}_j+1,\ \mathrm{sa}+1)=0`$ | |
| $(8+a,7)$, $`a<3`$ | $`\mathrm{u}_a\cdot(\mathrm{zl}+D_0[a],\ \mathrm{zh}+D_0[a+1])=0`$ | |
| $(12+a,7)$, $`a<4`$ | $`\mathrm{e}_a\cdot(\mathrm{tt}+D_{14}[a])=0`$ | |
| (11,7) | $`\mathrm{live}\cdot(\mathrm{PK},\ \mathtt{0xab05}\cdot 2^{48},\ \mathtt{0xab04}\cdot 2^{48},\ \mathtt{0xac}\cdot 2^{56},\ 0)=(\mathrm{pk},\ \mathrm{pn},\ \mathrm{pl},\ \mathrm{pc}[7],\ \mathrm{ww}+(1+\theta^{32})\,\mathrm{pc}[0,1,2])`$ | |
| (15,6) | $`\mathrm{live}\cdot(0,\ 32+10\cdot 2^{32},\ \mathrm{IV}_{2,3},\ \mathrm{IV}_{0,1})`$ equals words 280, 281, 286, 287 | Length 40 and flags 27, for 32 and 10 |
| (15,0) | Five components, each $0=\mathrm{live}+x$, where $x$ is $`\sum\mathrm{u}_a`$, $`\sum\mathrm{e}_a`$, $\mathrm{ct}+\mathrm{sa}$, bit 63 of word 411, and bit 63 of word 415 | |
| (15,1) | $`0=(\mathrm{pv}+\mathrm{nx}',\ \mathrm{id}+\mathrm{en}+\mathrm{id}'+\mathrm{st}')`$ | |
| (15,2) | $`\sum_i\mathrm{st}=\sum_j\theta^j\mathrm{on}_j`$, the first sum running over all lines | |
| (15,3) | $0=g+x$, where $x$ has the words numbered $`(396+399,\ 397+398,\ 402,\ 403)`$, a sum meaning the XOR of two words, with the halves of the last two rotated by 16 | $\mathrm{out}$ for $g$ |
| (15,4) | None in H | $0=\mathrm{out}+\mathrm{nk}'$ |

**Adders.** Sum $i$ is half $i\bmod 2$ of word $288+\lfloor i/2\rfloor$. Its constraints are at position $128+\lfloor i/2\rfloor$, with 256 in place of 128 if $i\ge 256$. For the value $\mathsf{s}$ and operands $(x,y)$, put $\mathsf{k}=\mathsf{s}+x+y$. Then, on 32 bits,

```math
\mathsf{A}=(\mathsf{s}+y)\ll 1,\qquad\mathsf{B}=(\mathsf{s}+x)\ll 1,\qquad\mathsf{C}=\mathsf{k}+(\mathsf{k}\ll 1).
```

The sums are wired as in BLAKE3. Let $a_u[t]$ and $c_u[t]$ be sums $8u+t$ and $8u+4+t$, with $t$ taken mod 4. At $u=-1$ they are the halves of words 284–287. Let $b$ start as the halves of words 282–283, and $d$ as those of 280–281. For $0\le u\le 28$ and $`t<4`$, put $e=\lfloor u/2\rfloor\bmod 2$, and work on $b[t+e]$ and $d[t+3e]$:

1. The sum $a_u[t]$ has operands $`(a_{u-1}[t],b)`$. Then $d:=(d+a_u[t])\ggg 16$.
2. The sum $c_u[t]$ has operands $`(c_{u-1}[t+2],d)`$. Then $b:=(b+c_u[t])\ggg 12$.

For odd $u$, the rotations are 8 and 7, and $t$ replaces $t+2$. At $u=28$, the first operands are 0.

For $`u<28`$, a message word $y$ of 32 bits enters by one more sum, with operands $`(a_{u-1}[t],y)`$, which then becomes the first operand of $a_u[t]$. It is the word that BLAKE3 puts at place $8e+2t+(u\bmod 2)$ of round $\rho=\lfloor u/4\rfloor$. In H, only message word 0 enters. Its sum is number $232+\rho$, with $y$ half $\rho\bmod 2$ of ww, and sum 239 has operands $(0,0)$. In Sv every word enters, by sum $256+4u+t$. The message there is $g$, the low half of ww, and zeros.

**Borrows.** For $`i<8`$, position $248+i$ has $\mathsf{A}=x+\mathsf{k}$, $\mathsf{B}=y+\mathsf{k}$ and $\mathsf{C}=y+\delta$. Here $\delta$ is word $408+i$, and $\mathsf{k}$ is the matching word of $\delta$'s quad after a left shift by one bit. The pairs $(x,y)$ run over the words of $(\mathrm{zl},g)$, and then those of $(g,\mathrm{zh})$.

## Appendix B. Orders and bases

Words are little-endian, low half first, and an element of $F'$ is three words. The weights $`r_0,\ldots,r_{o-1}`$ belong to the line $i$, and the rest to the position. The first claim is $`v=\mathrm{eq}(r,47)\sum\theta^j\mathrm{on}_j`$, with eq taken on the position bits, since 47 is position (15,2).

An eq or radix round of degree $d'$ sends $`h_1,\ldots,h_{d'}`$, and adds $\sum(y^e+\varpi_e)h_e$ to $v$. In an eq round $\varpi_e=r$. In radix 2, with weights $1+Y$ and $Y$, it is $Y$. In radix 3, with weights 1, it is $1+Y^e$. Sum and cross rounds send $h_0$ and $h_2$, and take the top variable first.

Step 1 takes the bits of $i$, then of $z$, then of the position, each low first. A layer takes $`\iota_0,\iota_1,i_0,\ldots,i_3,i_6,\ldots,i_{o-1},\iota_2,\iota_3,i_4,i_5`$, where $\iota$ numbers the Keccak calls. It then takes $z_5,z_4,z_3,z_0,z_1,z_2$, and then Keccak's $y$, as its quotient and its remainder by 3. Step 3 folds $64m+z$.

The field $K$ has $\theta^{64}=\theta^4+\theta^3+\theta+1$. Its Cantor basis element $\beta_i$ has constant term 0 for $i>0$, and symbols use the basis $`\mathsf{e}_c=\prod\beta_{2^b}^{c_b}`$.

In the opening, the index $I$ of a coefficient of $X_I$ has the bits $`i_{o-1},\ldots,i_6,i_3,\ldots,i_0,m_4,\ldots,m_8`$, low first. The bits $z_5,m_0,\ldots,m_3,i_4,i_5$ follow, and number the polynomial. A word $u\in K$ of a first-level column holds two values, as $`u=u_0+\beta_{32}u_1`$ with $u_1=u+u^{2^{32}}$. The next level cuts the folded polynomial by the top four bits of $I$.
