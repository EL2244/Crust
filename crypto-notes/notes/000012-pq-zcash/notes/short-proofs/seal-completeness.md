# The 60 kB block proof is complete on every satisfying table

Our hash-based recursion ends in a *seal*, a 60 kB block proof that verifies the last mergeable proof. We assume that an extractor can recover the witnesses below any accepted seal. [A shorter block proof](recursive-backend-block-proof.md), the *terminal*, is an optional further step: it shows in about 15 kB that the seal's circuit is satisfied, and the seal itself is then never made. The terminal's analysis ends with a satisfying assignment, of which our assumption says nothing. How do we reach the witnesses below it?

The idea is to make the missing seal inside the reduction: run the seal's ordinary prover on the assignment, and apply the assumption to the result. The soundness of one proof then depends on the completeness of another. Completeness on honest witnesses is not enough, because the attacker chooses this one. If some strange assignment made the prover fail, the attacker could put it in a terminal, and the reduction would have no seal to show.

Every satisfying assignment extends to a full witness table, with 256 bits left free (Lemma W). On any such table the proof passes unless the prover is unlucky, which for uniform challenges has probability about $2^{-64}$ (Lemma CS), and the free bits let it try again. Lemma W uses a mechanical check of the circuit. Theorem AS gives the reduction, for classical attackers. Its main assumptions are that retries work with the real hash, as we argue they do with ideal ones, and that the extraction assumption covers the reduction itself. It also takes the hypotheses of the terminal's analysis, with the random-oracle heuristic for its layers, and five facts about the program and its files. Signing devices must send no proof and stay off the terminal's idealized hashes, and validators must hold no secret.

## The seal's circuit

We treat two recursions, which share their prover and verifier. One is [the recursive module](../recursion/tower-recursive-module.md) that can replace the fixed stack of proofs in [the tower design](../systems/tower-specification.md), our ledger with four fixed levels of proof. The other is the 81 kB variant of [the recursive design](../systems/recursive-design-specification.md), which checks sums and signatures inside proofs that anyone can merge.

Both use the interactive oracle proof in Appendix G of [the standard-parts design](../systems/standard-parts-design.md), an experimental ledger of ours built on ML-DSA-87 and ML-KEM-1024. We follow that appendix's notation. Its witness is a table $W$ of 64-bit words, read as elements of $K=\mathrm{GF}(2^{64})$. Each *block* of 256 words has room for a BLAKE3 call, a selector that orders the inputs of a Merkle step, and an adder. Their inputs and outputs lie from word 166 on. Fixed *block constraints* check these operations, and the circuit's own constraints connect them. A table is *valid* if it meets both kinds and holds the public input.

The seal uses that appendix's narrow form, with no masking or optional constraints, at the parameters `11,52,1,0,0,1,496; 6,14,36,21; 4,14,14,20 /113,895,4`. They allow $2^{13}$ circuit constraints of each type. Only the first 208 words of the first 1,984 blocks are committed. The circuit's words lie among these, and a table is by definition zero elsewhere. The public input $x$ holds the keyed hash of a *header* $m$:

```math
x=(1,\mathrm{kh}(m),\mathrm{id},\mathrm{rank},0),\qquad m=(\mathrm{id},\mathrm{rank},\mathrm{key},\mathrm{root},\mathrm{acc}).
```

The id and rank name the seal's circuit and its level. The key is a digest of all the circuits, and the root is a digest of the statement about the payments. The *accumulator* $\mathrm{acc}$ is a claimed evaluation of the circuits' matrices, which the recursion has deferred. A validator checks it outside the circuit, by a test called *decide*.

Our starting point is a *decided assignment*, as Lemma 15 of [the terminal's analysis](recursive-backend-block-proof.md) gives it (Lemmas I and Sx of [its composition with the recursion](../recursion/terminal-proof-joins.md)). It consists of a header $m$ with the validator's id, rank and key, whose accumulator passes decide, and a *satisfying assignment* $\mathsf z$, in the sense of Lean's `Ob.Sat`. This gives values to the words from 166 on of the first 1,984 blocks. It holds $x$ in words 168 to 175 of block 0, and meets the circuit's constraints. In every block its selections and its adder are right, and where bit 56 of word 167 switches the call on, the outputs are those of BLAKE3's compression function. If bit 63 is set as well, words 180 to 183 hold the upper 32 bytes of its 64-byte output.

## From an assignment to a table

The prover also needs the intermediate values of each block, and the block constraints apply to blocks that make no call as well. We can fill these in, provided that we overwrite nothing that the circuit reads. In a block, words 166 to 187 belong to the call: counter, control word, message, key, four selected words and output. The adder has words 188 to 192. A *call block* is one in which the circuit's constraints fix bit 56 of word 167 to 1. We check two facts about the seal's circuit.

- It reads only words 166 to 207, and only in committed blocks. The last block that it reads is number 1,925 in the module, and 1,957 in the recursive design.
- It reads words 166 to 187 only in call blocks, apart from words 168 to 175 of block 0, which is not a call block.

[A small program](../../code/short-proofs/seal-completeness/call_blocks.py) parses the circuit file and runs the two tests; they pass for [the recursive design](../../code/short-proofs/seal-completeness/call_blocks.out) and for [the module](../../code/short-proofs/seal-completeness/module.out).

**Lemma W (extension).** Suppose that the circuit passes this check. For every $u\in K^4$, every satisfying assignment $\mathsf z$ extends, on the words that the circuit reads, to a valid table $W(u)$ with $u$ in words 180 to 183 of block 0.

*Proof.* Keep words 188 to 207 of every block, words 166 to 187 of every call block, and words 168 to 175 of block 0. These include all that the circuit reads, so its constraints still hold and the table holds $x$. Put $u$ in its place, and set the other words from 166 to 183 to 0.

The block constraints on the adder read only its own words, which $\mathsf z$ has right. Those on words 180 to 183 apply only when one of bits 57 to 63 of word 167 is set. In a call block they hold by the hypothesis on $\mathsf z$, and elsewhere word 167 is 0, so none sees $u$. The remaining constraints are triangular: each word below 166, and each output word, is determined by the inputs of the call and by earlier words. So we fill them in, block by block. In a call block the outputs come out as $\mathsf z$ has them, and in another block nothing reads them. The blocks that are not committed are zero, which is valid because the block constraints are homogeneous. Any 64 bits are an element of $K$, so no value is malformed. ∎

## From a table to a seal

The verifier refuses a few challenges, for instance to avoid dividing by zero, and a prover may find it convenient to stop at a few more. Call an attempt at a proof *unlucky* if one of the following happens. The list covers both kinds. The challenges named lie in $\mathrm{GF}(2^{192})$, so each is three words.

| Event | Probability for uniform challenges |
|-|-|
| The first challenge $\rho$ is 0, the challenge $z$ of round N1 is one of the 64 roots of the subspace polynomial $s_6$, or one of the 20 sumcheck challenges after round L4 is 0 or 1 | below $2^{-185}$ in all |
| The evaluation point $\zeta$ has 0 as its last word | $2^{-64}$ |
| A search for $g_l\le21$ zero bits (grinding) fails on all of its $2^{g_l+8}$ nonces | at most $e^{-256}$ per search |

A *validator* applies the ledger's rules to the statement, computes the header, decides the accumulator, and runs the verifier of Appendix G. That verifier checks lengths, grinding bits and Merkle paths, refuses the challenges above, and tests two identities: one at $\zeta$, in step 1 of the pinned last level, and the last equation, (b) of G.8. Let $`P^*`$ be the prover that sends the protocol's true polynomials for its table, and takes the least nonce below $2^{g_l+8}$ that passes. Theorem 1 of [the analysis of honest provers](../systems/honest-prover-completeness.md) states completeness for every step of the recursive design, and calls this one the *wrap*. The lemma below writes that case out, for both recursions and with the validator's other checks.

**Lemma CS (completeness of the seal).** Take a statement that passes the rules, an accumulator that passes decide, and any table $W$ that is valid for the resulting header. Unless the attempt of $`P^*`$ on $W$ is unlucky, the validator accepts.

*Proof.* Only the identities need an argument. The verifier keeps a running claim about $W$, and we show that it stays true and that every true message fits its allotted length.

In round N1, write the block constraints as $ab+c=0$. The polynomial $`\sum_p\mathrm{eq}(r,p)\,(ab+c)(Z,p)`$ has degree at most 126 in $Z$, and vanishes at the roots of $s_6$ because $W$ is valid. So it is $s_6R$ with $\deg R\le62$, as the protocol requires. The circuit's product and dot-product constraints add 0.

The sumcheck rounds, of types $\mathrm E_2$ and $\mathrm S$, carry a true claim to a true claim at any challenge. Rounds N4 and L1 add only true equations, since the values sent are true, the linear constraints vanish and $W$ holds $x$.

Round L3 turns a claim on bits into a claim on words. Bit $i$ of a word stands for $\mathsf x^i\in K$, and the prover sends the sum $`s'_i`$ of these bits under weights $\mathrm{wt}$. Squaring is additive and fixes bits, so for any challenges $\sigma_j$,

```math
\sum_j\sigma_j^{2^j}\sum_i\mathsf x^i(s'_i)^{2^j}=\Big\langle W,\ \sum_j(\sigma_j\,\mathrm{wt})^{2^j}\Big\rangle.
```

From here on everything is linear in $W$. The table is zero outside its committed part, so it fits the code, and the message $\mathsf g_1$ fits its 608 words. At the last level, a polynomial $f$ of degree below $k=496$ is folded by four challenges $\vartheta_b$ into a polynomial in $Y=s_4(Z)$, where $Y$ has degree $\mu'=16$. The point $\zeta$ lies outside $K$ and so has degree 3 over it. Hence we can write

```math
e=f\cdot\prod_b\Big(\frac1{1+\vartheta_b}+s_b\Big)=e_0+e_1\zeta+e_2\zeta^2
```

for polynomials $e_i$ over $K$ of degree below $k+\mu'-1$. The message $\mathsf g_2=e_0+e_1Y+e_2Y^2$ then fits its $k+3\mu'-1$ words. The verifier tests it with the map $\Lambda$ from D5 of [the pinned last level](../recursion/pinned-folding-level.md), which sets $Y=\zeta$ and so agrees on $\mathsf g_2$ and $e$. The test is therefore identity (3) there: the fold of $f$ has the value $\prod_b(1+\vartheta_b)\cdot\Lambda(e)$ at $\zeta$.

The queries add only true equations. Encoding is linear, so an opened column folds to the value $V_j$ of the folded row at $\tau_j$, and $`\mathsf g_1+\sum_iz_iU_i`$ vanishes there. Since $\tau_j$ lies in $K$, the coordinates $\nu_i$ that the verifier computes are the values $e_i(\tau_j)$, so $\mathsf g_2$ has the value that step 2 expects. Each term of that step's claim is then a sum of products of two multilinear tables, in the index $i$ of a row and the high bits $p''$ of a coefficient's index, because $`X_{p'+\mu'p''}=X_{p'}\cdot X_{p''}(Y)`$. A term that is free of $i$ picks up the factor $\Pi$ in the rounds on $i$. So the last rounds end in equation (b) of G.8. Throughout, the verifier divides only by constants, by factors of $s_6(z)$, by sumcheck challenges after round L4, by $1+\vartheta_b$ and, for the $\nu_i$, by the determinant of the basis $1,\zeta,\zeta^2$. All of these are nonzero, since the attempt is not unlucky. The verifier computes the matrix evaluations $v_1,v_2$ itself. ∎

## Trying again

Under Fiat–Shamir the challenges depend on the table, so an attacker can search for an assignment on which a fixed attempt is unlucky. By varying words that the circuit does not read, it finds one in about $2^{64}$ attempts of about $2^{22}$ hash queries each. This is the search of Proposition 1 in [the analysis of honest provers](../systems/honest-prover-completeness.md), and its $2^{86}$ classical queries are well below the $2^{128}$ at which we aim. So the reduction must be able to retry. Other nonces redraw the challenges after the first search, $\zeta$ among them, but not $\rho$ and $z$. Barring a collision, a fresh $u$ changes the first Merkle root, and with it all the challenges. The reduction draws $u$ after $\mathsf z$ is fixed.

**Assumption (Cb).** Let an efficient machine, beside the devices, output a decided assignment. Except with probability $\epsilon_b$, the attempt of $`P^*`$ on $W(u)$ is unlucky for at most half of all $u$.

This is a heuristic about the seal's own hash. For evidence, treat the proof's keyed hashes as independent random oracles, one for each class of key, as in Appendix H.1 of [the standard-parts design](../systems/standard-parts-design.md). In that model more is true than (Cb) asks: for almost all oracles, no assignment at all defeats more than half of all $u$. The argument follows Theorem 2(c) of the analysis of honest provers, which treats salted provers.

In the model, validity does not depend on the oracles. Fix a valid table apart from $u$, and run $r=2^{19}$ attempts on independent uniform $u$, revealing the oracles as they are queried. The words $u$ are the first four coefficients of one row, so they add to that row a polynomial of degree below 4, whose values in any four columns are independent and uniform. The earlier attempts hashed fewer than $2^{39}$ leaves, so they have hashed all of this attempt's first four leaves with probability at most $(2^{39}\,2^{-64})^4=2^{-100}$.

Otherwise take a leaf among the four that they have not hashed. It names its index, so it is the only such query in its own tree. From it a path of hashes leads up to the root and along the transcript, and each takes the digest before it as input. Reveal the rest of the first tree before the path. Each digest on the path is uniform apart from at most 21 ground bits, and each hash on the path has a class of its own, if the nonces of one search count as one hash. So an earlier query can meet at most one of them, and does so with probability at most $2^{-235}$. An attempt makes fewer than $2^{30}$ queries, so the whole path is new, except with probability $2^{49}\,2^{-235}=2^{-186}$. The challenges are then uniform. So whatever the earlier attempts did, this one is unlucky with probability below $2^{-63.9}$.

All $r$ attempts are therefore unlucky with probability at most $2^{-63.9r}$. Under oracles that make more than half of all $u$ unlucky for this table, that probability is above $2^{-r}$, so such oracles are a fraction below $2^{-62.9r}$. A table has $208\cdot1984$ committed words, $x$ among them, so there are fewer than $2^{2.65\cdot10^7}$ tables, while $62.9r$ is above $3.29\cdot10^7$. By a union bound, $\epsilon_b$ is below $2^{-6\cdot10^6}$ in this model. The bound does not count the machine's queries, so it holds for classical and quantum machines of any size. [A script](../../code/short-proofs/seal-completeness/retries.py) computes the figures of this section.

## The reduction

The *extraction assumption* of [the recursive module](../recursion/tower-recursive-module.md) says that a feasible extractor, with no signer's key and no new signature, outputs a finite acyclic graph of witnesses for its circuits below every accepted proof, except with small probability. For the recursive design we use its counterpart for block proofs, (E) in [the end-to-end analysis](../systems/recursive-design-end-to-end.md). Such assumptions are [usual for recursion](../../07-recursion.md). [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) and [Hall-Andersen and Nielsen](https://eprint.iacr.org/2022/542) prove barriers to recursion from random oracles alone, and [Fiore and Nitulescu](https://eprint.iacr.org/2016/112) show that extraction can fail beside some signing oracles.

Theorem 11 and Lemma 15 of [the terminal's analysis](recursive-backend-block-proof.md) replace the terminal by an ideal check, which accepts a *stamp* (a proof with the values that it covers) only when handed a decided assignment. They use the random-oracle heuristic once for each of the terminal's two or three layers, and once more if it hides the accumulator and proves decide. Call an event *public* if a feasible test decides it from chains, verdicts and the parties' visible messages, without reading a witness or a seed or querying the terminal's idealized hashes. We grant the heuristic case by case, here for the terminal's own circuits and one such event.

Before these steps we move all provers into the attacker, including the *hosts*, the untrusted computers that drive signing *devices*. This does not change the probability of a public event. Only the devices stay outside, as oracles that keep their seeds. With the seeds inside, the extractor could sign, and an extracted signature would not show that a spend was approved. Assumption (apart) of the terminal's analysis says that devices neither send proofs nor query the terminal's idealized hashes, and that validators hold no secret and use those hashes only for the terminal. That page's (E′) is (E) for the circuits, key and devices under the terminal, and it is the form of the extraction assumption that we use.

Five facts tie the argument to a program and its files. They are matters for testing, under each *circuit digest*, the hash that fixes circuits and verifier, so the list of allowed digests is trusted.

- **(t1)** The validator's code accepts whatever the validator of Lemma CS accepts, on unusual tables too.
- **(t2)** The terminal imports the circuit that the seal's verifier loads, with the protocol's block constraints, and forms the header with the validator's id, rank, key and hash.
- **(t3)** The terminal compares the accumulator with the value that decide computes.
- **(t4)** The terminal and the seal have the same rules for the root and the list of payments.
- **(t5)** The check of Lemma W passes.

For (t1), our prover and verifier ([recursive design](../../code/short-proofs/seal-completeness/sealing.out), [module](../../code/short-proofs/seal-completeness/module.out)) sealed and accepted 120 valid tables in which over 18,000 words that the circuit does not read were drawn at random, while the words that it reads kept their honest values. They refused 120 tables with one word broken. The module's runs leave the accumulator unchecked, and no run tests which rare challenges the code refuses. [The programs that import the circuit into a terminal](../../code/short-proofs/recursive-backend-block-proof/cycle) have tests for (t2) and (t3).

**Theorem AS (accepted seals).** Fix one circuit digest, and assume (t1) to (t5), (Cb) and (apart). Take the hypotheses of Theorem 11 and Lemma 15 of the terminal's analysis, and grant their heuristic steps, with total error $\epsilon$. Let a feasible classical attacker, who sends the devices only the requests that (E′) allows, cause a public event with probability $\eta$, in a game that stops after $n_s$ accepted stamps, on a chain that it names and that spans no upgrade. Then there is a feasible machine $\mathcal{M}$ of the class that (E′) covers, such that with probability at least $\eta-\epsilon-n_s(\epsilon_b+2^{-128})$ the event holds in its run and it outputs, for each stamp of that chain, a seal that a validator accepts, with the stamp's header $m$. If the extractor of (E′) fails on $\mathcal{M}$ with probability $\epsilon_E$, then with probability at least $\eta-\epsilon-n_s(\epsilon_b+2^{-128})-\epsilon_E$ the event holds and the extractor outputs a graph of witnesses under each $\mathrm{kh}(m)$.

*Proof.* Take an accepted stamp and the assignment $\mathsf z$ that the ideal check was handed. By (t4) the statement passes the validator's rules and has the same root. By (t2) and (t3), $\mathsf z$ is a decided assignment for the header that the validator computes. By (t5) and Lemma W it extends to valid tables $W(u)$, and by Lemma CS and (t1) every attempt of $`P^*`$ on them that is not unlucky gives an accepted seal. This is the hypothesis of Lemma (parties) in the terminal's analysis. That lemma builds $\mathcal{M}$, which runs the simulator of the heuristic steps and, at each acceptance, before it releases the verdict, runs $`P^*`$ on up to 128 independent uniform $u$. After the last heuristic step no hash is ideal: $\mathcal{M}$ samples the terminal's slices for itself, the calls in $\mathsf z$ are real, and $`P^*`$ runs the real BLAKE3. Here $\epsilon_b$ is the largest value for $\mathcal{M}$ stopped at any one acceptance. The second claim is a union bound, with $\mathcal{M}$ made to output nothing if a seal is missing. ∎

The machine $\mathcal{M}$ is more than an ordinary attacker on a ledger with seals. It samples the terminal's oracles, runs hosts and provers, and asks devices about chains of its own making. It outputs its seals beside the chain, whose blocks are bound to the terminals. The extraction assumption puts no number on $\epsilon_E$, so we have none for the whole reduction. A chain that spans an upgrade needs (E′) for its digests jointly, and (Cb) and the five facts for each.

**In Lean.** From this point, the theorems `short_module` and `short_stamp` in [the composition's Lean folder](../../lean/recursion/terminal-proof-joins) carry the argument on, for the module and for the recursive design. Their hypotheses include what extraction is meant to deliver: per accepted stamp, a header $m$ with its root, and linked satisfying assignments, one of them under $\mathrm{kh}(m)$. Attached to each assignment are its circuit and the fact that the steps read from it obey the rules if its children's steps do. The circuits carry one set of trapdoor constants, and headers have 129 to 256 words, or also 10 to 16 for those inside the assignments of `short_stamp`. From these and the other hypotheses of each design's [end theorem](../recursion/terminal-proof-joins.md), the theorems deduce the ledger's safety, regardless of which check the block proof passed. Two things are set aside: hash collisions and preimages of zero, some within the conclusion and some by hypothesis, and an assignment that contains the simulation trapdoor of its circuit, which is a break only if the circuit is among the design's. The theorems also take it as given that no transparent coin or mint is used twice, and they treat any spend whose signature verifies as approved. `short_module` also assumes that the statements to which the steps refer meet the ledger's relation with signatures that verify, and `short_stamp` that their signature rows verify. The module's steps for quorums of three or more enter by a separate theorem, `sgt_enters`, which is not composed with `short_module`. The proofs of Lemmas W and CS and of Theorem AS are on paper.

## Can we do without (Cb)?

The assignment contains the header and proof of the seal's *child*, the mergeable proof that it verifies. We could extract from the child instead, if the extraction assumption applies to accepted proofs of both circuits that the seal admits. The module's does. For the recursive design, (E) speaks only of block proofs, so this route must assume extraction from mergeable proofs too, as Section 7 of [the proof format](../recursion/self-verifying-proof-format.md) does.

Then $\mathcal{M}$ can first check the child outside the circuit. If it passes, we extract the child's graph and put $\mathsf z$ on top. We need $`P^*`$ and (Cb) only for a child that the circuit accepts and the direct check rejects.

Lemma 3 of the proof format says when that can happen. If the circuit is correct, a decided assignment holds a header collision, a fold with a bad challenge, or a child that passes $\mathrm{Check}^{\circ}$, which is the direct check without its test on the child's rank. So if nobody finds a header collision or a bad fold, and extraction is assumed for all objects that pass $\mathrm{Check}^{\circ}$, we get the graph of witnesses in Theorem AS without (Cb). The fold's challenges come from the recursion's own hash, which none of the terminal's steps idealizes. This is Route 2 in Section 6 of [the commit-first block proof](commit-first-block-proof.md).

We could also assume the graph outright. *Assumption* $(A_R)$ says that a machine which outputs such a pair $(\mathsf z,m)$, beside honest devices, has an extractor for a finite acyclic graph of witnesses under $\mathrm{kh}(m)$. We do not know whether this follows from the extraction assumption alone.

## When devices reply with proofs

The recursive design has an option for [signing and proving in either order](../../goals.md#r6), in which [a device signs by making a proof](../signing/signer-proof-payments.md). Its prover, verifier and decide are unchanged. Its validator computes the root from other words and adds rules on the statement, and the terminal must do the same, as in (t4). So Lemma CS holds as it stands, Lemma W holds if this option's seal circuit passes the check, and the Lean theorem is `short_paid`. It has hypotheses of the same kind, and takes what a device's proof shows as one more.

The seal's check takes some values from its caller: the digests of the statements about value, the digests that devices sign, and the extra pairs of the `cc` option if it is on (Appendix A of [the specification](../systems/recursive-design-specification.md)). The ledger must derive them from chain data. Extraction needs its own form.

**Assumption (extraction, either order).** Take a machine of the same kind as $\mathcal{M}$, beside devices that keep their seeds and reply with public keys and proofs. A feasible extractor, with no signer's key and no new reply, outputs a finite acyclic graph of witnesses for this option's circuits below every accepted proof.

One step remains open. Since replies are now proofs, they fall outside (E), Assumption (apart) and Lemma (parties). We have not shown that the reduction can run the hosts while these devices stay outside, as Theorem AS requires.
