# Graded towers of hash-based proofs: the lower levels, and tickets

A block can carry one hash-based proof in place of a thousand. Wallets prove their payments, aggregators prove that they have checked the wallets' proofs, and one last proof vouches for the aggregators'. How much security does such a fixed stack, a *tower*, keep?

[The short tower](short-proof-tower.md) answers one level at a time. It idealizes that level's hash, and turns an attack on the level into an attack on the one below. But its proof is made for the top level, which tags every hash input with its exact position. And its quantum figures assume caps on the number of proofs that honest nodes ever check.

Here we prove the same step, against quantum attackers, for the three lower levels of [the tower design](../systems/tower-specification.md), which stacks four in all. The hypotheses are that the interactive proofs are sound round by round and that the circuits are correct, are fixed in advance and force the hash inputs laid out in Section 5. Looser hashing turns out to cost next to nothing. With an ideal hash, 256-bit digests and an error of $2^{-132}$ per round, each level's loss reaches 1 at $2^{128.4}$ classical hash calls, as the top's does (Theorem 1 and Proposition 1).

We then sketch how proofs of work, called *tickets*, can replace most of the caps. Last, we estimate what a whole tower keeps when its soundness errors are *graded*, that is, smaller at the lower levels. Joining the levels takes a heuristic. Given that, our bound on creating value reaches 1 at about $2^{127}$ classical calls, if the reductions' time is not charged. With all four levels, and under the rules, loads and assumptions of Sections 7 and 8, the quantum bound reaches 1 at a budget of gates worth $2^{58}$ to $2^{63}$ Keccak calls, and it is weak at any budget.

## 1. The tower and the ideas

### The levels

Every level is an interactive oracle proof, compiled by the BCS transform of [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116). The prover commits to columns of data in Merkle trees, derives each challenge by hashing the transcript so far, and opens a few columns. Round-by-round knowledge soundness says that an accepted transcript with no bad challenge yields a witness, and the *round error* $\varepsilon$ bounds the probability that one try at a challenge gives a bad one. It includes the effect of *grinding*, in which the prover must find a nonce that makes some output bits vanish. A *mode* is one level's way of calling its hash. [Chapter 7](../../07-recursion.md) has the background on recursion.

| Proof | What its circuit checks | Hash | Graded round error |
| --- | --- | --- | --- |
| *top* | batches | BLAKE2b | $2^{-132}$ |
| *seal* | wallet proofs | BLAKE2b | $2^{-132}$ |
| *batch* | wallet proofs | BLAKE3 | $2^{-136}$ |
| wallet proof | one fact that the ledger needs, an *item* | SHAKE128 | $2^{-136}$ |
| *history proof* | that a note has stayed unspent | BLAKE3 | $2^{-160}$ |

A payment has two wallet proofs with different circuits, or *shapes*, and one of them verifies a history proof. At depth 1 a block posts the wallet proofs themselves. At depth 2 it posts a seal, and at depth 3 a top over batches. "The tower" alone means depth 3, or four levels with the history proof. The page on [the graded tower and the seal](../short-proofs/graded-tower-seal.md) gives the protocols.

From here on a *query* is quantum and a *call* is classical. *Bits* means $\log_2$ of the budget at which a bound in the ideal model reaches 1, rounded down.

### Reading a chain that has no step numbers

An extractor keeps the oracle's entries, its inputs with their outputs, and reads a proof backward from a digest. Take a transcript that is hashed as a chain from a fixed value $y_0$:

```math
y_1=f(y_0,m_1),\qquad y_2=f(y_1,m_2),\qquad y_3=f(y_2,m_3).
```

To learn which transcript the challenge $y_3$ answers, we take $y_2$ from its input and look up the entry that output $y_2$. That gives us $m_2$ and $y_1$, and we go on to look up $y_1$.

Against quantum queries, we need to know in advance which outputs of a new entry would disturb this reading. If each input carries its step number, that is easy. An entry for step 2 can answer only the look-up of $y_2$, and what is sought there was settled at step 3. But the batch's steps are not numbered. A new entry might serve anywhere in the chain, and the digests that we look up would then depend on that very entry.

The circle is only apparent. The reading is deterministic, so until it first asks for the new entry's digest, it goes exactly as it did without the entry. The outputs that matter are therefore the digests that we look up *without* it. [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) use this observation for one untagged oracle, and Section 3 builds on it.

Against classical calls, a plain count would give twice the birthday bound, since a new output must avoid two digests for each older call: the one in its input and the one that it output. A rule of [Bertoni, Daemen, Peeters and Van Assche](https://eprint.iacr.org/2009/210) wins the factor back. Sort the calls as they arrive. If a call extends a known chain from $y_0$, the digest in its input is already accounted for, and only its output need be avoided. Any other call is a dead end, and stays one as long as no known chain reaches the digest in its input. Either way the call bars one digest, and $c$ calls lose about $c\varepsilon+c^2/2^{257}$.

### Why grade, and why tickets

The reduction that removes one level is the attacker on the next. It runs the original attacker, simulates the oracle for everyone and decodes proofs, so it has a larger budget than the attacker had. With $q$ queries a level loses about $4q^2\varepsilon$, and each doubling of the budget takes two more bits of round error to offset. That is why the errors in the table shrink on the way down.

The attacker can also inflate the reduction on purpose. A junk proof is much cheaper to send than to check, and the reduction must run every check that honest nodes would. So we charge the attacker for each bit that it sends, and let nodes check a top or seal that arrives outside a block only if it comes with tickets. Each kind of ticket has a price in queries. Lemma 9 shows that, with BLAKE2b ideal, even a quantum attacker must pay nearly the sum of its tickets' prices, less a fixed allowance. Theorem 6 sketches the resulting bound on the reduction's time. Consensus does not enforce these relay rules, and caps remain on mined headers and on honest work.

### What a whole tower keeps

Our test case is supply integrity, that no value is created. Adding the classical losses of all levels to generic bounds on collisions, with no charge for the reductions' time, leaves 127.1 bits at depth 3 (Section 6).

Against a quantum attacker we charge that time too. The budget is all of the attacker's gates, classical ones included, in units of one Keccak call. Take blocks of 500 payments, 32 honest attempts at each block's proof, and no tickets on wallet proofs. We count what it takes to make, check and decode each proof, and compute 60.0 to 63.4 bits at depth 3, and 62.3 to 64.4 at depth 2. The ranges run over guessed prices of a hash in gates, and over whether the attacker calls the hash or the cipher inside it. If the reductions pay for explicit circuits for the ciphers, the least values fall to 58.0 and 62.0. Relaying without tickets would cost over ten bits.

These quantum bounds are weak, because the reductions pay for all the honest proving, checking and decoding, over an assumed 50 years, even if the attacker does nothing. They never fall to $2^{-20}$. At a quarter of the textbook price of a hash, they allow even an idle attacker a success probability of about $2^{-10}$ at depth 2, and about $2^{-5}$ at depth 3, or $2^{-4}$ with explicit circuits. Sections 7 and 8 give the rules and assumptions behind them. The round errors themselves rest on our results on Reed–Solomon codes, which Section 9 names.

## 2. What we take from the short tower

This section recalls the model and the results of [the short tower](short-proof-tower.md), which explains them at more length. Put $p=2^{-256}$. The letters $a,b,d,h,i,j,l,o,u,x,y$ are reused freely, and so is $e$ outside counts of gates.

### Worlds and runs

Our hashes are built on ciphers, which an attacker can run backward and which the ledger also uses as ordinary code. So we idealize a cipher only on the inputs that one mode uses. Let it have $N$ states. A *slice* $\mathcal{X}$ of density $\nu$ is an ordered set of forward points (key, state), at most $\nu N$ for each key, and $f$ is a uniformly random function on it. The *world* $\mathsf{W}$ answers a point of $\mathcal{X}$ by $f$, and a backward point by its least preimage under $f$, if there is one. A fixed *background* cipher $E^{\circ}$ answers everything else.

All parties together hold quantum registers and a classical *history* that only grows. The possible histories form a tree, and a *frontier* is a set of its nodes of which none extends another. A *$`(q,c)`$-run* makes at most $q$ queries and $c$ calls on each branch, whatever the answers. Both are *steps*, and $Q=q+c$. Forward steps off $\mathcal{X}$ are free.

Two runs differ by a sum of one-step errors, each *taken* on a state of one run and *carried* to the end by the other. We sort the errors into *groups* of orthogonal vectors, such as those of the $j$-th queries of all branches. Squared norms add within a group, and norms add over groups. We write $`P\preceq_{d,h}P'`$ for $\sqrt{P}\le d+\sqrt{P'+h}$. Both indices add along a chain of such relations.

### The compressed oracle

The compressed oracle of [Zhandry](https://eprint.iacr.org/2018/276) keeps, in superposition, a database of the points of $f$ that have been touched. It has a register for each *cell*, which is a single point or a *wide cell*, a fixed set of points that are read together. The register holds a value or the empty symbol $\bot$. Let $\varphi$ be the uniform superposition of the values, and let $S$ swap $\varphi$ and $\bot$. A query $O$ then becomes $U=SOS$. A call becomes $`\mathrm{Rec}\,S`$, where $\mathrm{Rec}$ moves the value to the history and halts on $\bot$.

The called entries form $H$ and the others form $D$. Their union $Z$ is the *record*, and $Z'$ is the record apart from the cell that a step addresses. A vector is *valid* if it is orthogonal to $\varphi$ in that cell, as the states of an exact run are. A run is *$`\delta`$-valid* if it is within $\delta$ of valid vectors before each group of steps. One step moves little amplitude into or out of a set $L$ of values of density $d$, which we identify with its projector.

- **(N1)** $L(U-O)$ and $(1-L)UL$ have norm at most $\sqrt{8d}$.
- **(N2)** $L(S-1)$ and $(1-L)SL$ have norm at most $\sqrt{2d}$.
- **(N3)** Within $\delta$ of valid vectors, $L(U-O)$ and $L(S-1)$ give at most $2\sqrt{d}$ and $\sqrt{d}$, times $1+2\delta$.

*Pinching* on $L$ removes that movement altogether. It replaces $U$ by $LO+(1-L)U(1-L)$, and $S$ at a call by $L+(1-L)S(1-L)$. [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166) use this step to extract while a quantum attacker is still running.

A *look-up run* answers backward steps by searching $Z$ in place of $f$. A *plain run* may also have steps that are diagonal in $Z$, such as measurements of it. Its calls cannot take more out of $D$ than its queries put in: $(\ast)$ the weights $b_i$ of "call $i$ finds its cell in $D$" sum to at most $q$.

**Lemmas 1 and 2 of the short tower.** For uniform $E^{\circ}$, and counting all steps, a run in $\mathsf{W}$ and the same run on an ideal cipher are related in both directions by $`\preceq_{2q\sqrt{\nu},c\nu}`$. For any $E^{\circ}$, the look-up run is within

```math
\delta_0=\delta_0(\nu)=\sqrt{32\nu}\,\min\left(Q,\;q+\sqrt{(q+1)c}\right)
```

of the exact run, and at $q=0$ their distributions are within $c\nu$.

We need three remarks on the proof of the second lemma.

- **(X1)** It uses $E^{\circ}$ only as a source of fixed answers, so any pair of functions can be the background.
- **(X2)** Points $u$ of one key may share a cell. Each of its terms has the middle factor $L_uS(1-L_u)$ on the cell of $u$, and $L_u$, the set of values that give $u$ the queried output, still has density $1/N$.
- **(X3)** The bound $\delta^{\circ}=Q\sqrt{32\nu}$ is taken step by step, so it holds whatever further steps the two runs share.

### Formats and boxes

A *format* $(\mathsf{P},\mathsf{V})$ is a compiled proof system, described by its circuit files. Its statement is a *list*, which consists of items and the circuit digest. A *prefix* consists of the files, the list, and the messages and challenges so far, with a column erased if one of its hash calls is missing. A proof vouches for its *children*, which are lower proofs or witnesses. The files are *admissible* for a predicate $\mathsf{Chk}(\text{list},\text{children})$ if three conditions hold.

- **(i)** There are sets $\mathrm{Bad}(\text{prefix})$ of density at most $\varepsilon$, and an extractor maps each accepted transcript with no challenge in $\mathrm{Bad}$ to a satisfying assignment of the circuit.
- **(ii)** A decoder maps such an assignment to children that pass $\mathsf{Chk}$.
- **(iii)** None of these depends on $f$.

A classical *game* $\mathcal{G}$ plays all honest parties. It reaches $f$ only through three *interfaces*: Name digests circuit files or the items of a list, Check runs $\mathsf{V}$, and Make runs $\mathsf{P}$. It accepts at most $n$ lists, and an *event* reads only its view.

To remove a level is to replace these interfaces by an ideal functionality with no oracle, a *box*.

- In the box $\mathcal{F}$ the adversary supplies the answers of Name, which must be new for new arguments, and the proof strings of Make, which may abort. A new verdict of Check is the value of $\mathsf{Chk}$ on children that the adversary hands in.
- In the *deferred* box $\mathcal{F}^d$ the adversary declares the verdicts. It owes children only at the end, for the lists that $\mathcal{G}$ *picks*, such as those of the winning chain.
- In the *hiding* box $\mathcal{F}^h$, Make(maker, list, children) shows the adversary nothing and returns a handle, the same one for equal arguments. Its first argument labels the prover. A fourth interface, Show, gives out only the list, once for each handle, and from then on the adversary declares the verdicts on that list.

The top and the seal use the mode $G$, one BLAKE2b call on a tag, a 32-byte chaining value cv, and data. The tag holds a kind, a tree number, a level and an index. The files and the items are digested by trees. The transcript and the columns are chains that start from the *session id*, a digest of those two digests and a salt. The slice has one point per key, so a backward step can be treated as a forward step on that cell, which lets us put $\delta_0=\nu=0$.

**Theorems 1 and 2 of the short tower.** For $G$ and modes laid out like it, Theorem 1 below holds with $k=m=1$ and $\delta_u=\beta=\tau=0$. Let $c$ charge each hiding Make the most calls that $\mathsf{P}$ can make. Under $G$ the theorem then also holds for $\mathcal{F}^h$ and formats that are masked in the sense of that page's conditions (Z1) to (Z3), with the probability $`P_{\mathrm{ab}}`$ of an abort added under the root and $\delta_0$ replaced by a term $\delta_h$. At $q=0$ the loss grows by $`P_{\mathrm{ab}}+\delta_h^2`$. If Show also gives out the maker and the children, so that a proof is hidden only until it is shown, it holds for any admissible format, with $`P_{\mathrm{ab}}`$ alone.

Section 5 reuses the five *hops* of the hiding argument. Each hop is a relation $`\preceq_{d,h}`$ between two runs, and we call $d$ and $h$ its costs.

- **(0)** Run $\mathsf{P}$ only at Show.
- **(1)** Give fresh values to the secret calls, those on seeds, masks and blocks of columns. An older entry meets the call with its tag with probability at most $p$, so each layer of these calls, in each attempt at a proof, costs $d=2\sqrt{qp}$ and $h=cp$.
- **(2)** Drop the entries that are never shown.
- **(3)** Draw the columns' digests first, sample the messages in order, and *plant* the opened blocks in the record.
- **(4)** Test that the drawn digests and the planted cells are new to $Z$. A test of weight $b$ on $D$ costs $d=\sqrt{2b}$.

### Time

A *machine* has one budget of $t$ gates. A swap with quantum RAM costs as many gates as it has address and data bits, and a step of $\mathsf{W}$ costs $g$. The textbook prices $g_0$ of BLAKE2b, BLAKE3 and Keccak-f are $2^{17.65}$, $2^{15.85}$ and $2^{17.22}$. The *first price* is the guess $`g=0.75,0.75,0.9\,g_0`$. An attacker who fixes most bits of its inputs can [specialize the circuits](../../code/shared/tower-ladder/sparse_inputs.py) and pay less than that, so we mostly use the lower guesses $g_0/2$ and $g_0/4$.

**Lemma 5 of the short tower.** Let inputs have $\lambda$ bits and values $\lambda'$, and let $`2^{\mu-1}<Q\le 2^{\mu}`$. Keep the record in a hash table of $2^{\mu+\theta}$ buckets, each with $B$ slots of $W=\lambda+\lambda'+K+2$ bits, sorted by $K$-bit keys. If $\rho$ bounds the probability of an overflow, the table stays within $3Q\sqrt{\rho}+2^{-Q/16}$ of the record, and a last reading sorts its entries by class and digest. A step takes $s\approx 2^{18}$ gates (Section 3 of [the page on recording](short-proof-tower-recording.md)), of which $B(4W+16K+20)+2(\mu+\theta)+16K$ go to slots and keys. A further index adds $3Q\sqrt{\rho}+6Q\sqrt{d}$ to the distance, where $d=Q/N$ for an index by output, and $d$ is the $\eta$ of Section 3 for one by digest.

**Theorem 3 of the short tower.** Take $G$, or a mode whose challenges come from single points. If the attacker $\mathcal{A}$ has $t$ gates, the bound holds at $q=t/g$, with the table's distance added to $`\sqrt{P_{\mathcal{B}}}`$, for a reduction $\mathcal{B}$ of $\kappa t+sc+t_1+t_2$ gates. Here $t_1$ runs the interfaces and $t_2$ decodes. A *caller of the hash* has $`\kappa=\max(1+2^{\theta+2}/g,\,s/g)`$. A *caller of the cipher*, who may also step backward and off the slice, has $\kappa=(s+e)/g$, where $e\ge g$ is the price of $E^{\circ}$.

### From one level to a tower

A game together with its box is a game for the format below, so the bounds nest. But a circuit that verifies the lower proofs contains their hash as code, and that hash has to stay real while we remove the upper level. Passing from a real hash to an ideal one is a heuristic, which we use once for each level, set of circuit files, event and class of machines.

**Heuristic.** Take the tower design's own circuit files, one of these nested games, and the slice of the next level to be removed. Let $g$ be at most the least amortized cost of a call. Whoever exhibits a machine of $t$ gates that wins under the real cipher, the work of finding it included, can exhibit one of $t$ gates, with steps priced at $g$, that wins as often in $\mathsf{W}$ with the real cipher as background.

This is not a falsifiable assumption, and it makes no claim about knowledge. For $G$, which no circuit contains, there is a recipe: if the attacker uses the hash as a black box, reroute its calls. That the rerouted attacker wins as often is still assumed, as in any use of the random-oracle heuristic. Below the top there is none, because the reduction now runs the attacker's provers for the level above, and they prove this hash's real code. Moreover, the wallet proof's circuit contains the batch's hash, and the history proof's circuit, alone among the levels, contains its own. It also contains 12 rounds of the wallet proof's Keccak, which are the permutation of TurboSHAKE ([Bertoni et al.](https://eprint.iacr.org/2023/342)).

The choice of circuits matters. [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) prove false statements in a natural proof system, with a fixed circuit that contains the verifier's hash and so computes its own challenge. We therefore grant the heuristic only case by case, and here on the two grounds of Section 5 of [the short tower](short-proof-tower.md). The circuit files interpret no program, which is a hypothesis on them. And a level meets its own slice, where its challenges are derived, only through the hash calls of the compiled format: neither its circuit, on any witness, nor its interactive verifier, on any transcript, evaluates a cipher there or tests an evaluation that the prover supplies. These grounds shut out the known counterexamples, and we have no proof that they suffice. The interactive verifiers test only equations in a field, and no evaluations but the circuit's. Only the history proof's circuit contains its own hash, and its constraints keep that call off the slice. They give it the counter 0, length 32 and flags 10, or else zeros throughout, where the slice has length 64 and flags 27 (Section 6 and Appendix A of [the recursive design's inner proofs](../short-proofs/recursive-inner-proofs.md), and [a symbolic check](../../code/sets/pruned-epoch-nonspend/child/slice_check.out) of the circuit).

The classical sums of Section 6 that leave time free use the heuristic with calls in place of gates. Every evaluation of a hash's code by any party, on or off the slice, is then a call, and only machines whose evaluations can be counted are covered. For classical supply integrity counted in this way, the heuristic is close to the conclusion. Under three assumptions, one being that a collision wins every game, its uses together are equivalent to the conclusion to within 1.6 bits at success probability 1/2, or 1.7 at the short tower's errors, the top's use included (Appendix A of [the graded tower and the seal](../short-proofs/graded-tower-seal.md)). The gap is wider at small probabilities, and the quantum bounds assume more. What the theorems add is a check of each format and its parameters: with its hash ideal, a level gives away no more than the stated loss.

With every level removed, the attacker hands over witnesses. We take *supply integrity* to be the pool's solvency toward the notes that honest parties name. The last reduction (Section 5 of the short tower) turns a violation into a collision of BLAKE3 or TurboSHAKE128, or into a preimage of zero, which has probability $cp$. *Theft* is the spending of such a note, at any amount, in a payment that too few of its account's keys approved, where a corrupted key counts as approving (event (E6) of [the end-to-end argument](../systems/tower-design-end-to-end.md)). Its reduction reads no history proof, and may end in a forgery. To price that, we take BLAKE3 and cSHAKE256 as ideal in the signer and the key derivation, although the wallet proof's circuit contains BLAKE3. This is a further assumption, which the heuristic does not cover.

## 3. Layouts with readers

### Readers

A layout says what each hash input is for, and which digests it mentions. Formally, a *layout* gives each cell $x$ a *class*, or none. A cell with a class also has a finite set $\mathcal{N}(x)$ of *names*, read from $x$ alone, each of which is a class paired with a 32-byte value. Values have 32-byte *digests*, and the values with any one digest have density at most $p$. An entry *matches* a name if it has that class and that digest. In the chain of Section 1, all cells have one class, and the cell $(y_1,m_2)$ has one name, that class paired with $y_1$.

A *reader* is a deterministic procedure that makes boundedly many *look-ups*. A look-up is a name, and its answer is the least match in $Z$, or none. The reader starts from a cell's input or from a *root set*, which consists of names of Merkle roots and a context, such as a shape. It may look up only the names of its start cell, the roots of its start set, and the names of earlier answers. Its *walk* is the list of its look-ups and their answers.

The short tower ranks the classes, and lets a cell name only lower ones. We ask only for two counts.

- **(Tk)** Each cell contributes at most $k$ values to each class: its digest, if it has that class, and its names of that class.
- **(Tm)** In any $Z$, the reader of a root set looks up each class at most $m$ times.

The unnumbered chain has $k=2$.

Some cells are *challenge cells*, whose values are the verifier's challenges. The reader of a challenge cell $z$ returns a prefix, or none, and we put $\xi_z=1$ if the value of $z$ lies in that prefix's $\mathrm{Bad}$. The record is *clean* if no class repeats a digest. It is *bad* if it is not clean or if some $\xi_z=1$.

The dangerous values at a cell $x$ form the set $L_1(x,Z')$. They are those whose digest is already a digest of $x$'s class in $Z'$, or is a name of that class held by $x$ or by a cell of $Z'$. Before a step $`|Z'|<Q`$, so $L_1$ has density at most $\eta=kQp$. By the observation of Section 1, no other value changes a walk from a cell, or cleanness.

- **(F)** A reader makes the same look-ups in $Z'$ and in $Z'+e$, up to and including the first that the entry $e$ matches. So $e$ matches a look-up made in $Z'$ exactly when it matches one made in $Z'+e$, and if it matches none, the two walks are equal. For $e=(x,y)$ with $y\notin L_1$, this is the case for every walk from $x$ or from a cell of $Z'$, and adding $e$ does not affect cleanness.

The next two lemmas are Lemmas 3 and 4 of the short tower, with (F) in place of ranks. The first lets us freeze walks by pinching, and the second shows that the record is rarely bad.

**Lemma 1 (pinching).** (a) Pinching a plain run on $L_1$ moves it by at most

```math
\delta_1=4q\sqrt{\eta}+4.3\sqrt{(q+1)c\eta}.
```

(b) Let the history list at most $n$ root sets, and put $v=nmp$. Let $L$ hold the values that match a look-up made in $Z'$ from a set listed so far. Pinching on $L$ moves the run by at most

```math
\delta_2=4q\sqrt{v}+2.9\sqrt{(q+1)cv},
```

and the pinched steps commute with the walks from those sets.

*Proof.* Write $L$ for the set in either case, and $d$ for the bound on its density, which is $\eta$ in (a) and, by (Tm), $v$ in (b). Take errors on the plain run. A query errs by $L(U-O)+(1-L)UL$. These two terms are orthogonal, so by (N1) the $q$ groups of queries give $4q\sqrt{d}$.

Call $i$ errs by $\mathrm{Rec}$ applied to $(1-L)SL+L(S-1)$. The first term has norm at most $\sqrt{2db_i}$, so $c$ groups and $(\ast)$ give $\sqrt{2dcq}$. The second records a value in $L$. A pinched call can do that only from a cell of $D$, which then leaves $D$, so at most $q$ such calls follow $i$. If we can recognize them at the end of the run, their number identifies $i$. The errors then fall into $q+1$ groups, with squares summing to at most $2cd$, and give $\sqrt{2(q+1)cd}$.

(a) Split $L_1$ in two. The values that only $D$ contributes have density at most $kqp$, and $c$ groups give $c\sqrt{2kqp}\le\sqrt{2cq\eta}$. The others come from $H$ and the called cell, so the calls that record them can be recognized in the history. The three parts give the constant $`3\sqrt{2}<4.3`$.

(b) Let $\Omega_i(Z)$ hold the entries that match a look-up made in $Z$ from a set listed before step $i$. A later pinched step is diagonal on $L$, and off $L$ the walks and $\Omega_i$ are those of $Z'$, by (F). So it preserves both. By (F) again, $e$ is in $L$ at step $i$ exactly when $e\in\Omega_i(Z'+e)$. From the error on, the calls that record a value in $L$ can therefore be recognized in the final history and record. The two parts give $`2\sqrt{2}<2.9`$. ∎

**Lemma 2 (database).** (a) At $q=0$, the record of a look-up run is ever bad with probability at most $c\varepsilon+kc(c+1)p/2$. (b) A $\delta$-valid plain run ends with a bad record with amplitude at most

```math
\delta_1+\left(1+2(\delta+\delta_1+\sqrt{\eta})\right)(2q+\sqrt{c})\sqrt{\varepsilon}.
```

*Proof.* (a) The $j$-th new value lies in $L_1$ with probability at most $kjp$. Otherwise, by (F), it can make the record bad only by lying in its own $\mathrm{Bad}$.

(b) Pinch on $L_1$, and let $`\psi'_i`$ be the states of the pinched run. A step at $x$ is diagonal on $L_1$. Off $L_1$, cleanness and each $\xi_z$ with $z\ne x$ can be read on $Z'$. So they commute with the step, and the record stays clean.

At $x=z\notin H$, the projector $\xi_z$ is a set $Y$ of values. By (F), $Y'=Y(1-L_1)$ lies in $\mathrm{Bad}$ of the prefix that is read in $Z'$. Applying $\xi_z$ after a query gives $O\xi_z+Y'(U-O)(1-L_1)$, and after a call it gives $`\mathrm{Rec}\,\xi_z+\mathrm{Rec}\,Y'(S-1)(1-L_1)`$. So $`\xi_z\psi'_{\mathrm{end}}`$ is the sum of the second terms, carried by contractions. Stack these vectors over all $z$. The $j$-th queries form a group, and all the calls form a single one, since a cell enters $H$ only once.

To apply (N3), take a valid $\chi$ near the state and project it on $`|Z'|<Q`$, which leaves it valid and no farther away. Then $`\varphi^{*}(1-L_1)\chi=-\varphi^{*}L_1\chi`$ has norm at most $\sqrt{\eta}$, so $`(1-L_1)\psi'_i`$ is within $\delta+\delta_1+\sqrt{\eta}$ of valid vectors. Up to the factor in the statement, each group of queries gives $2\sqrt{\varepsilon}$ and the calls give $\sqrt{c\varepsilon}$. ∎

### Placing classical calls

Lemma 2(a) pays $k$ times the birthday bound. To pay it once, we sort the calls as they arrive, as in Section 1. A *place* is a position in a proof, such as "step 2 of the chain", and belongs to a class. Some inputs show their place, and others inherit one from the entry that they extend. So we give each cell $x$ that has a class the following data.

- A *fixed place* of its class, or none.
- A *link* in $\mathcal{N}(x)$, or none. This names the entry that $x$ extends.
- A rule $\mathrm{next}(x,\Theta)$, which gives the place of $x$ after an entry at $\Theta$. That is a place of its class, or none.
- For each place that $x$ may take, its *true names* there. They are pairs of a place and a value, and say what the rest of the input means once its position is known.

We ask one thing of these.

- **(Tp)** The true names of $x$ at a place mention no place twice, and no place of $x$'s own class.

At its first call, $x$ takes its fixed place if it has one. Failing that, if an entry at some place $\Theta$ matches its link, that entry is its *parent* and $x$ takes the place $\mathrm{next}(x,\Theta)$. Otherwise $x$ stays unplaced forever. A *placed walk* follows parents, and follows each true name to the entry with that place and digest.

The links of cells that also have a fixed place are *targets*, and each class has at most $\tau$ of them. In our chain, the one target is $y_0$. A new entry at $\Theta$ is a *hit* if it matches a target or the link of an older unplaced entry, if it repeats the digest of an older placed entry of its class, or if its digest is a true name for $\Theta$ in an older placed entry.

**Lemma 3 (placing).** In a look-up run at $q=0$, the probability of a hit, or of a placed challenge cell with its value in $\mathrm{Bad}$, is at most $c(\varepsilon+\tau p)+c^2p/2$. If there is no hit, then:

1. Placed entries of one class have distinct digests.
2. The placed walk from $x$ is fixed before the value of $x$ is drawn, and never changes.
3. Let $x_0,x_1,\ldots$ be called cells, where $x_0$ has the fixed place $\Theta_0$, each $`x_{i-1}`$ matches the link of $x_i$, and each $`\Theta_i=\mathrm{next}(x_i,\Theta_{i-1})`$ exists. Then $x_i$ is at $\Theta_i$, with parent $`x_{i-1}`$.

*Proof.* An older entry bars one digest. If it is unplaced, that is its link. If it is placed, then by (Tp) it is either its own digest or one true name. So the $j$-th new value is a hit with probability at most $(j-1+\tau)p$. Claim (1) is immediate. For (2), parents are older and never change. A true name can gain a match only by a hit or by its own holder, and (Tp) excludes the holder. So $\mathrm{Bad}$ is fixed before the draw.

For (3), use induction. The cell $x_i$ has no fixed place, or $`x_{i-1}`$ would have hit a target. Suppose that $`x_{i-1}`$ is no older than $x_i$. If $x_i$ was placed, its parent is another entry with the class and digest of $`x_{i-1}`$, against (1). If it was not, $`x_{i-1}`$ hit its link. So $`x_{i-1}`$ is older, and by (1) it is the only placed match. ∎

### Long challenges

A round may need more challenge bits than one call returns. It gets them from further calls, its *squeezes*, which come in two kinds. A squeeze of the first kind repeats the input that gave the challenge, under another tag, and we put those points in one wide cell. A squeeze of the second kind is a call on the digest that the challenge cell has just output. An attacker can query such points beforehand, so their values need not be fresh. We therefore fix all of them at the start, and ask which digests have become bad.

Let the squeezes of the second kind form a set $`\mathcal{X}_s\subset\mathcal{X}`$ of points with no class, and let digests be uniform. A prefix may fix an injection $\zeta(u,j)$ into $`\mathcal{X}_s`$. Its round then takes further challenges from $f$ at the points $\zeta(u,j)$, where $u$ is the digest of the challenge cell's value $y$. Condition (i) now speaks of $y$ together with these challenges, and fixing the *table* $`\Upsilon=f|_{\mathcal{X}_s}`$ turns it back into a set $\mathrm{Bad}$ of values $y$.

**Lemma 4 (one table serves all prefixes).** Let prefixes have under $b$ bits, and let $`0<d\le 1`$. All tables but a share $\beta=2^b\exp(-d^2\varepsilon 2^{256}/3)$ give every $\mathrm{Bad}$ a density of at most $\varepsilon'=(1+d)\varepsilon$.

*Proof.* Fix a prefix, as a string that includes its challenges. Let $X_u$ be the probability that $y\in\mathrm{Bad}$, given that its digest is $u$. Over the choice of table, the $X_u$ are independent, lie in $[0,1]$, and have means that sum to at most $\varepsilon 2^{256}$. Apply Chernoff's bound, and then a union bound over prefixes. ∎

We take $d=2^{-20}$, $\varepsilon\ge 2^{-160}$ and $b=2^{40}$, so that $`\beta<2^{-2^{54}}`$.

## 4. Removing one level

The lower levels digest their circuit files off the slice, so each transcript starts from a constant, the *start value* of its files. A *menu* is a finite set of admissible files with distinct start values, fixed independently of $f$. On files from the menu, Name returns the start value and makes no call. A game may choose from the menu adaptively.

Order $\mathcal{X}$ in three parts: first $`\mathcal{X}_t`$, whose cells are single points, then the wide cells, and last $`\mathcal{X}_s`$. Let $`\mathcal{X}_c=\mathcal{X}\setminus\mathcal{X}_t`$ have density $\nu_c$. The verifier hashes its transcript by a chain of calls, its *stages*. Three conditions say that the readers see what the verifier sees.

- **(V1)** $\mathsf{V}$ calls, in any order, the chain of stages from the start value, any chain over the list, the squeezes, and the paths and blocks of the columns that it opens. Each digest that it follows is a name. On an accepted string, each squeeze is a point $\zeta(u,j)$ or lies in its stage's wide cell, and the other calls have classes.
- **(V2)** The reader of a challenge cell goes down the chain to a first stage, and finds that stage's start value in the menu. It reads the list, the clear values and the challenges, and runs a *tree reader* on each root so far. The tree reader depends only on the root and on the context, which the chain fixes no later than the first root. It looks up only classes of $`\mathcal{X}_t`$, and follows every path that $\mathsf{V}$ may open. The reader of a root set runs it on each root.
- **(V3)** The links of $\mathsf{V}$'s calls form chains as in Lemma 3(3), the other names that it follows are true names, and placed walks read as in (V2).

**Theorem 1 (removing one level).** Assume (Tk), (Tm), (Tp) and (V1) to (V3), let each answer of Name carry the kind and length of its argument, and take $\varepsilon'$ and $\beta$ from Lemma 4, under its hypotheses. Fix $E^{\circ}$, a menu, $\mathcal{G}$, $\mathsf{Chk}$ and an adversary $\mathcal{A}$ that together with the real interfaces form a $(q,c)$-run in $\mathsf{W}$, which accepts at most $n$ lists on any branch, whatever the answers. Put $\delta_u=2\delta_0(\nu_c)$ and

```math
\gamma=1+2\left(\delta_0+\delta_1+2\delta_2+\sqrt{\eta}+2\sqrt{v}\right),\qquad\Phi'=\delta_0+\delta_1+\gamma(2q+\sqrt{c})\sqrt{\varepsilon'}.
```

There is an explicit straight-line adversary $\mathcal{B}$ against $\mathcal{F}$, which stores every point in a cell of its own, such that the probabilities of each event satisfy

```math
\sqrt{P_{\mathcal{A}}}\le\delta_0+\delta_u+2\delta_2+\sqrt{P_{\mathcal{B}}+\Phi^{\prime 2}+\beta},
```

and the same with $\mathcal{A}$ and $\mathcal{B}$ swapped. At $q=0$,

```math
|P_{\mathcal{A}}-P_{\mathcal{B}}|\le c(\varepsilon'+\nu+\tau p)+c^2p/2+\beta,
```

and without (Tp) and (V3) this holds with the term of Lemma 2(a) in place of that of Lemma 3. Against $\mathcal{F}^d$, the upper bounds on $`P_{\mathcal{A}}`$ hold with $\delta_2=v=0$, and we write $\Phi$ for that $\Phi'$. If there is no backward step, we may put $\delta_0=\delta_u=\nu=0$.

The terms pay for inverting by look-up ($\delta_0$), for measuring walks while the run goes on ($2\delta_2$), for a bad record ($\Phi'$) and for a bad table ($\beta$). The remaining one, $\delta_u$, pays for an efficient $\mathcal{B}$. The analysis wants wide cells, and the whole table $\Upsilon$ fixed in advance. But the count of gates is made for single points, and a reduction that stored $2^{256}$ rows would be of no use to the next level. So we analyze one run and let $\mathcal{B}$ play another that is close to it.

*Proof.* $\mathcal{B}$ runs $\mathcal{A}$ in a look-up run, plays the interfaces by calls, and keeps children for each list. When $\mathsf{V}$ accepts a list for which none are kept, $\mathcal{B}$ lists the proof's root set, measures the inputs $\omega$ on its walks, and decodes them. A *failure* occurs if the decoded children fail $\mathsf{Chk}$, or if two arguments of Name get one answer.

*Fixing the table.* Put $\Upsilon$ in the history. Since $`\mathcal{X}_s`$ comes last in the order, (X1) lets the table join the background. Let $R_0$ be the real run, $R_1$ its look-up run with wide cells, and $R_2$ that run with $\mathcal{B}$'s measurements added. Once they are pinched as in Lemma 1(b), $R_1$ and $R_2$ have the same distribution apart from the measurements' outcomes. So, by Lemma 2 of [the short tower](short-proof-tower.md) and (X2), a set of histories that ignores those outcomes has amplitudes within $\delta_0+2\delta_2$ in $R_0$ and $R_2$, for every $\Upsilon$. Calls are recorded and start values are distinct, so the box agrees with $R_2$ until $\bot$ or a failure.

*A failure makes the record bad.* Suppose that $Z$ is in the support at a failure and is not bad. If two sequences of items of one length got one answer from Name, then going down both chains in $H$ would give two cells of one class and digest. So the children must have failed. Now $H$ holds $\mathsf{V}$'s calls, and each is the only match of the name that $\mathsf{V}$ followed. By (V2), each challenge cell on $\mathsf{V}$'s chain therefore reads $\mathsf{V}$'s own files, list, clear values and challenges. Below the roots it reads $\omega$, which includes the columns that $\mathsf{V}$ read. No challenge is in $\mathrm{Bad}$, so by (i) and (ii) the children pass after all.

*The record is rarely bad.* Before a group of steps, $R_2$ is within $\delta_0+2\delta_2$ of $\mathsf{M}\chi$, where $\chi$ is valid and $\mathsf{M}$ stands for the measurements so far. By (F), $\mathsf{M}(1-L)=\mathsf{M}'(1-L)$ for an $\mathsf{M}'$ that reads only $Z'$. So $`\varphi^{*}\mathsf{M}\chi=\varphi^{*}L\mathsf{M}\chi-\mathsf{M}'\varphi^{*}L\chi`$ has norm at most $2\sqrt{v}$. Lemmas 2 and 4 now bound the probability of a failure by $\Phi^{\prime 2}+\beta$.

*Back to single points.* Count $\mathcal{A}$, $\mathcal{G}$ and $\mathcal{B}$'s record on $`\mathcal{X}_t`$, with its measurements, as the parties of a run $`R^{*}`$ in the world whose slice is $`\mathcal{X}_c`$. A backward step reads that record first, and goes on only if it misses. The miss controls $O$ at a query, and is an outcome in the history at a call. Outside $H$, $\mathcal{B}$ reads only $`\mathcal{X}_t`$, so $`R^{*}`$ is a $(q,c)$-run. Its look-up run on single points is $\mathcal{B}$'s run, and its look-up run on wide cells, with $\Upsilon$ fixed, is $R_2$. Two uses of Lemma 2 of the short tower put these within $\delta_u$ in amplitude, on "event, no $\bot$ and no failure" and on "event, $\bot$ or failure". Since $R_0$ never meets $\bot$, chaining the relations $\preceq$ gives both directions.

*The case $q=0$.* $\mathcal{B}$ logs single points and reads placed walks. On one $f$, its run and the real one part with probability at most $c\nu$. Fix $\Upsilon$, and draw a wide cell whole at its first call. Each new value is then uniform given the past, so Lemma 3 applies. If there is no hit, its claim (3) and (V3) put $\mathsf{V}$'s calls at the places that $\mathsf{V}$ gave them. Claim (1) makes them the only matches and gives different sequences of items different digests. By claim (2), the trees that $\mathcal{B}$ reads are those of each prefix.

*The deferred box.* $\mathcal{B}$ declares $\mathsf{V}$'s verdicts, measures its record at the end, and reads only $`\mathcal{X}_t`$ and $H$. Use $R_1$ in place of $R_2$. ∎

### Files chosen after the oracle

A menu does not cover circuit files that are chosen freely after seeing $f$. For those, the files have to be digested on the slice, so that readers find them in the record like everything else.

A *family* $\mathfrak{F}$ is a set of admissible files, fixed independently of $f$, with a test for membership. The sets $\mathrm{Bad}$, the maps $\zeta$, the extractor, the decoder and $\mathsf{Chk}$ are given as functions of the files. The game gives Name only files in $\mathfrak{F}$, and its lists hold only circuit digests that Name gave it. On files, Name calls a *file chain* of cells in $`\mathcal{X}_t`$ that have classes. Its first cell has a fixed place, each later cell links to the one before, and the last is a *closing cell*, which holds the lengths. The inputs determine the files, and the start value is the digest of the closing cell. Conditions (V1) to (V3) change in three places.

- **(V1′)** As (V1), and the first stage names the start value, in the class of closing cells.
- **(V2′)** As (V2), except that the reader of a challenge cell does not consult a menu. It looks up the closing cell, goes down as many cells as its lengths require, and reads the files. It returns no prefix if a look-up fails or the files are not in $\mathfrak{F}$.
- **(V3′)** As (V3), and that name is the first stage's link, so that the file chain and the stages form one chain as in Lemma 3(3). Places record the data absorbed and, from the first stage on, the start value. A first stage has no place if the files are not in $\mathfrak{F}$.

**Theorem 2 (later files).** Let the cells, their classes, names and links, and $`\mathcal{X}_s`$ be the same for all files in $\mathfrak{F}$. Assume (Tk), (Tm), (Tp) and (V1′) to (V3′). Let each answer of Name carry the kind and length of its argument beside the digest, as in Theorem 1, and let every prefix have under $b$ bits, counting the files and the start value. Then Theorem 1 holds with $\mathfrak{F}$ in place of the menu, for files that are chosen at any time.

A cell's names can no longer depend on a shape, so they are *pooled* over all shapes, and this can raise $k$. Section 2 of [the supplement](graded-proof-towers-proofs.md) gives the proof, and sketches pooled forms of the layouts of the next section, with $k=4$ for wallet proofs and $k=2$ for the other two. The history proof then meets (Tp) only if its tags also hold the number $h$ of that section. The constants of Section 5 and the figures of Sections 6 to 8 are for a menu. With the pooled layouts, whose constants are $k\le 4$, $m\le 2^{25}$ and, for the history proof, densities $2^5$ times as large, [they move a little](../../code/recursion/graded-proof-towers/mode_bits.out). The factor 1.001 at the end of Section 5 becomes 1.002. In Section 6, the bounds on $\delta_0$ and $\delta_u$, $\delta_1$ and $\delta_2$ become $2^{-21}$, $2^{-10}$ and $2^{-17}$, and the quantum bits of one level fall by under 0.04, at round errors down to $2^{-140}$ for wallet proofs and batches and $2^{-160}$ for history proofs.

## 5. The three lower modes

It remains to give each mode a layout. We split an input into 32-byte *windows* $w_0,w_1,\ldots$, and the tables say which window names which class. A star marks a link. Points that are not in a table have no class. Start values are digests of the files, computed by background code.

The verifier $\mathsf{V}$ is the verifier stated by the parent's circuit. It operates on a long form of the proof, one that contains the input of every call, and Check brings a transmitted proof into this form by making calls itself. Extraction produces long forms. To get from a wallet proof's long form to its bytes, we use [Lemma S2 of the seal's supplement](masked-wallet-aggregation-layouts.md). It needs the verifier's program to pass a mechanical check, and the bytes are those that a node accepts without its test for least nonces. For batches, [a test](../../code/systems/proof-tower-machine-checks/compare.out) compares the verdicts on the two forms.

The batch and the history proof call BLAKE3 under public keys and counters, and we assume that a random slice models such calls (see [the hash modes](../systems/hash-modes.md)).

### The wallet proof

Each call is SHAKE128 of 167 bytes, which is one Keccak-f on five windows, a tag and 256 zero bits. The tag holds an index $i$, a kind, a number $j$ and padding, in 32, 8, 12 and 12 bits. The slice holds kinds 1 to 4 and two kinds of calls that derive masks, so $`\nu<2^{-269}`$ and $`\nu_c<2^{-1300}`$. The digest, the challenges and the grinding bits are disjoint parts of the output.

A shape $\sigma$ absorbs $o$ windows of data, four to a stage, and then the roots of its Merkle subtrees, which have height $h$. Its columns have $\ell$ blocks. No tag says which shape a call belongs to, so one stage may hold different roots for different shapes. We let it name them all. Its place records the shape, and its true names are the roots of that shape alone.

| Kind | Class | Names | Place | True names |
| --- | --- | --- | --- | --- |
| 1: stage $j$ with nonce $i$ | $(1,j)$ | $w_0^{\star}$: $(1,j-1)$, if $j>0$. For $a>0$ and each $\sigma$, $w_a$: the root $(3,h,4j+a-1-o)$. | $(\sigma,j)$, fixed by $w_0$ at $j=0$ | the roots of $\sigma$ |
| 3: Merkle node, with $w_4=0$ | $(3,j,i)$ | $w_a$: $(3,j-1,4i+a)$, or at $j=1$, $(2,\ell-1,4i+a)$ for each $\sigma$. | its class | its names |
| 2: block $j$ of column $i$ | $(2,j,i)$ | $w_0$: $(2,j-1,i)$, if $j>0$. | its class | its names |

The squeezes $`\mathcal{X}_s`$ have kind 4 and $i=0$, and hold $u$ followed by zeros.

### The batch

BLAKE3's cipher takes the message block $w_1w_2$ as its key. Its state holds $w_0$, the IV, a counter, the length 64 and the flags 27. The counter is constant but for a kind and a sub-kind, each below 8, so $\nu=2^{-250}$ and $\nu_c=2^{-256}$. The output is a bijection of the final state, and is read as a digest, a challenge, and either grinding bits or a second challenge.

The stages and the blocks of the list carry no step number, and a column's later blocks carry no index. Merkle nodes do show their position. The node of tree $l$ at height $h$ and index $`i<2^{31}`$ has children $2i$ and $2i+1$. Its $w_0$ is the start value with $(l+256h,i)$ XORed onto the last 8 bytes, and a first block does the same with $h=0$.

A node's class is its $w_0$. It should name each child once, in the right window, even though the input does not say which start value is in use. A *parity rule* does this. Since $i\oplus 2i$ has even weight, the index of a left child differs from its parent's in an even number of bits, and that of a right child in an odd number. For instance, the index 0101 differs from its children 1010 and 1011 in four bits and in three. So for any 32 bytes $y$, let $a$ be the parity of the last 32 bits of $y\oplus w_0$. If $y$ is the $w_0$ of one of the node's children, that child's digest is in window $`w_{1+a}`$.

| Kind, sub-kind | Class | Names | Place | True names |
| --- | --- | --- | --- | --- |
| 6, 0: block of the list | $(6)$ | $w_0^{\star}$: $(6)$. | (length, number), fixed when $w_0$ is the IV XOR a length in use | none |
| 1, 1: first stage | $(1)$ | $w_1$: every $(5,y)$. $w_2$: $(6)$. | (files, 0), fixed by $w_0$ | root 0, and the list's last block |
| 1, 0 and 2, 0: later stages, where kind 2 ends a round | $(1)$ | $w_0^{\star}$: $(1)$. For kind 2, $w_1$: every $(5,y)$. | (files, number) | root $l$, in its round |
| 5, 0: Merkle node | $(5,w_0)$ | $`w_{1+a}`$: $(5,y)$, for every $y\ne w_0$. $w_1$ and $w_2$: every $(4,b)$. | its class | $`w_{1+a}`$: those $(5,y)$, and every $(4,b,y)$ |
| 4, $b$: block $b$ of a column | $(4,b)$ | $w_0^{\star}$: $(4,b-1)$, if $b>0$. | $(4,b,y)$, fixed with $y=w_0$ at $b=0$ | none |

The squeezes $`\mathcal{X}_s`$ have kind 3 and sub-kind 0, with $w_1=u$ and $w_2=0$.

### The history proof

This mode uses the same cipher, with a full tag in the counter. The tag holds an index $i$, a kind, a tree $l$, a byte $b$ and a constant, in 32, 4, 4, 8 and 16 bits. The constant identifies the shape and is part of the class. For each shape, $\nu=2^{-208}$ and $\nu_c\le 2^{-215}$.

The transcript first absorbs the list and a *selector* of columns, which is part of the context and which no class depends on. A squeeze repeats every byte of its stage but the counter, where it has $(i,2,0,b)$ for $(i,1,0,0)$. So a stage and its squeezes share a key, and we make them one wide cell, as (X2) allows. The wallet proof's circuit leaves the unused parts of inputs free, and readers do not test them.

A call has room for three digests, so eight children are joined by three lower nodes, with $b$ even, and one upper node, with $b$ odd. In a subtree of $2^d$ columns, put $h=d-3\lfloor b/2\rfloor-3$ and $y=\lfloor(i\bmod 2^d)/2^h\rfloor$, the node's own offset among eight. Let $e_0,e_1,e_2$ be the offsets of its children. The lower nodes have $y=0$, 1 and 5, with children $(0,1,2)$, $(4,5,6)$ and $(3,7)$. The upper node has $y=0$, with children $(0,1,5)$. If $h=-1$, the node is binary, with children $(0,1)$, and we read $h$ as 1.

| Kind | Class | Names |
| --- | --- | --- |
| 1: stage $i$, with its squeezes | $(1,i)$ | $w_0$: $(1,i-1)$, if $i>0$. At fixed values of $i$, $w_1$ and $w_2$: roots. |
| 5: Merkle node | $(5,l,b,i)$ | $w_a$: $(5,l,b-1)$, or a column's last block, at index $i+(e_a-y)2^h$. |
| 4: block of a column | $(4,l,b,i)$ | $w_0$: $(4,l,b-1,i)$, if $b>0$. |

Every place is the class, and every name is true.

### The constants

**Proposition 1 (the three layouts).** Let each counter constant serve one shape of history proof, and no other format. Then the three layouts have (Tp) and $\delta_u\le\delta_0/4$, with these constants.

| Layout | $k$ | $m$ | $\tau$ |
| --- | --- | --- | --- |
| wallet proof | the number of shapes, or 4 if that is less | 1 | 0 |
| batch | 2 | the number of columns in all its trees | the number of list lengths in use |
| history proof | 1 | 1 | 0 |

*Proof.* In the wallet proof no cell names its own class. Only a stage names a class more than once, and it does so at most once for each shape, within four windows. Given $\sigma$, each class of a tree is named by one class, in one window.

In the batch, the parity rule puts child $y$ in window $1+a$ for every format. Stages and blocks of the list contribute a digest and a link to their own class, and a node contributes two names to each $(4,b)$. Readers stop at sub-kind 1 or after $2^{14}$ stages. They read a list at the length that the files fix, and test the first $w_0$ of the list and of each column by value. They look up the class of a node once, and $(4,b)$ once for each column.

In the history proof, a child's offset occurs once among the lists of children for $b$. That fixes $y$ and $a$, so each class is named by one class, in one window. Finally, $\nu_c\le\nu/64$ in all three modes. ∎

The graded batch has [$2^{21.43}$ columns](../../code/recursion/graded-proof-towers-proofs/load_counts.py), so $`m<2^{21.5}`$. The two shapes of a payment's wallet proofs give $k=2$, and count as one event: the bound pays $\varepsilon$ once for both, with no tag to tell them apart.

Now take admissible files with $2^{-160}\le\varepsilon\le 2^{-132}$, whose circuits force the inputs above on every accepted string, so that (V1) to (V3) hold. Section 9 says where these hypotheses come from. Put $r=q+\sqrt{(q+1)c}$. For $k\le 2$, $m\le 2^{21.5}$, $q\le 2^{76}$, $c\le 2^{70}$ and $n\le 2^{40}$, Theorem 1 then holds for each mode with $\delta_0+\delta_u\le\frac{5}{4}\delta_0$ and

```math
\delta_0\le 6r\sqrt{\nu},\qquad\delta_2\le 4r\sqrt{nmp},\qquad\Phi'\le\delta_0+4.3r\sqrt{kQp}+1.001(2q+\sqrt{c})\sqrt{\varepsilon}.
```

Classically, each loses about $c\varepsilon+c^2p/2$, as the top does. The tables are also written out in [mode_tables.py](../../code/recursion/graded-proof-towers/mode_tables.py), for one format of batch, and [placing_toy.py](../../code/recursion/graded-proof-towers/placing_toy.py) runs Lemma 3 on the first two with short digests. The [checks](../../code/recursion/graded-proof-towers/checks) work through small cases of (X2), (F), pinching and placing.

### Hiding wallet proofs

The box $\mathcal{F}$ shows the adversary every honest witness. For privacy we want to simulate honest wallet proofs while we extract from the adversary's. As in the short tower, the simulator commits to random digests, and later plants the few columns that are opened.

A wallet proof hashes each column as a salt, followed by the column plus the salt times a matrix, which a key sent in the proof determines. The first block holds 640 bits of salt. Salts are masks that no message reads. The calls that derive masks hold three 32-byte words (seed, fresh, $u$), where fresh comes from the system's randomness, and $u$ is a background digest of the arguments and the prover's code. A maker is identified by (seed, fresh, code), and for now makes one attempt for given arguments. Of the interactive proof we ask a form of zero knowledge. The list's items are digests that fix much of the witness, so the simulator has to be named and cheap.

- **(Z)** Take uniform masks, passing children, and challenges that arise in any way from earlier messages. Then an attempt fails only by a public test on the challenges and grinding bits, and nonces depend only on these. A *sampler*, fixed by the files and with no more gates than $\mathsf{P}$, is given only the list and makes no call. It produces the messages in turn, from the challenges so far and uniform words of its own, and the last of them is the opened columns. Each has its true distribution, given the earlier messages and challenges.

**Theorem 3 (hiding; a sketch).** Take a menu of wallet proofs that meet (Z), whose columns have one of two numbers of blocks, the larger being $\ell$. Let there be $m'$ attempts, each of which makes under $2^{21}$ mask and block calls and reads at most 1,024 bits of each mask call. Let $c$ charge each hiding Make the most calls that $\mathsf{P}$ can make. In each attempt let seed or fresh be uniform and read nowhere else, any two such hidden words being equal or independent. Let $`P_{\mathrm{ab}}`$ also count the event that two pairs (code, arguments) share one (seed, fresh, $u$), which is a collision of real code. Then Theorem 1 holds for $\mathcal{F}^h$, with $`P_{\mathrm{ab}}`$ added under the root and $\delta_0$ replaced by $\delta^{\circ}+\delta_h$, where

```math
\delta_h=2(\ell+4)m'\sqrt{qp}+4.1q\sqrt{m'p}+\sqrt{(\ell+13)m'cp}.
```

At $q=0$ the loss grows by $`P_{\mathrm{ab}}+\delta_h^2`$. If Show also gives out the maker and the children, then Theorem 1 holds for all three modes with $`P_{\mathrm{ab}}`$ alone added.

For $m'=2^{40}$, $q=c=2^{70}$ and $\ell=11$, [we have](../../code/recursion/graded-proof-towers/mode_bits.py) $`\delta_h<2^{-35}`$.

*Proof sketch.* We outline hops (0) to (4), most of them briefly, with the last claim coming from hop (0), and then the rerun of Theorem 1 beside planted entries.

Do hop (0), which does not depend on the mode and gives the last claim. Drop the calls that nothing reads, and pass to the look-up run, at a cost of $\delta^{\circ}$. Draw the hidden words first, and call the points that hold one of them, in its field, a *band*. Give the cells of the bands second registers that only $\mathsf{P}$ uses. The old run is the one in which all steps at bands use these registers. The new run ignores the hidden words unless two of them meet, which costs $h=m'cp$, so its masks are truly random. A step differs between the runs if its point, or the point that it finds backward, lies in a band, or if it asks backward for a value of $\mathsf{P}$, of which 576 bits are unread. That has probability $p'=m'p(1+2^{-299})$, so $d=2q\sqrt{p'}$ and $h=cp'$.

A salt enters only its own column. So a first block takes any one value with probability under $p$, even given all the messages, unless it is opened. Hop (1), on $\ell$ layers, then has $d=2\ell m'\sqrt{qp}$ and $h=\ell m'cp$. Hop (2) costs as much as the bands did, and hop (3) is exact by (Z). In hop (4) a bottom node names eight drawn digests, so $h=9m'cp$ and $d\le(4+\sqrt{2})m'\sqrt{qp}$. These sum to at most $\delta_h$, and by (X3) the resulting run is $(\delta^{\circ}+\delta_h)$-valid.

$\mathcal{B}$ plays this run, and we put $\xi_z=0$ on shown lists. Planting must not change what any other list reads. Unlike those of $G$, these columns hold no session id, so we argue in the run pinched on $L_1$. A bottom node names drawn digests, so its cell was $\bot$ and it records a value off $L_1$. A cell that names such a value was not in $Z$ either, so the same holds for the nodes above, and for the stages from the first root on. Only these cells reach the planted blocks, and they read the shown list. At $q=0$, "no hit" takes the place of pinching. Planted entries match names only in their own attempt, so cleanness and the called entries of each $\Omega_i$ are preserved. In the run pinched on $L$, bottom nodes stay off the listed walks. These are the invariants that the proof of Theorem 1 needs.

Aborts matter here. Rule R4 of Section 7 stops an attempt at four times its mean number of calls. Under Assumption (coin tests) in Section 4 of [the supplement](graded-proof-towers-proofs.md), at most one attempt in $2^{21}$ aborts. At that rate, a prover that tries only once has $`P_{\mathrm{ab}}\approx m'2^{-21}`$, which makes the bound vacuous in two days at 6.7 payments per second, of two proofs each. The remedy is to let Make try six times, with $u$ also digesting the number of the attempt. The same section sketches why Theorem 3 then holds with $m'2^{-124}$ plus the collision term in place of $`P_{\mathrm{ab}}`$, even if the system's randomness is stuck or cloned, as long as the seed is hidden. Timing still shows a retry, and the theorem does not cover an attacker who injects faults into the prover.

A seed derived by a PRF adds that PRF's advantage. On real hashes, hiding needs one more use of the heuristic, and there is no recipe for it: real batches prove real Keccak calls, so they refuse simulated wallet proofs.

## 6. Time and bits of one level

Theorem 1 counts steps. But its reduction is the attacker on the next level, where any gate that it spends might as well have gone toward a query. So we also need its running time.

### The cost of the record

To answer a backward step or follow a name, $\mathcal{B}$ searches the record by output or by digest, and each kind of search takes an index of its own. The first lemma prices an index. The second makes both the table and its indexes cheaper, by binary search within a bucket.

**Lemma 5 (index gates).** Let an index on words of $\lambda_1$ bits take $s_h$ gates to hash a word and undo the hashing, and let its slots have $W_1$ bits. At the widths of our three modes, and for $K\le 200$, its gates per step number at most

```math
2\bigl(s_h+B(3W_1+14K+20)+2(\mu+\theta+W_1+\lambda_1+\lambda')+4K\bigr).
```

**Lemma 6 (a cheaper table).** Let $B\le 15$ and $u=\mu+\theta$. Lemma 5 of [the short tower](short-proof-tower.md) holds with $2B(W+2u+64)+104K+20u+700$ gates for slots and keys, in place of $B(4W+16K+20)+2u+16K$. In an index, each access takes $B(W_1+2u+64)+92K+18u+702$ gates for slots and keys.

Section 1 of [the supplement](graded-proof-towers-proofs.md) gives the widths and proves Lemma 5. Its Section 3 proves Lemma 6.

**Theorem 4 (quantum time; a sketch).** Under the hypotheses of Theorem 1, Theorem 3 of the short tower holds with the bound of Theorem 1. Here a caller of the hash steps only at forward points of $\mathcal{X}$.

*Proof sketch.* We take over that theorem's counts of gates, which are made for cells of one point. They apply because our $\mathcal{B}$ stores single points, and the interfaces call only forward. The table for $`\mathcal{X}`$ is that of the short tower's Lemma 5, at the widths in Section 1 of the supplement. A caller of the cipher adds the index for inverses. In the box $\mathcal{F}$, where $\mathcal{B}$ follows names during the run, either caller adds the index for walks, whose look-ups count as steps. As in that theorem, $s$ includes the gates of each index used, and the bound its distance. The deferred box needs no index for walks, since $\mathcal{B}$ walks on its last reading of the record.

Against a classical attacker nothing needs to be reversible, and the record can be an ordinary log with hash tables.

**Theorem 5 (classical time; a sketch).** Let machines be classical, and let drawing, copying or branching on a bit cost one gate. Let the interfaces call only forward on the slice. Let $Q=c+t/g\le 2^{128}$ and $e\ge g$, and let the cipher's key and state have $\lambda_1$ bits together. Put

```math
s_1=2363+4(\lambda_1-148),\qquad\kappa_0=\frac{\max(0.28g_0,\,e+s_1)+g_0/1000}{g}.
```

Then the bound of Theorem 1 for $q=0$ holds at $Q$ calls, with $Q2^{-141}$ added, for a $\mathcal{B}$ that takes $\kappa_0t+0.29g_0c+t_1+3^8t_2+2^{78}$ gates and $2^{157}$ more bits of memory than $\mathcal{A}$.

Section 2 of the supplement sketches the proof, and derives the factor $3^8$ in its Lemma (walks). The memory is vast, but the attacker's own work is barely slowed. At the first price and $e=g$, the factor $\kappa_0$ is at most 1.066 for BLAKE2b, 1.134 for BLAKE3 and 1.061 for Keccak.

### One level alone

We compute the figures of this section with [mode_bits.py](../../code/recursion/graded-proof-towers/mode_bits.py). Classically, the birthday term dominates, and each mode has 128.4 bits already at $\varepsilon=2^{-132}$. Against queries the round error dominates, and two more bits of it buy one bit of security. In the deferred box, beside up to $2^{80}$ calls, Theorem 1 gives the following.

| Round error | $2^{-132}$ | $2^{-136}$ | $2^{-140}$ | $2^{-152}$ | $2^{-160}$, with $k=1$ |
| --- | --- | --- | --- | --- | --- |
| Quantum bits | 64.9 | 66.9 | 68.9 | 74.9 | 78.9 |

The theorem's other terms are small. At $q=2^{76}$, $c=2^{70}$ and $n=2^{40}$, all three modes have $`\delta_0,\delta_u<2^{-24}`$, $`\delta_1<2^{-11}`$, $`\delta_2<2^{-19}`$ and $`\gamma<1.0009`$. But $\delta_1$ grows with the calls, and for $q\ge 1$ the bound says something only if $`k(q+1)c^2<2^{251.8}`$. At $k=2$, that needs under $2^{124.9}$ calls beside one query, and under $2^{95.4}$ beside $2^{60}$ queries.

### A whole tower, classically

The simplest account of a tower ignores the reductions' time. Let all parties together make $c$ calls, and charge all of them at every level, the history proof included. For supply integrity, add the generic collision term $c^2p/2$ for each of the ledger's hashes, BLAKE3 and TurboSHAKE128. Theft skips the history proof and has one collision term, but adds a forgery against the device's [wide hash-based signer](../signing/recursive-hash-signer.md), which we take at $2^{-152}$ per call. The sums reach 1 at these bits.

| | Depth 1 | Depth 2 | Depth 3 |
| --- | --- | --- | --- |
| Supply integrity, graded errors | 127.4 | 127.3 | 127.1 |
| Supply integrity, the short tower's errors ($2^{-132}$, and $2^{-140}$ for the history proof) | 127.4 | 127.2 | 127.1 |
| Theft, graded errors | 127.9 | 127.6 | 127.4 |

So a whole tower costs little more than one classical bit, and grading makes almost no difference. The short tower's narrower signer, which has 126.99 bits with an ideal hash and up to $2^{64}$ signatures (Theorem B of [its page](../signing/stateless-hash-signer.md)), would cost theft about one more. The ledger's guarantees against repeated values and on issuance need a further term for SHA-256, which solvency does not.

Theorem 5 lets us state the bound in the attacker's own budget instead, counted in priced BLAKE3 calls. We use deferred boxes and charge each reduction's time in full. This takes $2^{159}$ bits of free memory, and a cap on all honest work, the interfaces included, of say $2^{120}$ gates. With $e=g$, supply integrity at depth 3 then loses under one further bit at either $g_0/2$ or $g_0/4$. If the reductions must instead run the background on in-place circuits, at $0.84g_0$ for the BLAKEs and $1.37g_0$ for Keccak (Section 7 of the supplement), it loses about 3 and 7 bits at those two prices.

## 7. Tickets in place of caps

The reduction plays every honest node, so it runs every check that the attacker provokes. A top is about 100 kB, or $2^{19.6}$ bits, and checking one takes up to $2^{36.4}$ gates (Section 6 of [the supplement](graded-proof-towers-proofs.md)). By that count, an attacker who does nothing but send junk hands the next level a budget $2^{17}$ times its own. [The short tower](short-proof-tower.md) rules this out by assuming caps on checks and on decoding. Here we make the attacker pay for most checks, and let the size of blocks limit the decoding.

We need a few of the ledger's terms. A *payment* is two wallet proofs, and an *anchor* names the state of the chain that a list refers to. A *block prover* is anyone who makes batches, tops or seals, whether for a block or to relay to others.

### Who pays for what

Two conventions divide the work between the attacker and the game.

- **(C1)** Each bit that a machine hands to $\mathcal{G}$ costs it one gate. It may deliver honest messages by reference, and then only the bits of the reference count as having come in.
- **(C2)** $\mathcal{G}$ halts, and the attacker loses, once honest attempts at proofs pass a stated *load*. The load counts retries, tickets, tests of honest messages and redone rounds of wallet proofs. The same happens once honest machines have spent $2^{94.4}$ gates apart from mining, counted by nominal charges on $\mathcal{G}$'s view.

$\mathcal{G}$ asks an interface only once for equal arguments, which changes no view. Parties who skip the rules below, or whose randomness $\mathcal{A}$ sets, belong to $\mathcal{A}$, and their gates count in $t$.

A limit that the original attacker cannot pass may be easy to pass for a reduction, which has more gates. So we write each limit into the game, where it stays in force at every lower level.

**Lemma 7 (caps pass down).** Let $`\mathcal{G}^{*}`$ be $\mathcal{G}$, except that it halts, and the attacker loses, once some condition on its view fails.

(a) The condition "at most $t$ bits of messages came in" never fails against a machine of $t$ gates.

(b) Let the condition fail with probability $`\varepsilon^{*}`$ in the run pinched on $L_1$. Then the bound on $`\sqrt{P_{\mathcal{A}}}`$ in Theorem 1 of the short tower holds, in the box $\mathcal{F}$ or $\mathcal{F}^d$, for a $\mathcal{B}$ that plays against $`\mathcal{G}^{*}`$, with $`\Phi'+\sqrt{\varepsilon^{*}}`$ in place of $\Phi'$. Its Theorem 2 carries over in the same way.

(c) A nested game may pick any part of the children's lists, and may read the children to choose it.

*Proof.* Part (a) is (C1). For (b), take the halted real run as the $(q,c)$-run. Bound the probability of "event or halt", and count the halt as a failure. Lemma 2(b) bounds a failure by $\delta_1+y$, where $y$ is its amplitude in the pinched run, and this becomes $`\delta_1+\sqrt{y^2+\varepsilon^{*}}`$. For (c), a game and its box are one machine, and picking fewer lists only enlarges the event. ∎

### Two kinds of ticket

A *ticket* for a 32-byte value $\mathsf{v}$ is a proof of work on $\mathsf{v}$ under the top's hash $G$. Each type $b$ of ticket has a *price* $\pi_b$, which is roughly the number of queries that we can show it to cost.

The first kind is a partial collision: two nonces whose hashes under $\mathsf{v}$ agree on, say, 37 bits. It takes only two calls to test. An honest sender finds one in about $2^{19}$ calls, but the quantum search of [Brassard, Høyer and Tapp](https://arxiv.org/abs/quant-ph/9705002) needs only on the order of $2^{37/3}$ queries, and the price is $2^{11.3}$.

The second kind, a Merkle puzzle like that of [Coelho](https://eprint.iacr.org/2007/433), leaves a quantum attacker much less of an edge. The sender grows $2^{18}$ chains of 16 calls from $\mathsf{v}$ and commits to them in a tree. A challenge with 19 grinding bits then selects 16 chains to open. A cheater who grows only a share $\vartheta$ of the chains pays $\vartheta 2^{22}$ calls for them, and must then search for a challenge that misses the rest. Each try succeeds with probability at most $\vartheta^{16}2^{-19}$. If it searches by Grover's algorithm, the two costs balance at $\vartheta\approx 1/3$. That gives a price of $2^{20.4}$, against the honest sender's $2^{22.3}$ calls. The drawback is that a test takes about 500 calls.

In general we have the following types. We reserve kinds 13 and 14 of $G$'s tags for them.

- A *pair* of type $(\mathsf{n})$ is two distinct cells whose values agree on $\mathsf{n}$ fixed bits. Each has kind 13, with $\mathsf{n}$ in the tag, cv $=\mathsf{v}$ and a nonce. Its price is $\pi=2^{\mathsf{n}/3}/2$. Making one takes $1.26\cdot 2^{\mathsf{n}/2}$ calls on average, and we charge honest senders for a cap near $2^{\mathsf{n}/2+2}$.
- A *tree* of type $(\mathsf{N},\ell,o,w)$ has $\mathsf{N}$ columns of $\ell$ blocks, each chained from cv $=\mathsf{v}$, and the Merkle nodes above them. A challenge cell with $w$ grinding bits draws $o$ columns to open, either freely or one from each of $o$ equal strata. The walk from that cell reads $\mathsf{v}$, the type and the root. The price is $`\pi=\max_{\vartheta}\min\bigl(\vartheta\mathsf{N}\ell,\,(8\vartheta^o2^{-w})^{-1/2}\bigr)`$.

The first tree of a proof under $G$ looks like such a ticket, with the session id as $\mathsf{v}$. But it can be reused in many proof strings, so it does not limit the number of checks (Section 5 of the supplement). Our tree tickets are therefore *relay trees*. A relay tree is one that is made only as a ticket, on a digest of the whole string. Its blocks hold no data, and it has the tree number 15, which circuit files may not use. Its challenge cell has kind 14, a class of its own, with the type in the tag, and holds $\mathsf{v}$, the root and a salt $\mathsf{r}$. The value $\mathsf{v}$ fixes the type of its tree. The *ticket cells* are those of kinds 13 and 14 and the blocks of tree 15. Name, Check and the provers never call them.

We add an interface whose calls make and test tickets, and making them falls under Make. Its box accepts declared verdicts and stores them. A *label* pairs a value with a ticket type. It becomes *settled* when Make begins work on a ticket for it, or when such a ticket passes. It is *hostile* if the ticket came first, meaning that no honest party did the work.

### Prices add up

A price for one ticket is not enough. The attacker may work on all its tickets at once, in superposition, and hand in whichever happen to finish. We want it to pay the sum of their prices all the same.

We give the record a *weight* that is exponential in its total progress toward tickets. One step touches one cell, so it can multiply the weight only by a small factor, wherever it is aimed. When a ticket passes, the progress on its value turns into a permanent factor that grows with its price. The logarithm of the weight thus lies between a multiple of the prices collected and, with high probability, a multiple of the steps taken. The first lemma makes the upper bound precise for a record in superposition.

**Lemma 8 (weights).** Let $\mathsf{w}>0$ be a function of the history and $Z$ that is 1 at the start, and view it as a diagonal operator. Let the step $V_i$ have $\Vert\mathsf{w}V_i\mathsf{w}^{-1}\Vert\le\mathrm{e}^{u_i}$, and let $u$ be the sum of the $u_i$ along a branch.

(a) However the run is halted, it ends with $\mathsf{w}\ge 2^{64}\mathrm{e}^u$ with probability at most $2^{-128}$.

(b) Fix a cell $x\notin H$ and $Z'$. Let $Y$ be a set of values of density $d$, and let $y\ge 0$. As a function of the cell's contents, let $\mathsf{w}$ be $`\mathsf{w}_0`$ on $\bot$, $`\mathsf{w}_1\ge\mathsf{w}_0`$ on the values outside $Y$, and $`(1+y)\mathsf{w}_1`$ on $Y$. Then a query or call at $x$ has $`u_i\le\ln(\mathsf{w}_1/\mathsf{w}_0)+y\sqrt{8d}`$. If the step is pinched on $L$, only the values outside $L$ matter.

*Proof.* (a) The sum of $\mathrm{e}^{-2u}\Vert\mathsf{w}\psi\Vert^2$ over a frontier starts at 1 and never rises. Apply Markov's inequality.

(b) Steps are block diagonal in $(x,Z')$. Write $\mathsf{w}=\mathsf{w}'(1+yY)$, with $`\mathsf{w}_0\le\mathsf{w}'\le\mathsf{w}_1`$. Then

```math
(1+yY)\,U\,(1+yY)^{-1}=U+y\,YU(1-Y)-\frac{y}{1+y}(1-Y)UY.
```

The last two terms have orthogonal domains and ranges, and by (N1) each has norm at most $y\sqrt{8d}$. For a call, (N2) does the same for $S$, and $\mathrm{Rec}$ leaves $Z$ unchanged. Conjugating by $\mathsf{w}'$ costs a further factor $`\mathsf{w}_1/\mathsf{w}_0`$. Finally, a pinched step is diagonal on $L$, and $1-L$ commutes with $\mathsf{w}$. ∎

**Lemma 9 (the price of tickets).** Let $J_b$ count the hostile labels of type $b$, and let $`\pi_{\mathrm{max}}`$ be the largest price. Let $Q'$ count the queries on the branch, and the calls at ticket cells outside $H$ other than those of Make. In the run pinched on $L_1$, except with probability $2^{-128}$,

```math
\sum_b\pi_bJ_b\le 1.062\,Q'+377\pi_{\mathrm{max}}.
```

*Proof.* Put $`x_b=\pi_b/(8\pi_{\mathrm{max}})`$ and $a_b=1+x_b$, and take the weight

```math
\mathsf{w}=\mathrm{e}^{h/(8\pi_{\mathrm{max}})}\prod_b a_b^{\,y_b+J_b}.
```

Here $h$ is the number of entries that are blocks of tree 15, and $y_b$, defined below, measures the other progress toward type $b$. Both omit the cells that belong to a settled label. A cell of kind 13 belongs to its cv with the type in its tag. A first block, or a cell of kind 14, belongs to its value $\mathsf{v}$ with the type of tree that $\mathsf{v}$ fixes. A later block belongs where the first block below it does, and nowhere if the walk down its column finds none. By (F), outside $L_1$ all this can be read from $(x,Z')$, and a step at any other cell leaves $\mathsf{w}$ alone. Make settles its label first and calls each column from its first block on, so it never raises $\mathsf{w}$.

We show two things for each type. The first is that every step has $`u_i\le 1/(8\pi_{\mathrm{max}})=x_b/\pi_b`$, which is clear at a block. The second is that when a ticket raises $J_b$, the cells that become omitted had contributed a factor of at least $a_b$, so that $\mathsf{w}$ does not rise. We use $\ln a_b\le x_b$, and $a_b^y-1\le x_by$ for $0\le y\le 1$.

*Pairs.* Put $M=1.5\cdot 2^{\mathsf{n}/3}$. A label $(\mathsf{v},\mathsf{n})$ with $j$ entries contributes 1 to $y_b$ if two of them agree, as they do when its ticket passes, and $\min(1,j/M)$ otherwise. Suppose that $Z'$ has $`j<M`$ entries under the label, and no two agree. The values that complete a pair have density at most $j2^{-\mathsf{n}}$, so Lemma 8(b) gives

```math
\frac{u_i}{x_b}\le\frac{1}{M}+\Bigl(1-\frac{j}{M}\Bigr)\sqrt{8j2^{-\mathsf{n}}}\le\frac{1}{M}+\frac{2}{3}\sqrt{\frac{8M2^{-\mathsf{n}}}{3}}=2\cdot 2^{-\mathsf{n}/3}=\frac{1}{\pi_b}.
```

In any other case the label contributes 1 whatever the cell holds.

*Trees.* Let $\vartheta$ attain the maximum in $\pi_b$. If the walk from a challenge cell $z$ finds fewer than $\vartheta\mathsf{N}$ unerased columns, let $Y_z$ hold the values that pass the grinding and draw only those columns. Otherwise let $Y_z$ be empty. Its density is at most $\vartheta^o2^{-w}$, which for strata follows from the inequality of arithmetic and geometric means. Let $y_b$ count the cells $z$ whose value lies in $Y_z$, among those whose tag and label both have type $b$. By (F), only a step at $z$ changes whether $z$ counts, and it has $u_i\le x_b\sqrt{8\vartheta^o2^{-w}}\le x_b/\pi_b$. The pinched run is clean, so the walk from a passing ticket finds the columns that it opened. Hence either the value of $z$ lies in $Y_z$, or at least $\vartheta\mathsf{N}\ell\ge\pi_b$ blocks belong to its label. Each case gives a factor of at least $a_b$.

Since $x_b\le 1/8$, we have $\ln\mathsf{w}\ge\sum_b x_bJ_b/1.062$, while $`u\le Q'/(8\pi_{\mathrm{max}})`$. If the lemma's inequality ever fails, then $\ln\mathsf{w}-u\ge 377/(8\cdot 1.062)>64\ln 2$. Halt there, and apply Lemma 8(a). ∎

### Rules for nodes

A node can now test a relayed proof in stages, each paid for by the one before. The sheer length of the message pays for the two calls that test a pair. The pair pays for the 500 calls that test a tree, and the tree pays for checking the proof. The rules below arrange this, and limit the work that nobody pays for.

- **R1 (messages).** Unless a node has a stored verdict on a list and proof string, the string comes whole and uncompressed. Its anchor comes by value and is compared first. Batches stay with their block prover, and a Make that is refused counts as load. A wallet proof is dropped unread unless it has its format's length, $\ell_1\ge 2^{19.2}$ bits. Relays neither search for smaller nonces in it nor reset them.
- **R2 (relayed proofs).** Outside a block, a top or seal comes with $\mathsf{v}$ and two tickets, padded with zeros to $\ell_0\ge 2^{19.6}\ge 3g$ bits. The node rebuilds the list, which must fit in a block. It tests, by background code, that $\mathsf{v}$ is the BLAKE3 digest of the files, the list and the string. Next it tests a pair of type $(37)$ on the BLAKE3 digest of $\mathsf{v}$ and the tree's bytes, and then a relay tree of type $(2^{18},16,16,19)$ on $\mathsf{v}$. Last, the node runs Name and Check. A failure before Check stores no verdict on the list and string.
- **R3 (blocks).** A node is configured with a threshold of work and a block hash. Under a header that passes the threshold, or that is an ancestor of that block, a node tests the work and the digests, and then up to 27 strings with no tickets. Under any other header R2 applies. A sender may remake the tickets for its own chain, with $\mathsf{r}$ fixed.
- **R4 (rates).** A node defers any block whose height exceeds 9/8 of the block times elapsed, by an honest clock, plus $2^{10}$. Block provers, senders who remake tickets, and provers who serve strangers work at a stated rate and size. A payment is proved at most 32 times, and an attempt stops at four times its mean number of calls.

No node can count block provers or their proofs, so those limits enter as the load of (C2). And checks under headers still need a cap, which we assume.

- **(W)** Mining is free, up to $n_W$ headers that spare their strings the tickets under R3. Beyond that $\mathcal{G}$ halts.

There are two options. Tickets that are mined with the block would remove (W). And a pair of type $(27)$ on each wallet proof, with $\mathsf{v}$ formed as in R2, would put a price on those as well.

None of R1 to R4 changes a byte of a block. But R3 and R4 do decide which blocks a node accepts, so nodes may split. We do not show agreement or liveness under these rules.

### The reduction's time

The rules bound the reduction's time by a linear function of the attacker's. Say that the interfaces spend $c_b$ calls and $t_b$ other gates *behind* a ticket of type $b$, on the tests that they run because it has passed. Those at ticket cells count in Lemma 9's $Q'$, as though the attacker had made them, and we deduct all $c_b$ from the price.

**Theorem 6 (tickets; a sketch).** Assume (C1), (C2), R1 to R4 and (W). Put $`\pi_b^{*}=\pi_b/1.062-c_b`$, which must be positive, and

```math
Q^{*}=\frac{t}{g}+355\pi_{\mathrm{max}},\qquad\varrho=\max_b\frac{sc_b+t_b}{\pi_b^{*}}+2^{\theta+2}\max_b\frac{c_b}{\pi_b^{*}}.
```

Let $`\mathcal{G}^{*}`$ halt when $`\sum_b\pi_b^{*}J_b>Q^{*}`$, or when more than $t$ bits have come in. Let the attacker also win, and the game halt, if two inputs share one of R2's digests or a digest under a header.

Then the deferred bound of Theorem 1 of the short tower holds, with the distance of its Lemma 5 and with $\Phi+2^{-64}$ in place of $\Phi$, at $t/g$ queries and $`c+t/g+Q^{*}\max_b c_b/\pi_b^{*}`$ calls. Its reduction $\mathcal{B}$ plays against $`\mathcal{G}^{*}`$ and has at most

```math
\max\bigl(\kappa,\;1+2^{\theta+2}/g+2s/\ell_0\bigr)\,t+\varrho Q^{*}+sc+t_1+t_2
```

gates. Here $c$ and $t_1$ cover the load and the tests of $n_W$ blocks, and $t_2$ decodes one chain. Attempts may abort, and block provers may be corrupted at any time.

At the lower levels the caps are part of the game, so Theorems 1 and 4 apply as they stand to $`\mathcal{G}^{*}`$, which tests at most $t/\ell_1$ malicious wallet proofs. If wallet proofs carry tickets, it tests at most $`Q^{*}/\pi_b^{*}`$ of them, and $\ell_1$ takes the place of $\ell_0$ above.

*Proof sketch.* We take the ledger's limits on a block as given, and have no separate step for aborts or for corrupted block provers.

The added way to win is a collision of BLAKE3 off the slices, and joins the last reduction's collision term. Let $\mathcal{B}$ be the short tower's reduction, playing the interface for tickets by calls. The tests under R3 and honest uses of Name call no ticket cell, and $c$ and $t_1$ cover them. Rebuilding a list and computing R2's digests is background code, which $\mathcal{G}$ runs and $\mathcal{B}$ does not. It counts toward the cap of (C2), and so enters only the budget of the last reduction. A message causes at most two new calls, apart from those behind a label that it settles. So a branch on which $\mathcal{A}$ makes $j$ steps and sends $j'$ messages has $jg+j'\ell_0\le t$ and $Q'\le j+2j'+\sum c_bJ_b$. Lemma 9 gives

```math
\sum_b\pi_b^{*}J_b\le j+2j'+355\pi_{\mathrm{max}}\le Q^{*},
```

and Lemma 7 lets us pass to $`\mathcal{G}^{*}`$.

Count gates as in Theorem 3 of the short tower. The cost is linear in $(j,j')$, so it is largest when $\mathcal{A}$ spends everything on steps or everything on messages, which gives the maximum. As $j+2j'\le t/g$, a table sized for $t/g$ steps holds the queries and the calls of messages together. The work behind tickets costs at most $`\varrho Q^{*}`$. The picks are bounded by R4's limit on the height of the chain, and by the size of a block. Since a top must use the least format with room, a block names at most 60 batches of two-item payments, and we allow 96 (Section 6 of the supplement).

### What tickets cost

With [tickets.c](../../code/recursion/graded-proof-towers/tickets.c), the two tickets of a top take $2^{22.4}$ calls and 0.17 core-seconds to make, or 0.93 in scalar code. They add 7.3 kB to a top of about 100 kB, and take under 0.1 ms to test. The optional ticket on a wallet proof takes 40 bytes and 0.5 ms, or 2.6 in scalar code.

Before it tests a ticket, a node hashes the list, the string and the tree's bytes, for at most [$2^{10.2}$ gates](../../code/recursion/graded-proof-towers/ticket_prices.py) per bit received. (A message delivered by reference is honest as a whole, and its tests are load.) An attacker with $2^{81}$ gates, about the most that Section 8 considers, uses up about a tenth of the cap of (C2) in this way. Junk wallet proofs with no tickets take more. At the $2^{12.8}$ gates per bit that Section 6 of the supplement charges for one pass, the same attacker uses up two thirds of the cap. With both of a node's passes charged, at twice that rate, about $2^{80.6}$ gates suffice to reach the cap and so to halt $\mathcal{G}$. In Section 8's table of bits, only the top of the seal's range for supply integrity, at $2^{80.7}$ gates, comes that far.

Work this cheap will not stop a flood. What it buys is that anyone may aggregate wallet proofs and relay the result, with the reduction still affordable. [ticket_prices.py](../../code/recursion/graded-proof-towers/ticket_prices.py) computes the prices of these and other types.

## 8. A whole tower against a quantum attacker

We can now follow a quantum attacker's budget down the tower, and see what the graded errors of Section 1 leave. The result is what our argument guarantees in the ideal model, and a low figure is not an attack.

### The nested bound

Number the levels from the top, starting at 0. Let $T_0=t$ be the attacker's gates, let $`T_{i+1}`$ be those of level $i$'s reduction, and let $d_i$ be the distance of that reduction's table. We take these from Theorems 4 and 6, with the table of Lemma 6. Each level must bear its whole budget as $q=T_i/g$ queries, so the amplitude of a win at level $i$ is at most

```math
x_i=\delta_0+\delta_u+\sqrt{(x_{i+1}+d_i)^2+\Phi^2}.
```

At the top, $\Phi$ includes the $2^{-64}$ of Theorem 6. Below the last level, a win is a collision. There we add the honest parties' code to the budget, and let $x^2$ be the sum of $3.6q^3p$ over BLAKE3 and TurboSHAKE128. Charging SHA-256 too would cost about 0.1 bit at most.

Theft picks only one payment, so it decodes far less, but it adds about $4q^22^{-152}$ for a forgery, with honest code counted there as $2^{80}$ calls. That is the form of Theorem B′ of [the page on the wide signer](../signing/recursive-hash-signer.md). Appendix E of [the graded tower and the seal](../short-proofs/graded-tower-seal.md) extends it to callers of the cipher. We take $2^{30}$ keys, each of which keeps to $2^{64}$ signatures. The form for the cipher takes 256-bit seeds as given, whereas the ledger derives its keys. So our figures for theft by a caller of the cipher assume that the form extends to derived keys. They include the least value and the low end in both rows for theft below.

We count $t$ in priced Keccak calls, and find the bits by solving $x_0=1$. A bound is *vacuous* if $x_0>1$ already at $2^{20}$ such calls.

### What we assume

- **The model.** Each level takes one use of the heuristic, here for games that depend on $t$, and theft takes the further assumption of Section 2. The boxes are deferred, so extraction happens only at the end.
- **Prices.** The price $g$ of each hash is a guess. Appendix A of [the graded tower and the seal](../short-proofs/graded-tower-seal.md) derives the gates of the tables part by part. Machines have $2^{104}$ qubits of quantum RAM, which is free when idle, and Lemma 6 leans on the low price of a swap.
- **Rules.** Honest nodes keep R1 to R4, with honest clocks, for 50 years. Mining is free, and (W) allows $n_W=2^{31}$ headers, or about 100 per block. These are counted at the lowest threshold in use among honest nodes, so (W) supposes that thresholds follow the chain's work. The reductions mine for free too, so the heuristic and the assumption on generic collisions below are taken for machines with a free miner beside them.
- **Load.** A *close* is one honest attempt at a top with its batches, or at a seal, whether for a block being mined, for a retry or for relay. We assume a number of closes per block, summed over all block provers, and 64 remade tickets per block. We also take 96 batches as the most that a block names, which Section 7 shows only for two-item payments. The cap of (C2) on all honest work, $2^{94.4}$ gates, is about fifty million core-years, for a core that runs [$2^{43.8}$ gates' worth of field products per second](../../code/recursion/graded-proof-towers-proofs/product_rate.c). It includes wallets' scans, which the short tower leaves free.
- **The reductions.** Section 6 of [the supplement](graded-proof-towers-proofs.md) counts what each proof costs to make, test and decode, and states three assumptions. The first caps the number of terms in the circuit files (*program sizes*). The second lets the reduction check a wallet proof in one pass, where nodes make two (*single programs*). The third is that $3.6q^3p$, which it proves for a random function, also holds for the two real hashes (*generic collisions*).

### The bits

We price three cases. The attacker may call only the hash. It may call the cipher, with the reductions paying the same price $e=g$ for the background; this assumes that machines keep their priced two-way calls at every level, as in Section 6 of [the short tower](short-proof-tower.md). Or it may call the cipher, with the reductions paying for explicit circuits, the *counted circuits* of Section 7 of the supplement. These cost $2.54g_0$ for BLAKE2b, $2.60g_0$ for BLAKE3 and $4.16g_0$ for Keccak, since the direction of a step may itself be in superposition.

A *range* below runs over the first two cases and over prices. The BLAKEs cost $g_0/4$ or $g_0/2$, and Keccak costs the same share of its own $g_0$, or up to $0.9g_0$. The *low end* is the least value over all three cases. For 32 closes of 500 payments per block, which is 6.7 payments per second, and with no tickets on wallet proofs, [graded_variants.py](../../code/recursion/graded-proof-towers/graded_variants.py) gives these bits.

| | Range | Low end |
| --- | --- | --- |
| Tower (depth 3), supply integrity | 60.0–63.4 | 58.0 |
| Tower, theft | 58.6–60.7 | 57.7 |
| Seal (depth 2), supply integrity | 62.3–64.4 | 62.0 |
| Seal, theft | 58.7–60.7 | 58.7 |

The tower's low end shows why we grade. An attacker with $2^{58.0}$ Keccak calls can make $2^{57.6}$ queries at the top. Its reduction can make $2^{63.5}$ at the batch, the next $2^{67.0}$ at the wallet proofs, and the next $2^{73.8}$ at the history proof ([bounds.py](../../code/short-proofs/graded-tower-seal/bounds.py)). By the table of Section 6, the wallet proofs are then at their limit, and they make up most of the bound. A history proof at $2^{-140}$ would be far past its own. For theft there is a second limit, the signer, whose attacker must run all the tests of malicious wallet proofs.

These bits measure the attacker's whole budget, classical gates included, and as classical work it is modest. The tower's range for supply integrity is $2^{75.3}$ to $2^{80.0}$ gates, or about 100 to 2,500 core-years at the rate above. Its low end, $2^{73.3}$ gates, is some 20 core-years, and the seal's range reaches about 4,000. The bounds say nothing of a quantum attacker who also does more classical work than that. Even one node that ignores the rules, and so counts as part of the attacker, could be driven past the tower's low end.

### The idle bound

The reductions replay 50 years of honest work and decode the whole chain, whatever the attacker does. So the bound does not start from zero. The *idle bound* is $x_0^2$ for a caller of the cipher who does next to nothing, with all tests and picks still charged. The bound hardly rises from there up to $2^{52}$ calls. [Here it is](../../code/recursion/graded-proof-towers/graded_bits.py) at $e=g$, for closes of 500 payments, rounded up to a power of two.

| | 8 closes, first price | 8 closes, $g_0/2$ | 8 closes, $g_0/4$ | 32 closes, $g_0/4$ |
| --- | --- | --- | --- | --- |
| Tower, supply integrity | $2^{-12}$ | $2^{-10}$ | $2^{-7}$ | $2^{-5}$ |
| Tower, theft | $2^{-14}$ | $2^{-11}$ | $2^{-8}$ | $2^{-6}$ |
| Seal, supply integrity | $2^{-15}$ | $2^{-14}$ | $2^{-11}$ | $2^{-10}$ |
| Seal, theft | $2^{-16}$ | $2^{-14}$ | $2^{-11}$ | $2^{-10}$ |

With counted circuits, the tower's entries in the last column rise to $2^{-4}$ and $2^{-5}$. Going below 8 closes helps little: at two per block and $g_0/4$, the tower's idle bound for supply integrity is still $2^{-8}$. In none of these cases does any budget bring the bound down to $2^{-20}$.

### Where the bounds become vacuous

The idle bound grows quickly with the load, so the room above our assumptions is limited. The next table varies one of them at a time, for the tower's low end on supply integrity.

| | Assumed | Not yet vacuous | Vacuous |
| --- | --- | --- | --- |
| Closes of 500 payments per block | 32 | 128 | 256 |
| Or closes of 6,000 without memos, for 80 payments per second | | 48 | 64 |
| Headers $n_W$ | $2^{31}$ | $2^{36}$ | $2^{37}$ |
| Batches per block, with the tops' decoding scaled to match | 96 | 2,048 | 4,096 |
| All loads of gates, as a multiple of those charged | 1 | 4 | 8 |
| Honest gates | $2^{94.4}$ | $2^{98}$ | $2^{98.4}$ |
| Least price of a hash | $g_0/4$ | $g_0/8$ | $g_0/16$ |

Before the collapse the bits fall slowly. Doubling all loads of gates takes the low end from 58.0 to 57.6, and doubling them again to 56.7. The seal is sturdier. It survives every entry of the last column but the $2^{98.4}$ honest gates. At $2^{99.4}$ honest gates, every figure in the table of bits is vacuous.

Two kinds of honest work are large enough to compare with these counts of gates. Scans count toward the cap. An ML-KEM-768 decapsulation takes [about $2^{25.6}$ gates](../../code/quantum-proofs/quantum-ledger-reductions-set/honest-work/honest_work.py), so $2^{30}$ accounts that try eight keys on every payment spend $2^{91.9}$ gates in fifty years at 500 payments per block, under a fifth of the cap. They would pass it from about 2,800 payments per block, but a block has room for only [1,170 with such ciphertexts](../../code/systems/recursive-design-specification/bytes.out). The default memo of [the recursive design](../systems/recursive-design-specification.md) takes ML-KEM-1024, whose matrix has 16 entries for 9. That is under twice the work, on at most 923 payments per block, and so also under the cap. Mining does not count. One solution of Equihash (200, 9) takes [about $2^{36.7}$ gates](../../code/quantum-proofs/quantum-ledger-reductions-set/honest-work/honest_work.py), so fifty years at $10^9$ solutions per second are about $2^{97}$ gates, and at $10^{10}$ over $2^{100}$. In its own model, Claim (mining) in Section S3 of [the supplement on segments](../quantum-proofs/quantum-ledger-reductions-segments.md) removes nearly all of honest miners' work if the proof of work is a further random oracle.

### What each choice is worth

If relayed proofs were only padded, with no tickets, the tower and the seal would each lose over ten bits of supply integrity. With tickets, relaying is nearly free: forbidding it altogether, and making blocks below R3's threshold wait, would gain about half a bit. Tickets mined with the block would remove (W) and leave the figures much as they are. Letting relays search for smaller nonces, which R1 forbids, would cost up to about 8 bits.

Tickets on wallet proofs raise the range for theft by 1 to 3 bits in the tower, and by about 4 under a seal. At 8 closes, round errors of $2^{-138}$ or $2^{-140}$ in the wallet proofs would raise the tower's low end for supply integrity by about 1 or 2 bits. At 32 closes and without the cheaper table of Lemma 6, it would fall from 58.0 to 57.4.

The lowest level and the signer matter most. Even at 8 closes of 500, the short tower's history proof, at $2^{-140}$, makes the tower's low end for supply integrity vacuous and leaves its range at 51.9 to 54.5 bits. The short tower's signer, at $2^{-127}$, makes the bound on theft vacuous. Appendix A of [the graded tower and the seal](../short-proofs/graded-tower-seal.md) tabulates more cases.

## 9. What the results rest on, Lean, and related work

### Where the hypotheses come from

**Round errors.** Condition (i) and the values of $\varepsilon$ come from our analysis of [the tower's inner protocols](../short-proofs/tower-inner-protocols.md). That page treats the short tower's shapes, and Appendix B of [the graded tower and the seal](../short-proofs/graded-tower-seal.md) the graded ones. The analysis rests on [the polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md) for Reed–Solomon codes, and on Theorem 1 of [the page on folded openings](../short-proofs/folded-tower-openings.md). Published coding theorems give the same wallet proofs a weaker guarantee, of 37 to 39 bits per round against our 132 to 136, when applied to one of the test's pairs of seeds (Section 6 of that last page). Our compositions of those theorems raise this to 45–46 bits, or to 53–55 with an extractor that list-decodes (Appendix F of the graded tower and the seal).

**Correct circuits.** For condition (ii) we rely on a mechanical check of the circuits, which runs as compiled code and is described below. Only the seal's level also has [a proof on paper](masked-wallet-aggregation.md), which yields wallet proofs in the long form of Section 5.

**Zero knowledge.** [The page on masked proofs](../zero-knowledge/masked-proof-hiding.md) proves (Z) for the short tower's shapes, but for the bound on the sampler's gates, which we assume. By its Theorem 5, the sampler draws uniform words and solves the verifier's linear equations for the rest, and the tests of its nonce rule read only challenges. Appendix C of [the graded tower and the seal](../short-proofs/graded-tower-seal.md) carries these results over to the graded shapes.

**The ledger and the signer.** The game and its last reduction are those of [the ledger](../systems/hash-signature-ledger.md) and of [the tower design's end-to-end argument](../systems/tower-design-end-to-end.md). The signer's $2^{-152}$ is rounded from the 151.98 bits that [the wide signer](../signing/recursive-hash-signer.md) reaches with an ideal hash and 256-bit seeds.

**Layouts.** Theorem 1 applies to a level once its circuit files meet (V1) to (V3) for the tables of Section 5. That asks for distinct start values, for a first stage of the batch that holds a root and the list, for roots of the batch that fill $w_1$, and for constraints in each parent circuit that force the inputs of the tables on every accepted string. Proposition 1 and the classical sums also ask that each counter constant serve only one shape of history proof, and no other format. The hash calls of the relations must stay off both BLAKE3 slices. All these are hypotheses on the circuit files. Section 9 of [the inner protocols](../short-proofs/tower-inner-protocols.md) and Section 4 of [the recursive design's inner proofs](../short-proofs/recursive-inner-proofs.md) specify formats that meet the first three. For the last, [a script](../../code/systems/tower-specification/circuits/calls.py) [lists](../../code/systems/tower-specification/circuits/calls.out) what our wallet circuits force on the lengths, flags and counters of their calls.

**Extraction.** The extractors of condition (i) run in polynomial time (Lemma 1 of [the end-to-end argument](../systems/tower-design-end-to-end.md)), but we need a count of gates. Lemma (decoder) in Section 6 of [the supplement](graded-proof-towers-proofs.md) shows that an error-correcting decoder can take their place, and bounds its products on every input. The loads of Section 8 are counted for it. On real [batches](../../code/shared/wallet-proof/batch/extract.out) and [history proofs](../../code/sets/pruned-epoch-nonspend/child/decode_times.out), its products stay within those counts.

### Lean

[Lean](../../lean/recursion/graded-proof-towers) checks the extraction at each level, starting from the bytes of the circuit files and using only its standard axioms. Its theorems assume that the files pass a mechanical check, `okGraded`, which runs as a compiled program outside the proofs, like [the short tower's](../systems/proof-tower-machine-checks.md). The check reads each level's round error from the files and tests it against the grinding bits and the opened columns, and a further test, `margins`, says that the errors of the tops and seals, the batch and the wallet proofs are at most the graded ones. Our graded files pass both in [a run](../../code/short-proofs/graded-tower-seal/proofs/test.out) of `relSpread`, which contains them (`relSpread_graded`). A use of the theorems on those files also trusts Lean's compiler and runtime. The check shows soundness only, since a wallet verifier's program with spare constraints passes too. Completeness, and the fact that no circuit contains $G$, are outside it.

For one set of files, and at one level whose hash is ideal, an accepted proof then decodes to what lies beneath it, except on a rare event (`FinGraded`, `FinGradedN`, `FinQThree`). Under further checks of the circuits, which `relSpread` also contains, `imageSpread_end` adds the history proof and goes on to the ledger. At the graded errors, `bitsGraded` and `bitsGradedQ` evaluate the bounds on those events, and `classical_steps` and `quantum_steps` join the first three columns below to files that pass `margins`.

| Bits of one level in Lean | Top | Batch | Both wallet proofs | History proof |
| --- | --- | --- | --- | --- |
| Classical, with $G$ random and the ciphers ideal | 128.43 | 128.12 | 128.12 | 128.49 |
| Quantum, with forward queries to a random function | 64.9 | 66.9 | 66.9 | 78.9 |

Lean pays $\varepsilon$ once for both shapes, as we do, and `Lf.menu` extends this to a menu of wallet proofs with distinct start values. Its classical figures for the batch and the wallet proofs are below ours because it has $5c^2p/6$ for our $c^2p/2$. The quantum row is for an attacker that is a sequence of linear steps and queries, whose view of the compressed oracle is that of a random function. It counts every call as a query and reads the record only at the end, so it corresponds to Lemma 2(b), and not to Theorem 1. Appendix D of [the graded tower and the seal](../short-proofs/graded-tower-seal.md) describes forms for the tower and the seal with smaller constants for the wallet proofs, and for one level against quantum queries to a cipher in both directions.

`FinYGradedN` adds up the top, the batch and the wallet proofs for one classical attacker, and `imageSpread_one` includes the history proof. Neither counts collisions of the ledger's hashes, or time. In place of our heuristic they take a knowledge hypothesis at each level, that the log of the attacker's real calls decodes as often as that of some ideal run. This comes close to assuming each step's conclusion, and what the theorems add is that the steps fit together. The hypothesis is false for an attacker who replays proofs or hashes outside the log.

On hiding, Lean has a form of (Z) (`nlZ`), and of classical hiding by planted columns with no extraction beside it (`nlK`, `nlR`). They assume conditions on a wallet proof's shape. The theorem `hide_img` is for files that also pass a second check, `okZ`, as ours do in the same compiled run. It shows that both wallet proofs meet those conditions. It also gives zero knowledge for the tops, up to the first commitment level, with a simulator that is handed a table which meets the constraints of the top's program but need not match the list or the anchors. So it needs passing batches, for any list. These theorems concern the provers as Lean writes them out, and not our code. Their other hypotheses remain, as do the gaps listed in part 6 of [the supplement on masked proofs](../zero-knowledge/masked-proof-hiding-completeness.md).

The folder also treats a variant whose batch verifies lattice signatures in place of the wallet proof that shows spend authority. It has a compiled check of its own, `okM`, which [our files for it pass](../../code/keys/either-order-signing/lane/check.out). `OneFin` bounds each classical step down to the payment's remaining wallet proof, and `OneY` and `EndM` add them up under knowledge hypotheses. These stop short of the ledger. They bear on supply integrity only if the code for those signatures computes no oracle, and say nothing about theft.

Lean's layouts are its own, and drop some fields of the tags. It does not cover our tables, Lemmas 1, 3 and 5 to 10, the theorems of this page, running times, or our code outside Lean.

### Related work

[Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) bound the security of proof-carrying data built from straight-line extractors, and their Section 2.3 states a single classical conjecture for hash-based recursion, where we use a heuristic at each level. Our Lemmas 1 and 2 owe (F) to Lemmas 6.5 and 8.8 of [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834), who state it for clean records of one untagged oracle.

One might hope to skip the layouts, and replace each hash chain by a random oracle. Classically, [Dodis, Ristenpart and Shrimpton](https://eprint.iacr.org/2009/177) justify this for Merkle–Damgård when all inputs are public, but [Hosoyamada](https://eprint.iacr.org/2026/128) shows that such public indifferentiability fails against quantum queries. The rule of Lemma 3 is from Theorem 1 of [Bertoni, Daemen, Peeters and Van Assche](https://eprint.iacr.org/2009/210), on sound hashing modes, a subject that [Daemen, Dusenge and Van Assche](https://eprint.iacr.org/2011/459) and [Gunsing](https://eprint.iacr.org/2022/283) pursue for permutations and block ciphers. Transcripts and Merkle trees built on a permutation are studied by [Chiesa and Orrù](https://eprint.iacr.org/2025/536), by [Coratger, Khovratovich, Mennink and Wagner](https://eprint.iacr.org/2026/089) and, for hiding against quantum queries, by [Huang et al.](https://eprint.iacr.org/2026/146)

A term of order $c^2p$ also appears in the Merkle extraction of [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116), of [Chiesa and Fenzi](https://eprint.iacr.org/2024/724), and of [Feneuil and Rivain](https://eprint.iacr.org/2025/1085). [Chiesa and Yogev](https://eprint.iacr.org/2021/188) bound [Micali](https://doi.org/10.1137/s0097539795284959)'s construction, with domain separation, without any square term, as long as digests have at least $2\log_2c+6$ bits. We leave open whether our bound is tight in that range.

The closest result to Lemma 9 is Theorem 5.19 of [Dong, Liu and Wu](https://eprint.iacr.org/2024/831), a direct product theorem for the compressed oracle that covers salted collisions, our pairs. [Liu and Zhandry](https://eprint.iacr.org/2018/1096) and [Cojocaru et al.](https://eprint.iacr.org/2019/1150) also bound the quantum cost of many solutions, and [Chung, Fehr, Huang and Liao](https://eprint.iacr.org/2020/1305) that of one proof of sequential work. [Stebila et al.](https://eprint.iacr.org/2010/649) and [Alwen and Tackmann](https://eprint.iacr.org/2017/945) treat the classical cost of many puzzles, and [Park and Spooner](https://eprint.iacr.org/2022/1423) discuss collisions as proofs of work.

Proofs of work have served reductions before. [Bitansky, Canetti, Chiesa and Tromer](https://eprint.iacr.org/2011/443) use one to bound an extractor's time (their Theorem 5.5), and [Fitzi, Kiayias, Panagiotakos and Russell](https://eprint.iacr.org/2021/1379) suggest one to limit the false proofs that their reduction would have to check (in the proof of their Lemma 13). [Garay, Kiayias and Panagiotakos](https://eprint.iacr.org/2017/775) state a cap on the adversary's messages as an assumption. For provers whose randomness is faulty or reset, against which Theorem 3 mixes a seed with a fresh word, see [Aranha, Orlandi, Takahashi and Zaverucha](https://eprint.iacr.org/2019/956) and [Abdolmaleki et al.](https://eprint.iacr.org/2026/1036)

Two of our own pages reach parts of these results by other routes. The one on the inner protocols proves the case $q=0$ of Theorem 1 with no table of squeezes. The one on masked proofs hides wallet proofs beside extraction by programming a single point, whereas Theorem 3 plants columns and so obtains the hiding box.
