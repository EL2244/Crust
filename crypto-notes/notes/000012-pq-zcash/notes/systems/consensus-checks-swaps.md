# What consensus must check, and swaps without a shared transaction

[Tachyon](../../01-tachyon.md), a proposed protocol for Zcash, moves most of the work of preventing double spends into the spender's proof. A note has a fresh nullifier in each *epoch*, a fixed run of blocks, and its spender proves that the old ones never appeared. Validators can then forget the past. They still keep the nullifiers of two epochs, however, and reject repeats. Why can't the spender's proof absorb that last check too? And since validators have to make it, what else can it do?

**What must be checked.** A proof can account only for the transactions that it has seen. Suppose that a laptop and a phone share a balance of 10, and each spends 7 before hearing of the other. Both proofs are true, and together they spend 14. We say that each transaction is *blind* to the other. We show that such blindness is the whole difficulty. A set of transactions and all its subsets are safe, whatever the hidden amounts, exactly when blindness forms no cycle among those that draw on the same money (Theorem 1).

Validators usually break these cycles by making each transaction name some *keys*, such as nullifiers, and accepting each key only once. We count the keys that this takes. Suppose that any unspent note can be spent alone at any block, that a spend stays valid through the next epoch, and that no key is shared by spends of different notes or by spends made two epochs apart. Then a spend of $k$ notes from earlier epochs needs $2k$ keys, unless it is made at the very end of an epoch (Corollary 2). Publishing each input's nullifiers for this epoch and the next meets that bound exactly.

**A swap.** A key that is accepted only once also gives everyone a final answer to the question "what landed there?" That is enough for two people to swap assets atomically in two separate transactions, with no shared one. We work in a model of [the thin ledger](thin-ledger.md), where each transaction belongs to a hidden account and names a single key, the account's next pseudorandom *tag*.

Say that Alice will give 50 of one asset for 70 of Bob's. The deal names the next tag of each account. Alice sends a transaction, her *leg*, which debits 50 and pays a note to *herself*. That note is worth Bob's 70 if both legs land at their tags by a deadline, and her own 50 otherwise. Bob's leg is the mirror image. Each tag is written only once, so the two notes must get the same answer, and they have it by the end of the epoch. Validators never evaluate the condition. Each owner proves it privately, when claiming the note.

Theorem 6 shows that these swaps create no value, that both legs take the same branch, and that a party's seed and the chain suffice to open the payout or refund. The partner, the miners and even the party's own computer may be malicious, as long as the signing device is honest. Spending the payout can take a top-up, for instance to pay the fee.

The theorem assumes that witnesses can be extracted from the ledger's proofs, and otherwise rests on collision resistance, signatures and a PRF. It extends to quantum attackers under a condition on the extractor (Section G). Given the witnesses and no collision, Lean proves that no value is created and that both legs take the same branch. Our privacy result is narrower. When both parties and their computers are honest, it hides a leg's new fields from passive outsiders, in the classical random-oracle model (Lemma 6).

**What the swap costs.** We compute that two legs take 383 bytes, with 256-bit digests and tags, at 100 transactions per second. Their proofs are merged into the block's proof, which we do not count, and the swap adds 60 hash calls to a wallet's circuit of 1,854. A shared transaction that both parties approve takes 227, but visibly joins its two halves. The exchange-or-cancel design of Zexe ([Bowe et al.](https://eprint.iacr.org/2018/962)) would be smaller than two legs in this ledger too, at 296 bytes, or 376 with a memo for recovery. It can also cancel at once, though one of its transactions shows a second key.

Two legs also take time. Bob waits for Alice's leg, and any other transaction from his account in the meantime aborts the deal. If he walks away, her money can stay locked until the epoch ends, up to 3.6 days. He can give her a way to abort early, and then each of them has an option to back out. Finally, one of the two assets must be the one that pays fees, and a leg's memo size and fee are visible.

Sections A to D are finite combinatorics. Much of it is classical mathematics in a new setting, and Section I gives the sources. Names in code type beside a statement are those of [its Lean proof](../../lean/systems/consensus-checks-swaps/). A reader who wants only the swap can start at Section E.

## A. When true proofs add up

We want one model for ledgers of notes and ledgers of accounts. Call a transaction a *write*, and a piece of incoming money a *credit*. The spender of a note proves "my inputs cover what I pay". The holder of an account proves "my credits cover what I pay, plus all that I have paid before". Both have the same form: the credits that I claim cover the outflow of the writes that I see.

Formally, each write $w$ has a finite set $V(w)$ of writes, with $w\in V(w)$, and a finite set $K(w)$ of credits. We say that $w$ *sees* $x$ if $x\in V(w)$, that it is *blind* to $x$ otherwise, and that it *claims* $c$ if $c\in K(w)$. To see a write is thus to count its outflow, which is more than knowing that it exists.

An *outflow* $o$ gives each write a natural number, and a *valuation* $v$ gives each credit one. We write $o(A)$ and $v(C)$ for sums over sets, and $`K(A)=\bigcup_{w\in A}K(w)`$. The *check* of $w$ in a finite set $A$ is

```math
o(A\cap V(w))\le v(K(w)).
```

The set $A$ is *solvent* if, for all $o$ and $v$, the checks of its members imply $o(A)\le v(K(A))$. We quantify over all amounts because validators cannot see them. By scaling, nonnegative rational amounts give the same notion. Several assets are treated one at a time.

A *blind cycle* is a list $w_1,\ldots,w_g$ of distinct claimants of one credit, in which each is blind to the next and $w_g$ is blind to $w_1$. Every write sees itself, so $g\ge 2$. The laptop's and the phone's payments form a cycle of length 2, which we call a *blind pair*.

**Theorem 1 (blind cycles; `blind_cycles` for the equivalence).** For a finite set $S$ the following are equivalent.

- (a) Every subset of $S$ is solvent.
- (b) Every nonempty set $A\subseteq S$ of claimants of one credit has a member that sees all of $A$, which we call a *top*.
- (c) $S$ contains no blind cycle.
- (d) For each credit $c$, its claimants in $S$ have a linear order in which each sees all earlier ones. The orders of different credits may be unrelated.

Moreover, a blind cycle of length $g$ passes its checks with every outflow equal to any $\varphi\ge 1$ and total credit $(g-1)\varphi$, so it can multiply money by $g/(g-1)$. If the $g$ claimants are all blind to each other, total credit $\varphi$ suffices, and the factor is $g$.

The interesting direction is from (d) to (a), since there may be no single order in which to replay the writes. We instead cancel one unit of outflow against one unit of credit at a time.

*Proof.* (b) implies (d): remove a top of the claimants, place it last, and repeat on the rest. (d) implies (c): a claimant is blind only to later claimants, so a cycle would ascend forever. (c) implies (b): if $A$ has no top, then every member is blind to some member of $A$, and following such steps in a finite set leads to a blind cycle.

(a) implies (b): let $A$ be a nonempty set of claimants of $c$ with no top. Put $o=\varphi$ on $A$, $v(c)=(|A|-1)\varphi$, and $v=0$ elsewhere. Each $w\in A$ misses a member of $A$, so its check in $A$ holds, while $o(A)=|A|\varphi>v(K(A))$. A blind cycle has no top, which gives the first factor. If all members are blind to each other, each check reads $\varphi\le v(c)$, which gives the second.

(d) implies (a): property (d) passes to subsets, so it suffices to treat $S$. We prove a little more, by induction on $o(S)$: if the checks of the writes with positive outflow hold, then $o(S)\le v(K(S))$. This is trivial when $o(S)=0$. Otherwise take $w$ with $o(w)>0$. Its check gives a credit $c\in K(w)$ with $v(c)>0$. Let $b$ be the earliest claimant of $c$ with $o(b)>0$, and lower both $o(b)$ and $v(c)$ by one.

Consider a write $x$ whose outflow is still positive. Its check held before the change. If $x$ claims $c$, then it is $b$ or comes after $b$, so it sees $b$, and both sides of its check drop by one. If not, its right side is unchanged and its left side does not grow. So the induction hypothesis applies, and gives $o(S)-1\le v(K(S))-1$. ∎

### One set on its own

A set can be solvent even though a subset is not. Let $x$ and $y$ be a blind pair on $c$, and let a third write see both and claim only $c$. Its check alone shows that all three are covered. In general, a set is solvent exactly when its solvency follows by adding up the checks with suitable weights. The weights must count every outflow at least once and every credit at most once. A *fractional kernel* of $S$ is a family of rationals $\lambda_w\ge 0$, for $w\in S$, with

```math
\sum_{w\text{ sees }x}\lambda_w\ge 1\quad\text{for every }x\in S,\qquad\sum_{w\text{ claims }c}\lambda_w\le 1\quad\text{for every credit }c.
```

For spends of disjoint sets of notes, every weight is 1. For an account whose last write sees all the others, that write has weight 1 and the rest have 0.

**Theorem 2 (one set; `kernel` for "if").** A finite set $S$ is solvent if and only if it has a fractional kernel. If every $K(w)$ is nonempty, demanding a minimum fee, $o\ge\varphi$, does not change which sets are solvent.

*Proof.* Given $\lambda$, add the checks with these weights:

```math
o(S)\le\sum_w\lambda_w\,o(S\cap V(w))\le\sum_w\lambda_w\,v(K(w))\le v(K(S)).
```

Conversely, let $g_w=o(S\cap V(w))-v(K(w))$ and $g=o(S)-v(K(S))$. These are linear forms in the variables $o(x)$, for $x\in S$, and $v(c)$, for $c\in K(S)$. Solvency says that $g\le 0$ on the rational cone $`g_w\le 0,\ o\ge 0,\ v\ge 0`$. Farkas' lemma over the rationals then gives $\lambda,\mu,\nu\ge 0$ with $`g=\sum\lambda_wg_w-\sum\mu_x\,o(x)-\sum\nu_c\,v(c)`$. The coefficient of $o(x)$ gives $`\sum_{w\text{ sees }x}\lambda_w=1+\mu_x`$, and that of $v(c)$ gives $`\sum_{w\text{ claims }c}\lambda_w=1-\nu_c`$.

For the last claim, the point $`o=\varphi,\ v=|S|\varphi`$ passes all checks. If $S$ is not solvent, add a large multiple of a point that shows this. The sum passes all checks, has $o\ge\varphi$, and violates $g\le 0$. ∎

### When pairs are enough

On a real chain, a proof sees only the past. Call seeing *causal* if there is a time function $\mathrm{tm}$ with $`\mathrm{tm}(x)<\mathrm{tm}(w)`$ whenever $w$ sees $x\ne w$. Validators then need to look only for blind pairs.

**Lemma 1 (pairs; `pair_causal`, `rps_mints`, `rps_safe`).** If seeing is causal, Theorem 1(b) holds if and only if $S$ has no blind pair. Without causality this fails, and the orders of Theorem 1(d) need not extend to one order.

*Proof.* One direction is Theorem 1(c). If there is no blind pair, take $t\in A$ with the largest $\mathrm{tm}$. No other $x\in A$ sees $t$, so $t$ sees $x$.

For the counterexamples, let the writes be $0,1,2$ modulo 3, with $`V(w)=\{w,w+1\}`$, as in rock, paper, scissors. If they claim one common credit, there is no blind pair and no top, and they can multiply money by $3/2$. Now give them three credits, with $`K(w)=\{c_w,c_{w+1}\}`$. Credit $c_j$ has claimants $j$ and $j-1$, and the only valid order puts $j$ first. So (d) holds, and the three orders form a cycle. ∎

One might also object that a chain needs only its prefixes to be solvent, and not all its subsets. That makes no difference if seeing is *monotone*, meaning that whoever counts a write's outflow also claims its credits: $x\in V(w)$ implies $K(x)\subseteq K(w)$.

**Lemma 2 (prefixes; `prefix_mints` and `cover` for the two examples).** Let $w_1,\ldots,w_N$ land one at a time, and let seeing be monotone, and causal with the index as time. Then all prefixes are solvent if and only if there is no blind pair. Monotonicity cannot be dropped.

*Proof.* With no blind pair, use Lemma 1 and Theorem 1. Otherwise let $x$ and a later $y$ be a blind pair on $c$. Take the prefix that ends at $y$, with $o(x)=o(y)=v(c)=1$ and zero elsewhere. The check of $y$ reads $1\le 1$. No other write sees $y$. One that sees $x$ also claims $c$, so its check reads $1\le 1$, and the rest have left side 0. Yet the total outflow is $2>1$.

For the last claim, let $x,u,y$ land in this order, with $`K(x)=K(y)=\{c\}`$, $`K(u)=\{c'\}`$ and $`V(u)=\{x,u\}`$, and let $x$ and $y$ see only themselves. They are a blind pair. But the first two prefixes have no shared credit, and the weights $0,1,1$ are a fractional kernel of the third. ∎

Without monotonicity, Theorem 2 still decides each prefix. We do not know a purely combinatorial criterion for that case.

## B. Writes that fund each other

So far credits have come from nowhere. In a ledger, most are outputs of other writes, and what we want is *supply integrity*: no more leaves the pool than was minted. The usual proof is an induction over time, which needs money to arrive before it is spent. That fails when parties net their debts. If each of three people owes the next 10, then each can pay with what they receive, and nobody needs any money to start with.

Fortunately time is not needed. A credit that one write emits and another claims appears on both sides of the solvency inequality, and cancels. Our two-party swap has no cycle of funding, but this is a convenient way to count there too.

For a credit to cancel, everyone must agree on what it is worth. So we fix three functions of the *names* of credits and writes alone. Each credit has a value $\mathrm{val}(c)$ and a source $\mathrm{src}(c)$, which is either a write or the symbol mint. Each write has an $\mathrm{exit}(w)$, the value that it takes out of the pool. A write is the source of finitely many credits, which it *emits*, and its outflow $\mathrm{out}(w)$ is its exit plus the value that it emits.

Proofs are modeled by *certificates*. A certificate is a triple $(w;V,K)$, which says what $w$ sees and claims, and it is valid or not at a given log $L$. Logs are ordered by extension. A write is *certified* if it has a valid certificate.

- Certificates are *stable* if they stay valid when the log is extended.
- A log $L$ is *sound* if its certificates tell the truth: each valid one has $w\in V$, and $\mathrm{out}(B)\le\mathrm{val}(K)$ for every set $B\subseteq V$ of certified writes.
- A finite set $S$ is *closed* at $L$ if it contains its own funding: each $w\in S$ has a valid certificate all of whose credits are minted or have their source in $S$.

Nothing here forbids a write from being funded, through other writes, by itself.

**Theorem 3 (closed sets; `closed_union`, `gfp`, `closed_exits`).**

- (a) If certificates are stable, the union of sets closed at two logs is closed at any common extension, and every finite set of writes has a greatest closed subset at each log.
- (b) If $L$ is sound, and no choice of one valid certificate per write contains a blind cycle, then every closed $S$ has $\mathrm{exit}(S)\le M$, the total value of the minted credits.

*Proof.* (a) The witnessing certificates stay valid, and their sources lie in the union. The union of all closed subsets is the greatest.

(b) Choose witnessing certificates. All members of $S$ are certified, so soundness with $B=S\cap V(w)$ gives the checks for $o=\mathrm{out}$ and $v=\mathrm{val}$. Let $X$ be the set of credits that $S$ emits. Then

```math
\mathrm{exit}(S)+\mathrm{val}(X)=\mathrm{out}(S)\le\mathrm{val}(K(S))\le M+\mathrm{val}(X).
```

The equality holds because a credit has one source, the first inequality is Theorem 1, and the second is closure. ∎

It matters that only funding runs around a cycle, while values are fixed by names. If statements about amounts could support each other in a circle, "my balance is a million, because my cached balance is a million" would pass.

**Proposition 1 (circular statements; `load_mints`).** Suppose that a proof system has a rule that derives any statement from itself, as loading a cached balance does. Then for every statement $F$, the set $`\{F\}`$ is closed, in the sense that each member follows by a rule whose premises are all in the set. So a closed set of statements need not be true.

*Proof.* The rule $F\Leftarrow F$ has its premise in $`\{F\}`$. ∎

Netting avoids this trap. We draw each debt as an edge between two parties, and let its name fix its value.

**Corollary 1 (netting on any graph; `deal`).** Let each party $i\in I$ put in $D_i$ and take out $P_i$, and let the name of each edge fix a sender, a receiver and a value. Suppose that party $i$ lists a set of out-edges with sender $i$, and a set of in-edges with receiver $i$, each of which is listed as an out-edge by its sender in $I$. If every party has $P_i+\mathrm{val}(\text{out-edges})\le D_i+\mathrm{val}(\text{in-edges})$, then $\sum P_i\le\sum D_i$.

*Proof.* Make each party a write that sees only itself, has exit $P_i$, emits its out-edges, and claims its in-edges and a minted credit of value $D_i$. Each credit has at most one claimant, and $I$ is closed. Apply Theorem 3(b). ∎

## C. How many keys a transaction must name

We now take the validators' side. Fix a finite set $\Omega$ of possible writes, each with its $V$ and $K$, and leave the amounts free. A *filter* is the family of subsets of $\Omega$ that validators accept, and it is solvent if all its members are. It is *downward closed* if every subset of an accepted set is accepted. If a filter is also closed under union, validators never need to compare one write with another.

The familiar filter is a nullifier set. A *key filter* gives each write a set $T(w)$ of keys, and accepts a set of writes when their key sets are pairwise disjoint.

**Theorem 4 (filters).**

- (a) A downward-closed filter is solvent if and only if no accepted set contains a blind cycle, so the cycle-free sets form the largest such filter. A solvent downward-closed filter that accepts all single writes and is closed under union exists if and only if $\Omega$ has no blind cycle. A general filter is solvent if and only if each accepted set has a fractional kernel.
- (b) Let seeing be causal, and let $G$ be the graph of blind pairs. A key filter is solvent if and only if the two ends of each edge of $G$ share a key. The largest filter of (a) is a key filter with at most $m$ keys per write if and only if the edges of $G$ can be covered by cliques of $G$, with each vertex in at most $m$ of them. For $m=1$, this says that $G$ is a disjoint union of cliques.
- (c) (`keys` for the count) In a solvent key filter, a write that forms a blind pair with each of $k$ jointly accepted writes has at least $k$ keys.

*Proof.* (a) All subsets of an accepted set are accepted, so Theorem 1 applies to it, and the cycle-free sets are downward closed. Single writes and unions generate $\Omega$; conversely, if $\Omega$ is cycle-free, accept everything. The last claim is Theorem 2.

(b) Key filters are downward closed, and by Lemma 1 a set is cycle-free exactly when it is independent in $G$. So solvency means that every edge is rejected, and equality with the largest filter means that two writes share a key exactly when they form an edge. In that case the holders of one key form a clique, and these cliques cover the edges. Conversely, give each clique of a cover its own key. For $m=1$ the cliques are disjoint and contain all edges.

(c) The write's keys meet each of $k$ pairwise disjoint sets. ∎

Part (a) answers our first question. As soon as two blind spends of one credit are possible, accepting each on the strength of its own proof is unsafe, and something has to compare them. Part (c) is the source of our lower bounds. A spend of three notes conflicts with three one-note spends that do not conflict with each other, so it needs a separate key to exclude each.

### Two nullifiers per input

A real ledger is not one key filter over all writes, because each proof refers to an *anchor*, a recent state of the chain, and is acceptable only on top of that history. So fix a chain state $\sigma$, and let $`\Omega_{\sigma}`$ be the writes that would each be acceptable alone in the next block. Proofs see only the chain, so the members of $`\Omega_{\sigma}`$ are blind to each other, and no write on the chain sees them.

The ledger *rejects by keys* if each $`w\in\Omega_{\sigma}`$ has a key set $`T_{\sigma}(w)`$, and members are accepted together exactly when these sets are pairwise disjoint. The keys that $w$ *names* are all those that it may be asked for: $`T(w)=\bigcup_{\sigma}T_{\sigma}(w)`$.

Now let keys change with the epoch, and consider a spend anchored in epoch 5 that stays valid through epoch 6. In epoch 5 it may meet a rival spend of the same note anchored in epoch 4. In epoch 6 it may meet one anchored in epoch 6. It must share a key with each. If the two rivals have no key in common, that takes two keys.

**Corollary 2 (keys per input; `share`, `two_keys`, `one_key`).** Let a ledger reject by keys and be solvent after every block, for all amounts.

- (a) Two members of $`\Omega_{\sigma}`$ that claim one credit share a key. If $`w\in\Omega_{\sigma}`$ shares a credit with each of $k$ other, jointly accepted members, then $`|T_{\sigma}(w)|\ge k`$.

For the rest, let epochs have at least two blocks, and let every block be an anchor at which each unspent note can be spent alone. Let a spend anchored in epoch $e$ stay acceptable alone until the end of epoch $e+1$, as long as its notes are unspent.

- (b) Suppose that spends of disjoint sets of notes name disjoint keys, and that so do spends anchored two epochs apart. Then a spend of $k$ notes created before epoch $e$, anchored in $e$ before its last block, names at least $2k$ keys.
- (c) Suppose instead that every spend of some note names just one key. Then, along a chain on which the note stays unspent, that key is the same in all epochs.

*Proof.* (a) Give both writes outflow 1, the credit value 1, and everything else 0. Their checks read $1\le 1$, and the writes on the chain have left side 0. The total outflow is $2>1$, so the pair must be rejected. The $k$ key sets are pairwise disjoint, and $`T_{\sigma}(w)`$ meets each.

(b) Let $w$ be the spend, and take a chain on which its notes stay unspent. Let $x_r$ spend note $r$ alone at the last anchor of epoch $e-1$, and let $y_r$ do so at the first anchor of epoch $e+1$. At the anchor of $w$, the next block is in epoch $e$, so $w$ and $x_r$ are each acceptable. At the anchor of $y_r$, so are $w$ and $y_r$. By (a), $T(w)$ meets each of the $2k$ sets $T(x_r)$ and $T(y_r)$, and these are pairwise disjoint.

(c) Any spend anchored in $e$ shares its key with the spend at the first anchor of $e+1$, which is itself anchored in $e+1$. Induct on $e$. ∎

Part (c) says what the second key buys. A wallet may ask a *sync service* to check on its behalf that a note is still unspent. With a single key, which could never change, a service that had checked it once would recognize the spend whenever it came. [Bowe and Miers](https://eprint.iacr.org/2025/2031) propose evolving nullifiers, which avoid this.

The bound $2k$ is attained by pairs of such nullifiers. Write $`\mathrm{nf}_y`$ for a note's nullifier in epoch $y$. Let a spend anchored in epoch $e$ name $`\mathrm{nf}_e`$ and $`\mathrm{nf}_{e+1}`$ for each input, and prove that the nullifiers of all earlier epochs are absent at its anchor. It expires at the end of epoch $e+1$, and is rejected if a named nullifier repeats. This ledger meets the hypotheses of (b) (`pairs_attain`, on a chain where no note is spent), and it spends no note twice. Two spends anchored at most one epoch apart share a key. If they are further apart, the earlier can land only before the anchor of the later, whose proof then excludes it.

### What the bound leaves free

Changing a hypothesis, or counting something other than named keys, can give a smaller answer.

- **Accounts.** Part (a) charges for concurrency, and not for inputs. The ledger of Section E accepts one write per account at a time, so $k=1$, and a write claims any number of credits under one key. It escapes (b) because the credits of an account share that key, and because its transactions expire with their epoch.
- **A shorter life.** Suppose that spends survive only the first $\Delta$ blocks of the next epoch, and that every spend anchored in $e$ proves that $`\mathrm{nf}_e`$ too is absent at its anchor. A spend anchored in the first $\Delta$ blocks of $e$ still names both nullifiers, but one anchored later can name $`\mathrm{nf}_{e+1}`$ alone. By then a rival anchored in $e-1$ has either expired, or landed and shown $`\mathrm{nf}_e`$, so the proof rules it out. It may have shown it in epoch $e-1$, so a nullifier is recorded under its own epoch, whenever it lands. For small $\Delta$ most spends name $k$ keys, at the price of two visible shapes.
- **Fewer bytes.** One node of a tree can expand to many keys, as in the divisible e-cash of [Canard, Pointcheval, Sanders and Traoré](https://eprint.iacr.org/2014/785).
- **Shared locks.** If keys behave like reader–writer locks, then $k$ small writes can share a key that the large write takes exclusively, so the large write lists only one. Against the writes that compete with it, each small write still needs a separate key.
- **Less storage.** Validators need store only one entry per input. Let a spend anchored in $e$ prove, for every $`y<e`$, that $`\mathrm{nf}_y`$ is not stored for epoch $y$. When it lands in epoch $`e'\in\{e,e+1\}`$, validators test $`\mathrm{nf}_e`$ and $`\mathrm{nf}_{e'}`$ against their epochs, and store only $`\mathrm{nf}_{e'}`$. An earlier spend of the note would have landed in some $y\le e'$ and stored $`\mathrm{nf}_y`$. The proof excludes $`y<e`$, and the tests exclude $`y\in\{e,e'\}`$.

Could validators log everything, and leave the comparing to readers? In principle they could. Any deterministic rule that accepts or refuses each write from the log before it gives an answer that never changes. If the accepted sets meet the hypotheses of Theorem 3(b), the pool is safe as long as exits are paid once each, and only to accepted writes. But fees are exits, so every fee needs that answer, and a proof that "I was first at this key" needs an index of each block's keys. In practice validators would still keep the keys.

## D. One balance, several hosts

Return to the laptop and the phone. An account with one key lets only one of them spend at a time, and we ask how much more can be allowed. Let $k\ge 2$ *hosts* share a balance $B$ without communicating. A *spend* is a host together with a value in $`\{0,\ldots,B\}`$. An accepted spend is final, and a rule is now solvent if every accepted set of spends sums to at most $B$. Unlike the filters above, a rule may depend on the values.

One can give each host a cap, but then no one can make a large payment, even while the others are idle. Alternatively, one can accept every spend considered by itself and reject certain pairs. Suppose that such a rule looks only at the two values, whichever hosts they come from, and that lowering a value never turns an accepted pair into a rejected one. Then it must be pessimistic. With four hosts and $B=100$, a rule that allows $b\le 40$ next to 40 also allows $b$ next to $b$, and so accepts $40,b,b,b$. The largest amount that it can allow next to 40 is 20.

Equality tests on keys let validators enforce a rule like this. Given two bit strings of the same length, the first is greater than the second if and only if they agree up to some position where the first has a 1 and the second a 0. We have one host list the prefixes of its string that end in 1, and the other list its prefixes that end in 0, with that last bit flipped. The two lists have an entry in common if and only if the first string is the larger.

**Theorem 5 (blind hosts).** In (b) to (e), every spend is acceptable alone.

- (a) *Caps.* Let host $i$ make one spend of at most $`\mathrm{cap}_i\in\{0,\ldots,B\}`$, and let nothing be rejected. This is solvent if and only if $`\sum\mathrm{cap}_i\le B`$.
- (b) *Host-independent rules* (`region` for "if"). With one spend per host, let a set be accepted exactly when all its pairs of values lie in one symmetric, downward-closed relation $C$, the same for all pairs of hosts. This is solvent if and only if every $(a,b)\in C$ has $\max(a,b)+(k-1)\min(a,b)\le B$.
- (c) *Keys for the whole balance.* Under a solvent key filter on all spends, if some $k$ positive spends are accepted together, then a spend of value $B$ has at least $k$ keys. Splitting the balance into $k$ notes attains this.
- (d) *Comparing by keys* (`skew_bollobas` for "only if"). Let two hosts have levels $0,\ldots,\ell-1$. There are key sets $X(a)$ and $Y(b)$ of size at most $m$ that meet exactly when $a+b>\ell-1$ if and only if $\ell\le\binom{2m}{m}$.
- (e) *Enforcing (b) by keys.* Restrict values to a list $`0=x_0<\cdots<x_{\ell-1}\le B`$ with $\ell\le\binom{2m}{m}$. Then the largest solvent rule of (b), together with the limit of one spend per host, is a key filter with $1+(k-1)m$ keys per spend.

*Proof.* (a) All hosts may spend their caps.

(b) Let $(a,b)\in C$ with $a\ge b$. Then $(b,b)\in C$, so the spends $a,b,\ldots,b$ are accepted, and they sum to $a+(k-1)b$. Conversely, an accepted set of $j\ge 2$ spends whose two largest values are $a\ge b$ sums to at most $a+(j-1)b\le B$.

(c) Each of the $k$ spends is below $B$, and each overspends together with the spend of value $B$. So the keys of that spend meet $k$ disjoint sets. Splitting $B$ into $k$ notes with one key each attains the bound.

(d) For the construction, let $`W_0<\cdots<W_{\ell-1}`$ be strings of $2m$ bits with $m$ ones, in lexicographic order. Let $P_1(W)$ be the set of prefixes of $W$ that end in 1, and $P_0(W)$ the set of those that end in 0, with that bit changed to 1. Both have $m$ elements, and as we saw, $P_1(W)$ meets $P_0(W')$ exactly when $W>W'$. Take $X(a)=P_1(W_a)$ and $`Y(b)=P_0(W_{\ell-1-b})`$.

The converse is [Frankl](https://doi.org/10.1016/s0195-6698%2882%2980025-5)'s bound on skew set pairs. Put $A_i=Y(\ell-1-i)$, so that $A_i$ is disjoint from $X(i)$ and meets $X(j)$ for $`i<j`$. Identify keys with distinct rationals, and pick $z$ outside all the $A_i$. Let $\alpha_i\in\mathbb{Q}^{m+1}$ be the coefficient vector of $`p_i(t)=\prod_{s\in A_i}(t-s)`$. Pad $X(j)$ with copies of $z$ to a list $t_1,\ldots,t_m$, and let $`f_j(\alpha)=\prod_{r=1}^m\sum_{c=0}^m\alpha_ct_r^c`$, which is homogeneous of degree $m$ in $m+1$ variables. Then $f_j(\alpha_i)=\prod_rp_i(t_r)$ vanishes exactly when $A_i$ meets $X(j)$. The matrix $f_j(\alpha_i)$ is therefore triangular with a nonzero diagonal, so the $\ell$ polynomials $f_j$ are linearly independent in a space of dimension $\binom{2m}{m}$.

(e) Each spend shows one key that names its host. Let $\theta(b)$ be the largest $a$ for which the pair $(x_a,x_b)$ is accepted; it exists because $a=0$ qualifies. The rule is downward closed, so the pair is rejected exactly when $a>\theta(b)$. Give each pair of hosts $`i<j`$ a key space of its own. In it, host $i$ at level $a$ shows $P_1(W_a)$, and host $j$ at level $b$ shows $`P_0(W_{\theta(b)})`$. ∎

We [simulate](../../code/systems/consensus-checks-swaps/hosts.py) rounds in which every host spends a lognormal amount ($\sigma=1.5$), and the balance is twice the mean total. The table gives the fraction of rounds in which all spends are accepted, among those whose total fits the balance.

| Rule | 4 hosts | 16 hosts |
|-|-|-|
| Equal caps | 0.695 (1 key per spend) | 0.155 (1 key) |
| Rule (b) by keys, with values rounded up to 20 levels | 0.925 (10 keys) | 0.370 (46 keys) |
| Rule (b) on exact values | 0.937 | 0.410 |

Caps retain one advantage. A payment exceeding its cap fails at the host, whereas a pairwise rule fails only after broadcast. Which rule that names hosts is best, how an account continues after such a round, and how to make the keys private are open questions.

## E. A ledger model for the swap

The swap runs on a simplified form of [the thin ledger](thin-ledger.md), with a second asset added. That ledger has hidden accounts and no nullifiers for notes. An account numbers its transactions, and transaction $n$, if sent in epoch $e$, must carry a pseudorandom tag derived from the account's secret, $e$ and $n$. Validators accept each tag once per epoch. The tag is the transaction's one key, in the sense of Section C.

To spend, an account proves that the notes paid to it cover everything that it has ever spent. It cannot leave out a past debit, because it has to *walk* its own tags in order. Suppose that an account starts in epoch 3, pays once in that epoch, and wants to pay again in epoch 5. Its walk is

```math
(3,0)\xrightarrow{\text{hit}}(3,1)\xrightarrow{\text{miss}}(4,1)\xrightarrow{\text{miss}}(5,1).
```

The proof finds a transaction at the tag for $(3,0)$, and charges its cost. It shows that the tags for $(3,1)$ and $(4,1)$ never appeared. The new transaction then takes the tag for $(5,1)$. So each transaction of an account sees all the earlier ones, which is condition (d) of Theorem 1.

A wallet has two parts. The *device* holds the seed, and signs what its user approves. The *host* is the untrusted computer that drives the device and makes the proofs. The rest of this section makes all this precise.

### Hashes and signatures

We use a fixed hash $`H_{\mathsf{dom}}`$ for each domain name, with injectively encoded arguments and $\lambda$-bit digests. Here $\lambda=256$ in [profile](../../conventions.md#security-bounds) P1, and 384 in the larger profile P2. A *collision* is two different pairs (domain, input) with one digest.

Our bounds refer to one algorithm, which runs a game of Section G together with the extractor assumed below. It collects every hash evaluation in the extracted witnesses, the adversary's outputs, the device calls, recovery, the walks of honest accounts, and the tests of the conditions of all opened deals (Section F). We write $\mathrm{CR}$ for the probability that it finds a collision among them. We write $\mathrm{SIG}$ for the probability that an extracted witness holds a valid signature, under an honest key, on a message that the key's device never signed.

A device derives all its keys from its seed by a PRF $F$, at distinct labels. If each $F(\text{seed};\cdot)$ is replaced by a random function, the keys that the host learns become independent of the signing keys. So for $N_s$ seeds, $`\mathrm{SIG}\le N_s\,\mathrm{PRF}+\mathrm{EUF}`$, where $\mathrm{PRF}$ is the advantage against $F$ and $\mathrm{EUF}$ is the same algorithm's multi-user EUF-CMA advantage.

The users in $\mathrm{EUF}$ are keys, one per admissible descriptor (Section F). At the bounds of Section I, a seed has up to $2^{12}$ of them for each first epoch. The count matters for the signature that [the thin ledger](thin-ledger.md) prices: inside a circuit, even for random functions, its bound has an additive term of $2^{-79.2}$ at $2^{30}$ keys. That term grows as the square of their number, to $2^{-55.2}$ for $2^{30}$ seeds with one first epoch each.

In our games the adversary opens no honest seed. If it may open seeds, and wins only on accounts whose seed stays closed, then guessing that seed and generating the others gives $`\mathrm{SIG}\le N_s(\mathrm{PRF}+\mathrm{EUF})`$, with $\mathrm{EUF}$ taken for the keys of one seed.

### The chain

Epoch $e$ consists of $E=4096$ consecutive block heights, and has a public string $\beta_e$ that consensus fixes before it starts. The public string $\mathsf{net}$ names the network, branch and parameter set in force at a block. Fees are paid in *asset 0*. All amounts are range-checked natural numbers.

Besides its proof, a transaction shows

- $\mathsf{net}$, an epoch $e$ and an anchor;
- a tag $\kappa$ of $\tau$ bits;
- a fee $\phi$, and an amount $\mathit{pub}$ that exits the pool;
- an *encrypted debit* $y$, which records what the account spent, and a *memo* $b$;
- a digest $z$ for each output.

When the transaction is included in a block, its proof may be merged away, and each output takes a position $p$ on the chain. What the chain keeps there is the $\lambda$-bit *word* $`H_{\mathsf{w}}(\gamma_p,z)`$, where the public string $\gamma_p$ is fixed once the block is. The chain also fixes the position of each transaction's first word.

Let $R_e$ be the set of tags taken in epoch $e$. The *inclusion rule* admits a transaction to a block if and only if

- its proof verifies for an anchor among the last $W\ge E$ canonical blocks;
- the block lies in the transaction's epoch and has its $\mathsf{net}$;
- $\phi$ reaches a minimum that is fixed for the epoch and the transaction's shape; and
- (U) $\kappa\notin R_e$. The tag then joins $R_e$.

A tag is *absent* from epoch $e$ if that epoch has ended and the tag is not in $R_e$. The chain starts empty, and money enters by *deposits*: words for plain notes whose asset and value come from issued coins. All our statements concern one canonical chain $L$. For a transaction $w$, we write $L_w^{-}$ for the prefix before its block.

### Accounts and walks

An account is $`\mathit{acct}=H_{\mathsf{acct}}(\omega)`$, where $`\omega=(\mathit{nk},\mathit{vk},s_0,a^{*})`$. The secret $\mathit{nk}$ is used in proving, $\mathit{vk}$ verifies the device's signatures, and $s_0$ is the account's first epoch. An account holds asset 0 and at most one other asset, $`a^{*}`$, with $`a^{*}=0`$ if there is none. A *plain note* that pays it $v$ of asset $a$ is $`H_{\mathsf{cm}}(H_{\mathsf{pk}}(\mathit{acct},\cdot),a,v,r)`$, where the dot stands for the address's diversifier and $r$ is the commitment's randomness.

A *slot* is a pair $(e,n)$. Its tag, $\mathrm{tag}(\omega,e,n)$, is a $\tau$-bit function of these arguments and $\beta_e$. Tags are *full* if $\tau=\lambda$ and $`\mathrm{tag}(\omega,e,n)=H_{\mathsf{tag}}(\mathit{nk},\mathit{acct},e,\beta_e,n)`$.

The account reads a transaction $w$ at a slot by decrypting its debit. The function $\mathrm{dec}(\omega,e,n,w)$ returns $(D,\mathit{bit})$, an amount $D\ge 0$ and a choice of *debited asset*, which is $`a^{*}`$ if $\mathit{bit}=1$ and asset 0 otherwise. The *cost* that the account reads is $\phi$ in asset 0, plus $D$ in the debited asset.

A walk has two kinds of step from $(e,n)$. A *hit*, when a transaction has taken the slot's tag in $R_e$, leads to $(e,n+1)$. A *miss*, when the tag is absent, leads to $(e+1,n)$.

Parts (a) to (c) of Theorem 6 hold for arbitrary functions $\mathrm{tag}$ and $\mathrm{dec}$. If tags collide and a walk hits someone else's transaction, the account is charged a meaningless amount. That may freeze the account, but the amount is never negative, so it creates no money.

### What a transaction proves

We state the *transaction relation* unrolled, as if each proof went through the account's whole history. The thin ledger uses recursion to avoid that. A witness for a transaction $w$ contains $\omega$ and satisfies the following rules, in which legs, leg claims and the rule Last are the swap's additions and are defined in Section F.

- (R1) *Walk.* It has a walk from $(s_0,0)$ to a slot $(e,n)$, with each step true in $L_w^{-}$. Here $e$ is the transaction's epoch, and $\kappa=\mathrm{tag}(\omega,e,n)$.
- (R2) *Debit.* $(D,\mathit{bit})=\mathrm{dec}(\omega,e,n,w)$. If $\mathit{bit}=1$, then $`a^{*}\ne 0`$ and $\mathit{pub}=0$.
- (R3) *Claims.* It has two lists of positions in $L_w^{-}$, each strictly increasing. The first holds the *plain claims*, whose words open to plain notes of $\mathit{acct}$ with $`a\in\{0,a^{*}\}`$. The second holds the leg claims. In each asset, $C$ is the total of both lists.
- (R4) *Balance.* In each asset, the costs read at all hits, plus the transaction's own cost, are at most $C$, plus the term that Last may add.
- (R5) *Outputs.* Each word opens to an output $z$ of one of three kinds: a plain note in the debited asset; a *valueless* digest, from a domain that neither notes nor legs use; or, for output 0 only, a leg. Over the integers, $\mathit{pub}$ plus the values of all outputs is at most $D$.
- (R6) *Approval.* It has a signature under $\mathit{vk}$ on $`H_{\mathsf{msg}}(\mathsf{net},\mathit{acct},n,\mathit{eff})`$, where $`\mathit{eff}=H_{\mathsf{eff}}(\text{salt},D,\mathit{bit},\mathit{cap},I,\mathit{pub},b,\text{kinds},\text{outputs})`$, with valueless outputs written as 0. The fee is within the approved limit, $\phi\le\mathit{cap}$, and the epoch is in the approved set, $e\in I$.

We call $n$ the transaction's *nonce*, and say that the transaction *belongs to* the account and the slot in its witness.

Rule (R4) is the check of Section A. Notice that claiming a note does not use it up: an account may claim the same note in every transaction, since it also counts all its past costs every time. The next lemma says that it does count them.

**Lemma 3 (transactions of one account; `own_hit`, `nonce_once`, `walk_hits`, and `walk_counts` for the sum of the costs).** Suppose that every included transaction has a witness, and that there is no collision. Then the included transactions of one account have distinct slots on one walk, and distinct nonces. The walk of each hits every one at an earlier slot, and reads that transaction's own cost.

*Proof.* The transactions share $\omega$. By (U), a tag that is taken keeps its transaction, and $R_e$ is frozen after epoch $e$. So a step that is true in a prefix is true in $L$, and a hit and a miss exclude each other. Hence $L$ defines one walk from $(s_0,0)$, and the walk in each witness is an initial part of it.

Two transactions at one slot would have one tag in one epoch, against (U). At the slot of a transaction $x$, the step in $L$ is a hit on $x$. A longer walk takes that step, and reads $\phi$ and $\mathrm{dec}$ of $x$ at that slot, which is the cost that (R2) gives for $x$. A hit raises $n$ for good, so a walk has only one hit per nonce. ∎

### Hypotheses

Theorem 6 makes three assumptions about the proof system and the device.

- (E) *Extraction.* An efficient extractor outputs a witness for every included transaction and an opening for every deposit, except with probability $\varepsilon_E$. It makes no device calls beyond those of the adversary in the game.
- (C) *Completeness.* Whoever holds an unrolled witness at a canonical anchor can produce an accepted proof, possibly paying for extra work. Only Theorem 6(d) uses this.
- (D) *Device.* An honest device signs only digests $`H_{\mathsf{msg}}(\cdots)`$ whose $\mathit{eff}$ it has computed itself. Before each signature it shows the user an *approval*, which holds $n,D,\mathit{bit},\mathit{cap},I$ and the descriptor that identifies the account. Only the call Leg puts the kind "leg" in $\mathit{eff}$. Section F defines descriptors and this call.

### Fitting the swap into the thin ledger

The thin ledger compresses walks and lists of claims into recursively proved *facts*, and caches them in a prunable *state word* on each transaction. The model omits that word, though our byte counts include it.

The thin ledger calls each transaction or deposit a *part*, and proves many parts together as a *batch*. The model has no batches. It also omits shared transactions (*units* of several parts) and the notes passed inside them, the *child slots* that an account reserves for concurrent spends, the *fund parts* that make deposits, and the parts that a miner may *cut* from a proved batch. The thin ledger has one asset. How a second is issued, and how shared accounts would swap, are open questions.

The swap needs four changes there, offered as an option by [that ledger's circuits](../../code/systems/thin-ledger/circuits), plus one check on the device.

- Facts get totals for the second asset, and a second range of positions, for leg claims. Two facts can be added only if both of their ranges are in order.
- A leg reserves nothing for child slots. Their budgets are in asset 0, and settling a child charges nothing in the second asset, so the circuit must refuse a spend from a child slot that debits the second asset. A note passed inside a unit counts only if it is in asset 0. The thin ledger's expiry field gives $`I=\{e-1,e\}`$ where Section F has $`\{e\}`$, but no proof here uses the size of $I$.
- A proof must be able to get from a tag to its transaction's first word. So each included entry in the *debit tree*, which lists a batch's tags, gains a 16-bit index of that word within the batch. Validators compute it by summing the output counts of all earlier parts, which the batch's proof binds, so it costs no bytes on chain. Supply integrity depends on counting cut parts and fund parts too. If the index skipped them, a leg could be proved both to have landed and not to have landed.
- The rule Last reads the partner's word with the calls of that ledger's *carrier rule*, which lets a payer insist that a handshake is on chain. A leg pays its owner and requires no carrier. One path serves only one check, so the circuit must refuse Last on an output that names a carrier. The value that Last adds enters only the test of balance, and stays out of the new fact.
- The *epoch tree*, the sorted Merkle tree of a closed epoch's tags, proves a tag absent by showing its two neighbors. It uses $0$ and $2^{\tau}-1$ as sentinels, so these two tags can never be proved absent, and (C) fails for them. A partner who named one and then fell silent would lock the other party's money forever. So the call Leg refuses both.

We conjecture that (E) then holds for classical adversaries, by the transfer from proofs to witnesses in Theorem 4 of [the thin ledger](thin-ledger.md) and under its hypotheses, since the swap does not change how proofs are merged and bound to a batch. Hypothesis (D) for the device's other calls, and the discovery of incoming plain notes, are sketches there. The epoch trees must stay available forever.

## F. Two legs that settle together

Alice cannot simply pay Bob, because he might never pay her. So each of them puts the money that they offer into a note of their own, and the two notes trade values if both legs land in time. No note ever changes owner. Suppose that Alice's leg, which gives 50 for Bob's 70, has landed on time. Everything now depends on Bob's tag.

| What takes Bob's tag | Alice's note is worth | Bob's note is worth |
|-|-|-|
| His leg, by the deadline | his 70 | her 50 |
| His leg, too late | her 50 | his 70 |
| Any other transaction | her 50 | (he has none) |
| Nothing, by the end of the epoch | her 50 | (he has none) |

### The deal

Alice is party 0 and Bob is party 1. Party $i$ gives $v_i$ of asset $a_i$, and we write $j=1-i$ for its partner. The *terms* are $(h,a_0,v_0,a_1,v_1)$, where the deadline $h$ is a block height in epoch $e$.

Each party contributes an *offer* $(\kappa_i,q_i)$, which is the tag of its next slot and a commitment to its account under a salt $\rho_i$. The digest $d$ binds the whole deal, and party $i$'s note is $`\mathit{cm}_i`$:

```math
q_i=H_{\mathsf{q}}(\mathit{acct}_i,\rho_i),\qquad d=H_{\mathsf{d}}(\mathsf{net},e,\beta_e,\text{terms},\kappa_0,q_0,\kappa_1,q_1),\qquad \mathit{cm}_i=H_{\mathsf{co}}(d,i,q_i).
```

The deal names the places where the legs will land, so both notes can be computed before either transaction exists.

*Condition* $i$ says that party $i$ did its part. It is *true* in a chain if the transaction that took $\kappa_i$ in $R_e$ has height at most $h$, and its first word, at position $p$, is $`H_{\mathsf{w}}(\gamma_p,\mathit{cm}_i)`$. It is *false* if a transaction took that tag and fails this test, or if $\kappa_i$ is absent from epoch $e$. Otherwise it is undecided. The deal's *status* is *ok* if both conditions are true, *abort* if either is false, and *open* otherwise.

Each note must depend on both conditions. If it depended only on the partner's, Bob could land his leg on time and Alice hers late. He would be refunded his 70, and she would be paid it too.

### Three additions to the transaction relation

The swap adds three private branches to the relation of Section E. The public statement keeps its format, and every transaction is still signed and still pays a fee. One branch makes the note and another claims it.

- *Leg.* Output 0 is $`\mathit{cm}_i`$, and the witness opens $d$ and $q_i$. The values $\mathsf{net},e,\beta_e$ in $d$ are the transaction's, $\kappa_i$ is its tag, and $q_i$ opens to its account. The debited asset is $a_i$, and $`a_j\in\{0,a^{*}\}`$. In (R5), the output has value $v_i$.
- *Leg claim.* The word at position $p$ opens to $`\mathit{cm}_i`$. The witness opens $d$, and opens $q_i$ to the claiming account. The claim counts $v_j$ of $a_j$ if the status in $L_w^{-}$ is ok, and $v_i$ of $a_i$ if it is abort. No claim is possible while the status is open. The counted asset must lie in $`\{0,a^{*}\}`$.

Both assets thus lie in $`\{0,a^{*}\}`$ for both accounts, which is why a swap of two different assets always has the fee asset on one side.

The third branch is for a seller who has none of asset 0, and so could not pay the fee for a leg. Suppose that Alice's condition is already true, and that the deadline is the end of the epoch. Bob's leg can land only in that epoch, so if it lands at all, the swap succeeds. He may as well pay its fee from the proceeds.

- *Last.* In a leg, if condition $j$ is true in $L_w^{-}$ and $h$ is at least the last height of epoch $e$, then $v_j$ of asset $a_j$ is added to $C$, in (R4) only.

### The device

A note is worthless to an owner who cannot open it. If the host chose the salt, or held the only copy of the partner's offer, it could have a leg approved and then destroy the money by forgetting. So the device derives what it can from its seed, and writes the rest, encrypted, into the leg's memo. It holds only its seed and its firmware.

The seed must also be enough to find the account, so the host has to choose accounts from a list that can be searched. A *descriptor* is $`\delta=(\text{network},\text{index},s_0,a^{*})`$. It is *admissible* if the network is the one named in $\mathsf{net}$, the index is below a fixed bound, $s_0$ lies on a fixed grid of epochs, and $`a^{*}`$ is 0 or on a published append-only list.

The seed and $\delta$ determine $\mathit{nk}$ and the signing key, and hence $\omega$. They also determine a PRF key $k$. The host is given $\mathit{nk}$ and $k$, which are viewing keys. An *honest account* is one derived in this way from an honest seed and an admissible descriptor.

Let $\mathit{ver}$ be a constant, from a published list, that names the firmware's format. The device's *context* and salt are

```math
\mathit{ctx}=(\mathsf{net},\mathit{ver},\mathit{acct},e,\beta_e,n),\qquad \rho_i=F(k;\mathsf{salt},\mathit{ctx},i,\text{terms}).
```

The host can therefore compute an offer on its own, and nothing is signed at that stage. A leg's memo holds the terms and the partner's offer:

```math
b=\Pi_{\mathit{ctx}}(h,i,[a_0\ne 0],[a_1\ne 0],v_0,v_1,\kappa_j,q_j,0\cdots 0).
```

The deadline's place in the epoch, $i$ and the two asset flags take 2 bytes together, and each amount takes 5. The cipher $`\Pi_{\mathit{ctx}}`$ is the balanced four-round Feistel permutation on the whole memo, with round functions $F(k;\mathsf{leg},\mathit{ctx},r,\cdot)$. The memo lengths of a leg and of a plain transaction are functions of $\mathsf{net}$. In profile P1 a leg's memo has 89 or 90 bytes, depending on the load that the ledger is sized for, so its halves have $\eta=356$ or 360 bits.

The device gains two calls, one for a leg and one for a *null transaction*, which does nothing but pay a fee and take a tag. The host supplies every input except the seed and $\mathit{ver}$, and both calls refuse an inadmissible $\delta$.

- $\mathrm{Leg}(\delta,\mathsf{net},e,\beta_e,n,i,\text{terms},\kappa_j,q_j,\mathit{cap})$ takes four steps.
  1. Check that $`i\in\{0,1\}`$, that $`a_0,a_1\in\{0,a^{*}\}`$, that $h$ lies in epoch $e$, and that the 5-byte format represents both amounts exactly. Check that $\kappa_j$ has $\tau$ bits and is neither of the sentinels $0$ and $2^{\tau}-1$, and that $q_j$ has $\lambda$ bits.
  2. Compute $\kappa_i$, $q_i$, $d$ and $b$. Set $D=v_i$, $\mathit{bit}=[a_i\ne 0]$, $\mathit{pub}=0$ and $`I=\{e\}`$, with the single output $`\mathit{cm}_i`$.
  3. Show the approval, together with $i$ and the terms.
  4. Return the signature and the opening of $\mathit{eff}$.
- $\mathrm{Null}(\delta,\mathsf{net},e,\beta_e,n,\mathit{cap})$ shows the approval and signs an ordinary transaction with nonce $n$. It has $D=0$, $\mathit{bit}=0$, $\mathit{pub}=0$, $`I=\{e\}`$, one valueless output, and $b=F(k;\mathsf{null},\mathit{ctx})$.

### The protocol

1. Bob sends his offer $(\kappa_1,q_1)$. He may also send a proved null transaction for the same tag.
2. Alice submits her leg. Once it is mined, she sends Bob her offer $(\kappa_0,q_0)$ and the leg's Merkle path.
3. Bob submits his leg, and sends Alice its path.
4. Each claims their own note in some later transaction.

The null transaction is Alice's way out. A passed deadline does not free her money, because a tag can be proved absent only after its epoch has ended. But if she submits Bob's null, it takes $\kappa_1$ and makes his condition false at once. It may race with his leg, and that is safe, because only one of them can take the tag.

Alice accepts a null if it passes the inclusion rule now, has epoch $e$, tag $\kappa_1$ and $\mathit{pub}=0$, is anchored in epoch $e$, and does not have $`\mathit{cm}_1`$ as its first output. The thin ledger would give Bob further ways to void it, so there she checks more. The null must stand alone, outside any shared transaction, and come with any auxiliary proofs that it needs (that page's *work statements*). It must have no transparent inputs or outputs. Its anchor must be at least 64 blocks into the epoch, since transactions with earlier anchors expire sooner.

### Recovery from the seed

To recover, walk in parallel the accounts of all admissible descriptors whose $s_0$ is at most the current epoch. At each hit on a transaction whose memo has a leg's length, try every published $\mathit{ver}$. Invert $`\Pi_{\mathit{ctx}}`$ and recompute $\rho_i$, $q_i$, $d$ and $`\mathit{cm}_i`$. If the first word matches, accept the leg and read its status from the chain.

This uses only $\omega$ and $k$, so it needs no further device call. Nor does it need the null, the paths or any message from the partner.

## G. The swap is atomic and creates no value

We use two games. In both, the adversary builds the chain, subject only to the inclusion rule, and controls all hosts, miners and other accounts. It learns $\mathit{nk}$ and $k$, and calls honest devices at will. The game logs their approvals. Since a device keeps no state, cloning or restoring one just makes further calls.

**The supply game** asks whether more money can be found than was put in. At the end the adversary lists distinct accounts, each with its opening and with lists of claims as in (R3), valid in $L$. An account's *balance* is its listed total minus the costs of the transactions that belong to it, if that is positive. The adversary wins if, in some asset, the deposits are less than the sum of the fees, the exits, the balances, and the values $v_i$ of included legs whose status is open.

**The atomicity game** asks whether an honest party can be cheated. The adversary wins if a statement in part (b) or (c) of Theorem 6 fails.

Both proofs rest on rule (U), that a tag is taken only once. It gives a deal one outcome, and at most one leg on each side.

**Lemma 4 (status; `ok_mono`, `abort_mono`, `excl`, `decided`, `decided_taken`).** Fix an opening of $d$. A condition that is true or false stays so in every extension of the chain, and no condition is both. So a decided status is permanent, and the status is decided once both tags are taken or epoch $e$ has ended. Two chains with statuses ok and abort have no common extension.

*Proof.* By (U), at most one transaction takes $\kappa_i$ in $R_e$, and its height and words never change. Absence means that none has or ever will. Once a tag is taken the test decides its condition, and after the epoch every tag is taken or absent. A common extension would inherit both statuses. ∎

**Lemma 5 (legs are unique; given the openings, `leg_unique`).** Suppose that extraction succeeds and that there is no collision. Then all openings of $d$ and of $q_i$ agree. If the word at $p$ opens to $`H_{\mathsf{co}}(d,i,q)`$, then $p$ is output 0 of the transaction that took $\kappa_i$ in $R_e$, and that transaction used the Leg branch with the same $d,i,q$. No other position opens to a leg of $(d,i)$.

*Proof.* The word also opens to the output extracted for its transaction or deposit, so the two outputs are equal. Its domain shows that this output is neither a plain note nor valueless. So (R5) forces output 0 and the Leg branch, with equal hash inputs. That branch fixes the tag $\kappa_i$ and the epoch $e$, and (U) allows only one such transaction. ∎

The lemma also shortens a leg claim. The claimant's own condition is true exactly when $p$ has height at most $h$, so only the partner's needs looking up. One word shows that it is true. To show that it is false takes one proof of absence, or the transaction at $\kappa_j$ with its first word.

Being able to spend a payout needs one thing more, that the account's walk is not charged for someone else's transaction. A *foreign hit* is a hit of an honest account's walk, at some slot, on a transaction that does not belong to that account and slot.

**Theorem 6 (security of the swap).** Assume (E) and (D).

- (a) *Supply integrity.* For any $\tau$, the adversary wins the supply game with probability at most $\varepsilon_E+\mathrm{CR}$.

It wins the atomicity game with probability at most $\varepsilon_E+\mathrm{CR}+\mathrm{SIG}$. The statements of that game are these.

- (b1) *Spend authority.* Every included transaction of an honest account has a logged approval with its nonce. It lies in an epoch of that approval's $I$, and costs $D$ in the asset shown, plus a fee of at most $\mathit{cap}$. No other included transaction of the account has that nonce.
- (b2) *Atomicity.* Let such a transaction $w$ use the Leg branch, with its output at $p$. Then the approval is a Leg call that showed its terms and $i$, with $D=v_i$ of $a_i$. The status of $d$ is common to both legs, permanent, and decided by the end of the epoch of $w$. Only this account can claim $p$, for $v_j$ of $a_j$ on ok and for $v_i$ of $a_i$ on abort. A partner's claim counts the value $v_i$ that $w$ gave only on ok.
- (c) *Recovery.* Recovery accepts $w$ and returns the opening of $p$. It accepts only legs that the account can claim once their status is decided.

Two more parts say that the parties can get at their money.

- (d) *Spending.* Assume (C) too, and exclude extraction failure, collisions, forgeries and foreign hits. Fix an honest account, and a canonical anchor in the current epoch, not before $s_0$. In each asset, let $C$ be the total of the account's legs that are decided there and of any plain notes that the seed holder can open. Let $A$ be the sum of $D+\mathit{cap}$, by asset, over the approvals of its included transactions. Then the seed holder can prove, at the end of the walk, any transaction that meets (R2), (R5) and (R6) and costs at most $C-A$ in both assets. With full tags a foreign hit is a collision, so this part adds no term to the bound.
- (e) *Early abort.* A null transaction that Alice has accepted can be included until $\kappa_1$ is taken, the epoch ends, $\mathsf{net}$ changes, or a reorganization removes its anchor. Whichever transaction takes $\kappa_1$ in $R_e$ decides condition 1, and the null makes it false.

Once each word is swapped for its opening, a step that (E) justifies unless a collision occurs, Lean proves (a) as `supply` and the common branch and the values of (b2) as `same_branch` and `payout`. Everything else is proved on paper.

The idea of (a) is to decide with hindsight who funded each note. On abort, Alice's leg funded her own note. On ok, it funded Bob's, and his funded hers. Either way each leg funds one note, worth what that leg gave. Alice's note may then be funded by a later transaction, but Theorem 3 allows that.

*Proof.* Exclude extraction failure and collisions.

(a) Fix an asset, and count values in it only. We build an instance of Theorem 3(b) at $L$.

The credits are positions. A deposit has source mint, and a plain output has its transaction as source. Let $p$ be the output of a leg $w_i$ of the deal $d$. If the status in $L$ is abort or open, give $p$ the source $w_i$ and the value $v_i$ of $a_i$. If it is ok, then condition $j$ is true, so by Lemma 5 a unique leg $w_j$ of $(d,j)$ is included. Give $p$ the source $w_j$ and the value $v_j$ of $a_j$. By Lemma 5, each leg $w_i$ is now the source of exactly one leg position, of value $v_i$ in its debited asset. Give each transaction the exit $\phi+\mathit{pub}$ in asset 0. Then (R2) and (R5) show that $\mathrm{out}(w)$ is at most the cost of $w$.

There are three kinds of write, and each write has one certificate.

- An included transaction $w$ sees itself and its account's transactions at earlier slots. It claims the positions that it lists, and its own output too if it used Last.
- Each listed account with a positive balance has a *sweep*, which exits that balance. It sees itself and all the account's transactions, and claims the listed positions.
- Each leg whose status is open has a *lock*, which exits $v_i$, sees only itself and claims the leg's position.

We verify the checks, starting with a transaction $w$. Its two lists in (R3) are disjoint, by their domains, and have no repeats. Each claim counts the value that we gave its position, because openings agree and a status decided in $L_w^{-}$ is the status in $L$ (Lemma 4).

If $w$ used Last, its own output is not in $L_w^{-}$, and so is not also listed. Condition $j$ stays true. Condition $i$ is true because $w$ took $\kappa_i$ in epoch $e$, and hence by height $h$. So the added term is the value of that output, and in every case the right side of (R4) is $\mathrm{val}(K)$. By Lemma 3, the left side contains the cost of each member of $V$, at distinct steps, and any other steps add nonnegative terms. Hence $\mathrm{out}(V)\le\mathrm{val}(K)$. A sweep's check follows likewise from the definition of its balance, and a lock's is immediate. So $L$ is sound, and the set of all writes is closed.

It remains to exclude blind cycles. The position of an open leg has only its lock as a claimant, since leg claims and Last both need a status that is decided in $L$. Any other claimed position opens to one account, through $`H_{\mathsf{pk}}`$ or $q_i$, so its claimants are that account's transactions and sweep. Order them by slot, with the sweep last, and each sees the earlier ones. By Theorem 1 there is no blind cycle, and Theorem 3(b) gives the claim.

(b) Exclude forgeries too. The witness opens $\mathit{acct}$ to the honest $\omega$, so the device signed the digest in (R6). By (D) and the equality of hash inputs, $\mathsf{net}$, $n$ and all the fields of $\mathit{eff}$ are those of one logged call. Then (R6) gives the epoch and the cost, and Lemma 3 gives the nonce. In particular, a leg and a null with one nonce exclude each other.

If the kind is "leg", the call was Leg. So $D=v_i$, and $\mathit{bit}$, $\mathit{pub}=0$, $b$ and the single output $`\mathit{cm}_i`$, with its opening, are the device's. The status depends only on the opening of $d$ and the chain, and the epoch in $d$ is the transaction's, so Lemma 4 applies. A claim of $p$ opens $q_i$, so it is made by this account, and it counts the stated values. A claim or Last term for the leg of $(d,j)$ counts the $v_i$ of $a_i$ only when the status in $L$ is ok.

(c) The call's $\delta$ is admissible, and (R1) gives $s_0\le e$. So recovery walks this account, and by Lemma 3 it hits $w$ at its slot $(e,n)$. There it knows every field of the device's context. The signed message fixed $\mathsf{net}$, $\mathit{acct}$ and $n$, the Leg branch fixed $e$ and $\beta_e$ through $d$, and $\mathit{ver}$ is on the published list. The memo is the device's and has a leg's length, so one of the trials inverts it. The checks in Leg make the encoding injective, given $e$ and $`a^{*}`$, so the decoded and recomputed values are the device's.

Conversely, whenever recovery accepts, it has opened the word to a leg whose $q_i$ opens to the account and whose assets lie in $`\{0,a^{*}\}`$. That is what a claim needs.

(d) Without a foreign hit, each hit is on the account's own transaction for that slot, and reads its cost. So by (b1) the walk has finitely many hits, ends in the current epoch, and reads at most $A$. This walk gives (R1). The openings from (c) and the plain notes, in order of position, give (R3), and the bound on the cost gives (R4). Then (C) supplies the proof.

With full tags, suppose that the walk hits at $(e,n)$ a transaction that belongs to another account or slot. Its epoch is $e$ by (R1), so its account or its nonce differs. Two different inputs of $`H_{\mathsf{tag}}`$ then have one digest.

(e) Neither the proof nor the minimum fee changes within the epoch, and an anchor in epoch $e$ stays among the last $W\ge E$ blocks. So the inclusion rule can fail only in the four ways listed. (The thin ledger also tests that the pool stays nonnegative, which holds by (a).) The last claim is Lemma 4, and the null's first word opens to an output other than $`\mathit{cm}_1`$. ∎

Once extraction failure, collisions and forgeries are excluded, this proof is deterministic, and its reductions run the game and the extractor once. So by [the one-run lift](../../12-quantum-proofs.md), Theorem 6 also holds for quantum adversaries that call devices classically, with all three errors taken against quantum algorithms. This needs an extractor that returns its witnesses beside the output of one run of the game, and leaves the distribution of that run unchanged.

### When the money can be spent

Parts (c) and (d) are what [a wallet that needs only its seed and the chain](../../goals.md#r39) asks of a swap, provided that the user checks what the device shows. In (d) and (e), however, a miner must still include the transaction, and in (d) another approved transaction with the same nonce may take the slot first.

Part (d) also needs $C\ge A$ in both assets. So a payout waits for a top-up if the account has run out of the fee asset, or if its earlier transactions were funded by plain notes that only the host can open. Finding plain notes from the seed is left to [the thin ledger](thin-ledger.md), where it is a sketch. In that ledger, proving a history of over 37,000 steps from scratch can also take a second funded account to pay for the work (Proposition 10 there).

That proposition counts no leg claims. The circuits of Section I admit one in a payment's proof and none in a work statement, so they fall short of (C) when a balance needs two new leg claims at once. Take an account that has spent the payouts of several legs, and is restored without a saved fact that counts them. It can claim only one, waits for a top-up that covers the rest, and then regains one leg per payment. Counted in hash calls, there is room for a repair. A work statement has 76 steps, or 73 at 50,000 transactions per second. If it gave up one and let another be a leg claim, it [would take](../../code/systems/consensus-checks-swaps/costs.out) 3,699 or 3,706 calls of the 3,711 available. A restore would then take one work statement per leg.

Finally, a foreign hit can freeze the whole account, although (a) to (c) still hold. That matters for the thin ledger's *short* tags, of 152 or 160 bits depending on the load. Theorem 5 of that page bounds the probability of a foreign hit (there, a *foreign record*) by $QT/2^{\tau}+2Q^2/2^{256}$, for $Q$ classical random-oracle queries and $T$ target slots per epoch, in accounts fixed before a random $\beta_e$. With that page's estimate of $T$ for all active accounts and their child slots, the bound reaches $1/2$ at $2^{113}$ to $2^{114}$ queries. The estimate is for one asset, and descriptors that a host can still name after $\beta_e$ enlarge $T$.

We have no quantum bound for short tags. Grover's search would nominally need $2^{57}$ steps for that $T$, and $2^{63.1}$ to $2^{63.6}$ when its targets are only the payments of a single epoch. Because profile P1 is sized for $2^{64}$ quantum queries, it uses full tags.

### What a partner can still do

An atomic swap need not be a fair one. Miners can make a deal abort by censoring it, in which case each leg that landed is refunded. The parties also hold some power over each other.

**Without a null,** Bob has a free option. Once Alice's leg has landed, he can watch prices until the deadline, and then complete the swap or walk away. If he leaves his tag untouched, her $v_0$ is locked until the tag can be proved absent. A seller with none of asset 0 cannot make a null and needs Last, which puts the deadline at the end of the epoch. Such a swap gives Bob the longest option, and Alice no early abort.

**With a null,** Alice has an option too. She can submit it at any time before Bob's leg lands, and a miner decides a race. She can even submit it without making a leg, which costs Bob one fee. The null takes an extra approval on his device, and he should check its fee limit there.

**Either way,** Bob's account stalls. From his offer on, any other transaction of his takes $\kappa_1$ and aborts the deal, and all his offers at one slot share that tag. Likewise, if two clones of a wallet start deals at one slot, at most one of their legs lands, and the other deal aborts. Legs and nulls expire with their epoch, unlike the spends of Corollary 2(b). In the thin ledger, whose facts take claims in order of position, an open leg also delays the account's later leg claims, unless the wallet proves that part of its history again.

## H. What a leg reveals

A leg brings two new fields, its memo and its note. We show that, to an outsider, the four fields of an honest deal look like independent random strings. So they reveal neither the terms nor which two legs belong together.

The memo needs some care. A device keeps no state, so it may be asked for several legs in one context, for instance when Alice tries a second partner. Encrypting with a pad derived from the context would then reveal the XOR of two plaintexts. The Feistel permutation makes different plaintexts look unrelated, as in the construction of [Luby and Rackoff](https://doi.org/10.1137/0217022).

**The game.** There are $N_s$ uniform PRF keys, which the adversary knows only by number, and salts have $\lambda$ bits. A party's tag and account are public functions of its key's number and its context. The hashes $`H_{\mathsf{q}}`$, $`H_{\mathsf{d}}`$ and $`H_{\mathsf{co}}`$ are random oracles, which the adversary queries classically $Q$ times. It also asks adaptively for $N$ distinct deals, each given by terms and by two keys with their contexts, which share $\mathsf{net}$, $e$ and $\beta_e$. For each deal it receives $`(b_0,\mathit{cm}_0,b_1,\mathit{cm}_1)`$, and it must tell whether these answers are real or uniform.

**Lemma 6 (the new fields look random).** The adversary's advantage is at most

```math
N_s\,\mathrm{PRF}+\frac{2NQ+5N^2}{2^{\lambda}}+\frac{4N^2}{2^{\eta}}.
```

*Proof.* Replace each PRF by a random function. A Feistel call on the halves $(X_0,X_1)$ computes $`X_{r+1}=X_{r-1}\oplus f_r(X_r)`$ for $r=1,\ldots,4$. Its output $(X_4,X_5)$ is a permutation of $(X_3,X_4)$, given by the independent function $f_4$.

Consider an ideal game, in which $f_2$ and $f_3$ answer every call with a fresh string. In it, a commitment $q$ is a fresh string for each distinct choice of key, context, $i$ and terms, and $d$, $`\mathit{cm}_0`$ and $`\mathit{cm}_1`$ are fresh for each deal. None of these strings is entered in the adversary's oracles. The answers in this game are uniform, and independent of the salts, the $q$, the $d$ and $f_1$. It equals the real game until one of three events.

1. An oracle query equals one of the challenger's inputs. Each domain has at most $2N$ of these, and each contains a salt or a $q$. So this costs $2NQ/2^{\lambda}$.
2. Two salts, two $q$ or two $d$ coincide. This costs at most $(2+2+1/2)N^2/2^{\lambda}$. Otherwise distinct deals differ in a $q$. So all the hash inputs that we treated as fresh are distinct, and two Feistel inputs under one key and context differ in $i$ or in $q_j$.
3. Two such Feistel calls share $X_2$ or $X_3$. Each $X_3$ is uniform. The inputs are distinct and independent of $f_1$, so their $X_2$ cannot agree if their $X_1$ do, and otherwise agree with probability $2^{-\eta}$. Over at most $2N$ calls, this costs $2\binom{2N}{2}/2^{\eta}\le 4N^2/2^{\eta}$. ∎

The lemma covers swaps between honest parties with honest hosts, once their proofs have been simulated. Circuits compute these hashes, so applying it takes the random-oracle heuristic. It gives the adversary no access to the inverse permutation, which only a holder of $k$ runs. Such a holder can read the terms and the partner's tag. Nor does it cover the partner, who sees $q_i$, and a null's anchor, shape and outputs. Tags, encrypted debits and proofs are left to [the thin ledger](thin-ledger.md), whose Theorem 6 covers them against passive attackers, up to a list of leaks, for one asset and without the swap's branches.

Several leaks lie outside the lemma, and its bound says nothing about them.

- **A leg has its own shape.** Its memo is longer and its minimum fee higher than a plain payment's. So it hides only among the transactions of that shape that land before the deadline, which may be few. Giving [all transactions one shape](../../goals.md#r45) would mean, among other things, padding every payment from 111 bytes to 191.
- **An offer shows a tag.** Alice can recognize Bob's next transaction by $\kappa_1$ until the epoch ends, and in the thin ledger for up to 576 blocks more, unless he uses up the tag with a null. Anyone who sees both a null and its leg can link them in the same way.
- **Looking up a leg shows interest in it.** That is why the parties send each other their paths. If a partner withholds one, or after a restore, [reading it safely](../../goals.md#r44) takes a private fetch.
- **The parties' messages carry both tags.** Their privacy rests on the connection's key exchange, for which we use ML-KEM-768. The 2,272 bytes that Section I counts are one key and one ciphertext, with no authentication. That stops an eavesdropper, but a relay that substitutes its own key learns the terms and both tags, and so links the legs.

## I. Costs, checks and related work

### Bytes

We [compute](../../code/systems/consensus-checks-swaps/costs.py) sizes from those of [the thin ledger](thin-ledger.md). With 256-bit digests and tags, a payment with one output takes 111.4 bytes on average in a new block, and 79.7 once its state word is pruned. That includes a 9-byte delivery header, which our model counts as its memo. A leg adds 80 bytes to this, and uses 76 of the 89. Each half of a shared transaction adds only 2 bytes. So two legs cost about 1.7 times as much as a shared transaction, or about twice as much after pruning.

| Digests; tags | Two legs, in a new block | Shared, in a new block | Two legs, after pruning | Shared, after pruning |
|-|-|-|-|-|
| 256 bits (P1); full | 383 | 227 | 319 | 163 |
| 256 bits; short | 357 | 201 | 293 | 137 |
| 384 bits (P2); full | 543 | 323 | 449 | 229 |

The table is for 100 transactions per second, and at 50,000 each entry grows by at most 4 bytes. All of them leave out the one proof for the whole block, whose share in P1 is 7–9 bytes per transaction at 100 per second, but 700–900 at one per second.

These figures assume that the two sides of a shared transaction already have a common key, with which to deliver their notes to each other. Strangers would also have to put two handshakes on chain, of 1.3 kB each with ML-KEM-768. Legs need none there, because each pays its own owner.

The closest alternative is the exchange-or-cancel design of Zexe ([Bowe et al.](https://eprint.iacr.org/2018/962)). One party makes a note that can be consumed either by paying its price or by canceling, and a second transaction consumes it. This too takes two private transactions, and the maker can cancel at once. In our ledger the closing transaction would need a second tag and a second output. We count 296 bytes for the pair, or 376 with one memo for recovery, against 383 for two legs. The second tag would be visible unless every transaction were padded. That is a cost of accounts: in a ledger of notes with the predicate in its spend circuit, the closing transaction would be an ordinary spend of two inputs.

### Fees, messages and time

The thin ledger's minimum is 4 fee units for a leg, against 2 for a plain payment or for half of a shared transaction. Validators keep the same set of tags as before.

Off chain, a swap takes 7.4 kB: 216 bytes of messages, two paths of 2,432 and a handshake of 2,272. A null transaction adds one wallet proof, of about 89 kB.

A swap takes two inclusions in sequence, and then [10–17 blocks](thin-ledger.md#catching-up) until an anchor covers the second leg and the notes can be claimed. Using the rule Last adds the same wait between the legs. The refund from a silent partner can take a whole epoch, 16 blocks to close it and 17 to reach an anchor, which is 3.6 days at 75 seconds per block.

Recovery without a backup of $s_0$ and $`a^{*}`$ walks one account per admissible descriptor. With at most 256 assets and 16 indices, that is about $2^{12}$ walks for each possible $s_0$. A walk looks up at least one tag per epoch. After ten years the thin ledger's intervals of 16 epochs give 65 values of $s_0$, and the walks make about $2^{27}$ lookups.

Each walk also needs its $\omega$, and so a verification key from the device. With [the signature that the thin ledger prices](../signing/ladder-hypertree-signatures.md), a key takes an approval and 10 s at 64 MHz, which comes to 11 hours for each $s_0$. A signing key that does not depend on $`a^{*}`$ cuts this to under 3 minutes, and leaves the proof of Theorem 6 unchanged, because the signed message names the account, which the device derives from the descriptor that it shows.

### Proving

Because the new branches are private, every wallet proof bears their cost, swap or no swap. Within [the circuit](../../code/systems/thin-ledger/circuits/counts.out), Leg and Last account for 6 hash calls and a leg claim for 54, or 56 when the higher load deepens the trees. Five calls of [the claim](../../code/systems/thin-ledger/circuits/src/swap.rs) open the deal and one computes the partner's word. The rest decide the partner's condition: a path of 38 or 40 calls to its word, its debit entry or a gap in the epoch tree, and ten calls from the entry to its first word. The second asset contributes no call.

| Transactions per second | Outputs | Calls | With the swap | Room in the geometry |
|-|-|-|-|-|
| 100 | 1 | 1,854 | 1,914 | 1,951 |
| 100 | 2 | 1,897 | 1,957 | 1,951 |
| 50,000 | 1 | 1,948 | 2,010 | 2,175 |
| 50,000 | 2 | 1,993 | 2,055 | 2,175 |

The last column is the thin ledger's smaller geometry, which is sized for two outputs. Proving time depends on the geometry; how full it is makes no difference. The swap therefore adds no proving time wherever it fits: our [benchmark](../../code/systems/thin-ledger/circuits/bench_times.out) records 0.23 s at the lower load and 0.33 s at the higher, on one core, the same as without it. Only the circuit with two outputs at the lower load overflows, by six calls, and it would give up one of the 14 misses that a proof can walk, which [take 20 calls each](thin-ledger.md#the-wallet-proof).

### Lean and code

In the [Lean files](../../lean/systems/consensus-checks-swaps/), amounts are natural numbers, and there are no hashes, signatures or probabilities. The files' swap model uses arbitrary tags and readings and runs a swap that closes with Last and is claimed in the next epoch. It also follows the status of a swap whose second leg never comes. What has no Lean name beside it is proved on paper. That includes the converse of Theorem 2, Theorem 4(a) and (b), the constructions of Theorem 5, the parts of Theorem 6 on approvals, recovery and spending, and Lemma 6.

Among [the programs](../../code/systems/consensus-checks-swaps), one tests Theorems 1 and 2 and Lemma 2 on all 1,728 systems of three writes and two credits. [A fuzzer](../../code/systems/consensus-checks-swaps/swap.py) exercises the unrolled relation with ideal hashes and three assets. It uses tags of 60 bits as well as of 4 bits, to make foreign hits common. It turns up no created value and no deal that fails to have exactly one outcome, and for each of 20 weakened rules it turns up one or the other. Signatures, approvals, reorganizations, position ranges and the sentinels of the epoch trees are absent from it. That program also executes the call Leg and recovery on real bytes. Every one of 18,144 combinations of altered host inputs is refused, cannot be proved, or is recovered from the seed. When the device's check on the descriptor, on the amounts or on the lengths is disabled, or an unchecked input gets into its context, some combinations lose funds.

### Related work

**Swaps.** Several shielded systems let a user claim a value that is settled only later. They include the order book of [Garreta et al.](https://eprint.iacr.org/2023/1868) and the open notes of [Goldberg et al.](https://eprint.iacr.org/2026/474), and [Benarroch, Gillespie, Lai and Miller](https://eprint.iacr.org/2024/982) survey others. [Engelmann, Kerber, Kohlweiss and Volkhov](https://eprint.iacr.org/2022/1002) instead merge private offers into one transaction, and [Thyagarajan, Malavolta and Moreno-Sánchez](https://eprint.iacr.org/2021/1612) swap across any chains that can verify signatures.

The idea of letting one place on a ledger decide between commit and abort appears in the cross-chain deals of [Herlihy, Liskov and Shrira](https://arxiv.org/abs/1905.09743), and [Zamyatin et al.](https://eprint.iacr.org/2019/1128) survey that field. One event likewise settles many payment channels in the protocol of [Egger, Moreno-Sanchez and Maffei](https://eprint.iacr.org/2019/583), in Blitz ([Aumayr, Moreno-Sanchez, Kate and Maffei](https://eprint.iacr.org/2021/176)) and in Thora ([Aumayr, Abbaszadeh and Maffei](https://eprint.iacr.org/2022/317)). In Shielded CSV, [Nick, Eagen and Linus](https://eprint.iacr.org/2025/068) make a transaction's effect depend on what the chain turns out to hold. Our null transaction is a form of the familiar pre-signed refund. [Han, Lin and Yu](https://eprint.iacr.org/2019/896) price the option that an atomic swap gives away, and [Nadahalli, Khabbazian and Wattenhofer](https://eprint.iacr.org/2022/700) design a swap that compensates a party who is left waiting.

**Solvency.** Rejecting equal keys abstracts the nullifier sets of Zerocash, Sapling and Orchard. That a set without blind cycles has a fractional kernel also follows from [Aharoni and Fleiner](https://doi.org/10.1016/s0095-8956%2802%2900028-x)'s fractional stable matchings, and is related to [Aharoni and Holzman](https://doi.org/10.1006/jctb.1997.1731)'s theorem on clique-acyclic digraphs. Theorem 2 is linear programming duality. In the language of distributed databases, Theorem 4(a) is the invariant confluence of [Bailis et al.](https://arxiv.org/abs/1402.2237), applied to solvency. Theorem 3(a) is the monotone case of CALM, the principle that monotone programs need no coordination, and the caps of Theorem 5(a) are escrow, or bounded counters.

**Keys.** Theorem 4(b) is the representation of a graph by set intersections through a cover by cliques, due to [Erdős, Goodman and Pósa](https://doi.org/10.4153/cjm-1966-014-3) and to Krausz. [Cachin, Lehnherr, Villacis and Wicht](https://eprint.iacr.org/2026/1503) use conflict graphs and their cliques to find how much consensus untraceable payments need. Theorem 5(d) combines the triangular isolation sets of [Parnas and Shraibman](https://arxiv.org/abs/1907.11632) with Frankl's bound, and comparing numbers by their prefixes is how [Lin and Tzeng](https://eprint.iacr.org/2005/043) solve the millionaires' problem.

Shared balances are also studied by [Guerraoui et al.](https://doi.org/10.1145/3293611.3331589) and in [CryptoConcurrency](https://arxiv.org/abs/2212.04895). [Frey, Gestin and Raynal](https://arxiv.org/abs/2302.06344) find how much consensus a deny list needs, and apply this to anonymous payments. [Wang et al.](https://eprint.iacr.org/2026/2199) use separate coins to let one user make payments concurrently. [Tas, Tse, Yang and Zindros](https://eprint.iacr.org/2022/384) build light clients for lazy ledgers, which log everything and leave conflicts to their readers, as at the end of Section C.
