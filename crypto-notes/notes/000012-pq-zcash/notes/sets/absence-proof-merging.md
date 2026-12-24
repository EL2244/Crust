# Absence proofs that a keyless service can extend and merge

In Tachyon a note has a new nullifier in every *epoch*, a fixed run of blocks, and validators keep only two epochs of values. To spend an older note, a wallet must prove that its nullifier is absent from each epoch that has closed since the note was created ([Chapter 5](../../05-sets.md)). It can hand that work to a *sync service*, which gets a list of nullifiers and no key. The service proves them absent, extends its proof as epochs close, and merges proofs for neighboring ranges. Set polynomials under curve commitments then tie the result back to the note.

Can hashes do the same? We design such a service, and build its circuits, as a variant of [the recursive design](../systems/recursive-design.md), which checks payments inside hash-based proofs that anyone can merge. The idea is to digest the list by a hash chain that runs forward in time, and to let proofs state implications.

Take a note created in epoch 5, whose nullifier in epoch $f$ is $`\mathrm{nf}_f`$. With a hash $D$, set

```math
L_5=0,\qquad L_6=D(\mathrm{nf}_5,L_5),\qquad L_7=D(\mathrm{nf}_6,L_6),\qquad L_8=D(\mathrm{nf}_7,L_7).
```

Call such a digest *clean* if each value hashed into it is absent from its own epoch.

1. When epoch 6 has closed, the service proves "$`L_7`$ is clean".
2. When epoch 7 has closed, it proves "if $L_7$ is clean, so is $L_8$". For this it looks up one value in one epoch.
3. The wallet recomputes the hash chain from its key and proves "if $L_8$ is clean, my note was not spent in epochs 5 to 7". For this it looks up nothing.

Modus ponens on the first two statements *extends* the service's proof to $L_8$. Modus ponens with the third *binds* it to the note. Each is a single recursive proof that compares hashes, however long the list. To *merge* two ranges, a service hashes their two claims into one digest, which the wallet can recompute too.

Assuming extraction for the recursive proofs, and that every epoch's values fit in its tree, no accepted payment rests on a false claim of absence, barring a hash collision or preimage (Theorem 1). Lean proves this for the relations that the proofs state, and for circuits and blocks it trusts compiled code for a test of the circuit files (Section 7). One proof by the wallet covers 896 epochs of an unmerged list, and one more binds eight lists (Theorem 2).

The gain is in download. Take a wallet with 12 notes that has been offline for a year, on a chain with ten payments per second. [We compute](../../code/sets/absence-proof-merging/costs.py) that the service cuts its traffic for absence data from 191 MB of private reads to 2–4 MB, a saving of about 9% of all that it must download to catch up. Nearly all of that comes from showing the expired nullifiers. Against a read server that is shown the same lists and sends their paths in the clear, the saving is about 3 MB, or 0.2%. The wallet must still derive every nullifier inside a proof, so it makes as many recursive proofs as it would without the service, or more (Section 6).

Privacy is the harder half. We give wallet rules and sketch what a service learns under them (Theorem 3), and it is more than the goal allows. For example, a payment that miners drop can later be tied to one of our sessions. Appendix A sketches a rule that closes this leak for a wallet on a single computer that keeps its files.

## 1. Setting

### The ledger

The values published in epoch $f$ form its *epoch tree* $F_f$, a sorted Merkle tree. A value is *absent* from $F_f$ if it lies strictly between two neighbors, and an *absence path* opens those neighbors. The epochs are chained by *records*: $c_f$ hashes the previous record $`c_{f-1}`$, the number $f$ and the root of $F_f$, with $`c_{-1}=0`$. A year has 103 epochs.

An *anchor* is the digest of the chain against which a proof is made. An anchor of *index* $e$ hashes $e$, the record $`c_{e-1}`$, the tree of notes and a tree of recent anchors. A *lift* is a path from an older anchor, or from 0, into that last tree. One lift can reach back into the previous epoch.

A note with key $\kappa$ has nullifiers $`\mathrm{nf}_f=N(\kappa,f)`$. A *version* is one proved instance of an approved payment, and its index is that of its anchor. For each input, a version of index $e$ shows $`\mathrm{nf}_e`$ and $`\mathrm{nf}_{e+1}`$, and proves absence from the note's birth to epoch $e-1$. It can be mined until the end of epoch $e+1$, and the nullifier for its block's epoch then enters that epoch's tree. So from index $f+2$ on, no version that shows $`\mathrm{nf}_f`$ can be mined, and we say that $`\mathrm{nf}_f`$ has *expired*.

### Proofs

A *step* is one recursive proof, which verifies up to two earlier ones, its *children*. Bulk work goes into an *inner proof*, a non-recursive proof about a table, which a step verifies.

As is usual for recursion, we assume extraction ([Chapter 7](../../07-recursion.md)). An efficient extractor turns an accepted proof into a *derivation*: a finite tree of satisfying assignments, one for each step, with the tables of their inner proofs. For the tables, we assume that the inner provers' hash calls, which use [keyed BLAKE3](../systems/hash-modes.md), behave as ideal ones.

We take a derivation to avoid two events. One is a collision of the keyed hash that forms each proof's header ([the proof format](../recursion/self-verifying-proof-format.md)). The other is a use of the *simulation trapdoor*: following [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010), the circuits also accept a preimage of a public constant. Nobody generates that preimage, and whoever found one could forge proofs. A derivation is *collision-free* if its tagged hash calls, together with the chain's, hold no collision within or across tags and no preimage of 0.

Theorems 1 and 2 are about given assignments and involve no attacker. Wherever a hash is ideal, its queries are classical.

### Goals

We want [sync that can be outsourced](../../goals.md#r23). A service should hold no key, read only the new epochs when it extends, fix no end in advance, and merge adjacent results whoever made them. One step should bind a list of any length.

We also want [sync to be blind](../../goals.md#r15). A service should neither tell a decoy from a real list nor predict a nullifier outside its list, though it may recognize a spend inside it.

## 2. Construction

The recursive design already has a service, with [an inner proof](../short-proofs/recursive-inner-proofs.md) and [steps](../systems/recursive-pruned-ledger.md) that we call the *backward-chain circuits*. They hash a list from its newest value to its oldest, so a new epoch changes every link and nothing can be extended. They bind 928 values in two steps. We change their inner table and their steps serve, update and bind, which become Serve, Join and Derive. We add no circuit.

### Facts, leaves and caches

Let $D$ and $P$ be BLAKE3 under two new tags. There are two kinds of fact, and $[\varphi]$ is the hash of the arguments of a fact $\varphi$, under a tag for its kind.

The wallet wants the fact $U(\mathrm{lo},t;\kappa)$, for "unspent". It says that $N(\kappa,f)$ is absent from $F_f$ for $`\mathrm{lo}\le f<t`$.

The service proves facts $S(l,t;L)$, for "segment". This says that the digest $L$ is clean for epochs $l$ to $t-1$, and it mentions no key. Formally, $S$ is the least predicate that holds in three cases, where equations range over the hash calls made.

- **(e)** The range is empty: $t\le l$.
- **(d)** One value was added: $L=D(g,L')$, where $g$ is absent from $`F_{t-1}`$ and $S(l,t-1;L')$ holds.
- **(n)** Two segments were merged: $L=P([S(l,m;L_1)],[S(m',t;L_2)])$, where $m'\le m$ and both facts hold.

A *leaf* is 0, a fact $[\varphi]$, or an implication $P([\varphi],[\varphi'])$ whose premise is a segment $\varphi=S(x,t;L)$. The leaf 0 is true, $[\varphi]$ is true if $\varphi$ holds, and an implication is true if $\varphi$ implies $\varphi'$. An implication whose conclusion is $\varphi'=U(\mathrm{lo},t';\kappa)$ is a *promise*. For a promise to be true we also require $U(\mathrm{lo},x;\kappa)$ outright, so that any epochs before the premise's range are already settled.

Steps pass leaves along in a *cache*, a proof with statement $(a_0,a,T)$. Here $T$ is a Merkle tree of 256 leaves, in 32 *pages* of 8, and $a_0$ and $a$ are an earlier and a later anchor. A circuit cannot know whether an anchor belongs to the real chain, since only a validator can check that. So a cache's claim is conditional. Call an anchor *good* if it is the chain's or 0. The cache is *true* if, whenever $a$ is good, $a_0$ is good and all its leaves are true.

### The inner table

The service's inner proof handles four lists at once, with one row of its table for each value. A list occupies a run of consecutive rows, from its newest epoch down to its oldest, because each record vouches for the one before it.

The statement is a record $c$ and, for each list $`j<4`$, the digests $`\mathrm{in}_j`$ and $`\mathrm{out}_j`$ before and after the run, the oldest epoch $`\mathrm{lo}_j`$, and a bit $\beta_j$ that says whether the list is in use.

A *live* row opens a record, holds an absence path for a value $g$ under that record, and has digests $y$ and $y'=D(g,y)$. If the record is the chain's and the calls are collision-free, $g$ is absent, as in Section 2 of [the page on the inner proofs](../short-proofs/recursive-inner-proofs.md), which calls rows *lines*.

Each row has bits $\mathrm{top}$ and $\mathrm{go}$. For each list it also has bits $\rho_j$, $\sigma_j$ and $\eta_j$, which mean that it belongs to run $j$, starts it and ends it. Sums are modulo 2, and the row after the last is all zero. The constraints are:

1. $\mathrm{top}+\mathrm{go}=\mathrm{live}$. If $\mathrm{top}=1$, the record hashes to $c$. If $\mathrm{go}=1$, it hashes to the predecessor named in the previous row's record, and $y'$ is the previous row's $y$.
2. If $\rho_j=1$, the row is live.
3. If $\sigma_j=1$, then $\rho_j=\mathrm{top}=1$ and $`y'=\mathrm{out}_j`$. Over all rows, $\sum\sigma_j=\beta_j$.
4. If $\eta_j=1$, the record's epoch is $`\mathrm{lo}_j`$ and $`y=\mathrm{in}_j`$.
5. Each row's $\rho_j+\eta_j$ equals the next row's $\rho_j+\sigma_j$.
6. $\rho_j(\mathrm{top}+\sigma_j)=0$.

This proof takes the place of the service proof of that page, and keeps its shape and its constant $C$. A ledger that has verified service proofs must give it a new $C$, by the rule on formats there.

### The steps

**Serve** is the service's step. It verifies the inner proof, opens $a$ to an index $e$ and the record $c$, and takes $a_0$ to $a$ in at most 98 lifts. For each list in use it writes one of the leaves

```math
[S(\mathrm{lo}_j,e;\mathrm{out}_j)]\qquad\text{or}\qquad P\bigl([S(l,\mathrm{lo}_j;\mathrm{in}_j)],\,[S(l,e;\mathrm{out}_j)]\bigr),
```

where the prover chooses $l$. All other leaves are 0. With no list in use, the cache only links two anchors. Such a *public lift* concerns no wallet, so all can share it.

**Own** is the step of a wallet that does the work itself, and is unchanged (it is "sync" in Lemma 10 of [the recursive ledger](../systems/recursive-pruned-ledger.md)). It opens and lifts as Serve does, with at most 65 lifts, and writes $U$ facts from keys and absence paths. All other leaves are 0.

**Join** draws the conclusions, and needs no key. It has two children, old and new, whose anchors must meet: $\mathrm{old}.a$ is $\mathrm{new}.a_0$, $\mathrm{new}.a$ or 0. Its own later anchor is $\mathrm{new}.a$, and its earlier one is $\mathrm{old}.a_0$ or $\mathrm{new}.a$. It rewrites one page of old's tree, or of an empty tree. Each slot of that page looks at its present leaf $u$ and at one leaf $v$ of new, and becomes one of the following:

- 0, $u$ or $v$;
- the union of $u$ and $v$, if they are $U$ facts on one key whose ranges touch;
- $[S(l,t;P(u,v))]$, if $u$ and $v$ are segments as in (n), which *merges* them;
- $q$, if $v=P(u,q)$, which *extends* a segment;
- $q$, if $u=P(v,q)$, which *binds* a segment to a promise.

**Derive** is where the wallet makes promises from its keys. It rewrites one page of its child, or of the empty cache at anchors $(0,0)$, and keeps that cache's anchors. It verifies a child in either case, and any cache will do.

Derive has two registers, $A$ and $B$. A register $(\mathrm{lo},x,t,\kappa,L)$ stands for the promise from $S(x,t;L)$ to $U(\mathrm{lo},t;\kappa)$. Eight *lanes* run one after another, and each does the following.

1. *Load.* The first lane leaves $A$ unset and loads $B$. A later lane either carries on with $B$, or saves it as $A$ and loads a new one. A load needs $x\le t$ and one of three grounds: the promise is already a leaf, $[U(\mathrm{lo},t;\kappa)]$ is a leaf, or $\mathrm{lo}=t$. The leaf may be on any page of the cache being rewritten, as it was before the step.
2. *Advance.* Up to 112 times, set $L:=D(N(\kappa,t),L)$ and $t:=t+1\bmod 2^{64}$ in $B$.
3. *Fold*, optionally, to retrace a merge. This needs $A$ to be set, with the same key as $B$ and with $A.x\le A.t$. In $B$, the digest $L$ becomes $P$ of the two registers' premises, $x$ becomes $A.x$, and $\mathrm{lo}$ becomes $A.\mathrm{lo}$ unless $`A.t<B.\mathrm{lo}`$.
4. *Write*, optionally. Lane $i$ may write $B$ to slot $i$, which otherwise keeps its leaf.

**Spend** uses a cache in a version of index $e$. It lifts the cache's $a$ to the version's anchor. For each input born before $e$, it reads a leaf $[U(\mathrm{lo},e;\kappa)]$ on that input's key $\kappa$, with $\mathrm{lo}$ at most the birth.

| Move | Who | Steps |
| --- | --- | --- |
| Start a segment | service | Serve |
| Extend a segment | service | Serve, then Join |
| Merge two segments | service | Join |
| Derive a note's nullifiers and fold the results | wallet | Derive |
| Bind a segment to a note, or update the note's proof | wallet | Join |

One thing is lost against set polynomials, where a quotient shows that one list is a subset of another. A promise names its list's start, its end and the shape of its merges, which are not associative. So each result from a service needs a promise derived to match it, value by value along the hash chain. By loading at $\mathrm{lo}=t$ the wallet can take up a list midway, and so bind any suffix, but it cannot bind an arbitrary subset.

## 3. Soundness and completeness

First, the table really contains the run that its statement describes.

**Lemma 1 (runs).** If $\beta_j=1$, the table holds records $1,\dots,r$ chained backward from $c$, the last of them for epoch $`\mathrm{lo}_j`$. It holds values $g_i$ with an absence path under record $i$, and digests with $`y_r=\mathrm{in}_j`$, $`y_{i-1}=D(g_i,y_i)`$ and $`y_0=\mathrm{out}_j`$.

*Proof.* By constraint 3, some row has $\sigma_j=1$, and that row is tied to $c$ and $`\mathrm{out}_j`$. Suppose that a row has $\rho_j=1$ and $\eta_j=0$. By constraint 5 the next has $\rho_j+\sigma_j=1$. Since $\sigma_j$ forces $\rho_j$, it has $\rho_j=1$ and $\sigma_j=0$. It is then live, and constraint 6 gives $\mathrm{top}=0$, so $\mathrm{go}=1$ and it continues both the records and the digests. The row after the last is zero, so the run must reach a row with $\eta_j=1$. ∎

Constraint 6 is essential. Without it a run in our table could restart at $c$ with a free $y'$, and a note could be spent twice.

Next, every step preserves truth. The validator checks just one anchor, the payment's, and goodness flows backward from there through the lifts to every cache beneath it.

**Theorem 1 (soundness).** Let every epoch's values fit in its tree. In a collision-free derivation, every cache is true. So if Spend passes at an anchor of the chain, of index $e$, then each input's $`\mathrm{nf}_f`$ is absent from $F_f$ for every $f$ from its birth to $e-1$.

*Proof.* Induct on the derivation, and suppose that the cache's anchor $a$ is good.

*Serve and Own.* Here $a$ is a hash, so it is not 0, and it opens to the chain's $`(e,c_{e-1})`$. The lifts make $a_0$ good. Record $i$ of a run is $`c_{e-i}`$, so $`r=e-\mathrm{lo}_j`$ and each value is absent from its own epoch. For Own that is the claim. For Serve, $r$ uses of (d) take $`S(l,\mathrm{lo}_j;\mathrm{in}_j)`$ to $`S(l,e;\mathrm{out}_j)`$. When $`l=\mathrm{lo}_j`$, the first of these holds by (e).

*Join.* Since $\mathrm{new}.a$ is good, so are $\mathrm{new}.a_0$, $\mathrm{old}.a$ and $\mathrm{old}.a_0$, and both $u$ and $v$ are true. Unions and merges follow directly. By its tag, a true leaf $P(p,q)$ is an implication, with $p=[\varphi]$ and $q=[\varphi']$. If $p$ is a true leaf too, then $\varphi$ holds, and so does $\varphi'$.

*Derive.* We check that the registers always hold true promises. For a load from a $U$ leaf or at $\mathrm{lo}=t$, the conclusion holds outright, and $x\le t$ gives $U(\mathrm{lo},x;\kappa)$.

For an advance, suppose that the new premise $`S(x,t+1;D(\mathrm{nf}_t,L))`$ holds, and ask by which case. By (e), $t+1\le x$, and $U(\mathrm{lo},x;\kappa)$ suffices. By (d), $`\mathrm{nf}_t`$ is absent from $F_t$ and $S(x,t;L)$ holds, so the old promise gives the rest. Case (n) would be a collision between $D$ and $P$. If $t$ wraps to 0, the conclusion is empty.

For a fold, the new promise needs $U(\mathrm{lo},A.x;\kappa)$. Either $A$ supplies it, or $`A.x\le A.t<B.\mathrm{lo}`$ and it is empty. That also settles case (e), and (d) would be a collision. In case (n) both registers' premises hold, and so do their conclusions. Either those ranges touch, or the second is the whole claim.

*Spend.* Its lift makes the cache's anchor good, so the leaves that it reads are true. ∎

This is what the ledger asks of a cache. Theorem 8 of [the recursive ledger](../systems/recursive-pruned-ledger.md) shows that no note is spent twice, and our Theorem 1 takes the place of Lemma 10 in its proof. That theorem is written for the backward-chain circuits, so this last step is a sketch, though Lean proves a variant of it (Section 7). It needs a collision-free derivation for every proof on the chain, and each transparent input and each mint (a publicly created note) to be used once. It takes a test network's constants, one key for headers, and these circuits from genesis. It does not cover a change of circuits, which would also void every cache.

Now we count what honest parties need. A merged list has a *lower half* and an *upper half*, and either may itself contain merges. The *merge point* is the epoch $m$ at which the lower half ends. The upper half starts there or earlier.

**Theorem 2 (completeness).** Let the listed values be absent, let every epoch's values fit in its tree, and let all epochs be below $2^{24}$, the range of a record's epoch field. Then the steps' relations can be satisfied as follows.

(a) A service needs only the new values, their absence paths, anchors, and each list's current $(l,t,L)$ with its cache. It starts 4 lists, of at most 4,095 values in all, in one step. It extends them by up to 98 epochs in two steps, if Serve's lifts take the cache's $a$ to an anchor of the new end. It merges 8 lists in one step if the anchors of the two caches meet. Lifting a cache takes one step for each public lift that it uses. Lists that are extended or merged together must have their lower parts on one page of old, and the rest in new. The digest $L$ does not depend on how extensions were batched.

(b) Take a list from $l$ to $t$, in which no part ends before it starts and no lower half ends after its upper half. Let its values from some epoch $s$ on, with $`l\le s<t`$, be the nullifiers of a key $\kappa$, and put $k=t-s$. Let it have $\mu$ merges, of which $\mu'$ have a merge in their upper half. Among those $\mu'$, let no more than 30 form a chain in which each lies in the upper half of the one before. Then it has a promise of $U(s',t;\kappa)$, for some $s'\le s$, within

```math
\left\lceil\frac{k}{896}\right\rceil\text{ steps if }\mu=0,\qquad\text{and otherwise}\qquad\left\lceil\frac{k/112+2\mu+1}{7}\right\rceil+\mu'.
```

Besides the key, the wallet needs the list's shape, at most one digest from each of its hash chains, taken at $s$ or at a merge point, and any one cache as a child. It needs no data from the chain.

(c) One Join binds 8 promises on one page of a cache whose anchor is 0, or is the $a_0$ or $a$ of the service's cache. Suppose that the wallet also has a $U$ leaf for the same key, in a cache at one of those last two anchors, and that the new range touches the leaf's. If the promise was loaded from that leaf, the bound fact covers both ranges. If it was derived at anchor 0, uniting them takes at most two more steps.

*Proof.* (a) A start is one Serve, and a merge or lift is one Join. To extend, Serve takes $l$ and $`\mathrm{in}_j`$ from the old leaf and writes the implication, which Join applies.

(b) Build the promise along the structure of $L$. We do each part from some epoch $h$ at or after its start, and the whole list from $s$. A part that ends at or before $h$ is a load with $\mathrm{lo}=t$, and each use of (d) after it is an advance. For a merge at $m$, do the lower half from $h$ and the upper half from $\max(m,h)$, and fold. So $h$ is always $s$ or a merge point. A hash chain has at most one load, which is at $h$ or, for a lower half that ends earlier, at its own merge point. Since no lower half ends after its upper half, each epoch from $s$ to $t-1$ is advanced once, even where halves overlap, and there are $k$ advances in all.

Each lane writes its promise, so a later step can resume. If $\mu=0$, all eight lanes advance, which makes 896 values per step. Otherwise there are at most $2\mu+1$ hash chains. If an upper half has no merge, its fold rides on its last lane. So $\lambda\le k/112+2\mu+1$ lanes do the work. A new step spends one idle lane on reloading $A$, and reloads $B$ in the first of seven working lanes.

An upper half that has a merge ends the step. The next step reloads both halves in two idle lanes and folds them, which begins a new phase. If phase $i$ has $\lambda_i$ working lanes, the first takes $\lceil\lambda_0/7\rceil$ steps, and each of the $\mu'$ later ones at most $\lfloor\lambda_i/7\rfloor+1$. Between steps, take the merges whose upper half has a merge and holds the current position. They form a chain, so at most 30 of their lower halves are still needed, besides the promises on the page just written. That page holds the current promise and, inside an upper half with no merge, its lower half, which the lane that reloads $A$ writes again. So one of the 32 pages of an initially empty tree is always free.

(c) Take the promises as old and the service's cache as new. A promise that was loaded from a $U$ leaf already includes that leaf's range. From anchor 0, one more Join lifts the cache with the $U$ leaf, if it is not yet at the service's $a$, and another takes the union. ∎

## 4. Sessions

The circuits decide what can be proved, but what a service learns depends on when the wallet asks and for what. Our *session rules* follow three principles: list only expired nullifiers, ask for the same range for every note, and act the same way with decoys as with notes. They are for a *stateful wallet*, one that relies on the files of its computer, the *host*.

The wallet keeps a cache called its *base*, at an index $z$ that never falls. It also keeps recent absence paths and its *roster*, the lists that it has handed out. A *loss* is anything that breaks this state: a restore, a rescan, a clone, a rollback or a new verifier key.

The wallet can also *sync locally*, by fetching absence paths from a read server and running Own. The base moves either to the end of a finished roster or, by local sync, to a multiple of $G=98$, whatever notes the wallet holds. Let $\tau$ be the first epoch whose nullifiers have not expired.

1. **Open.** If no roster is kept, open a session when $\tau$ has jumped by 6 or more, or when there is no base. Do so with or without notes. With no base, set $z$ to the oldest note's birth, or to $\tau-1$ if there is no note, rounded down to a multiple of $G$. Check which notes have been spent, and draw a session identifier.
2. **List.** Make 8, 16, 32, … lists for epochs $z$ to $\tau-1$, each starting from the digest 0. Each unspent note gets a list of its true nullifiers, even for epochs before its birth, and the rest are decoys. Sort the lists by a keyed hash of each list and $z$. A note found later is synced locally.
3. **Decoys.** A decoy value hashes only a key of the host, the decoy's number and the epoch. A *pad*, which stands in for the nullifier of a spent note, does the same with the note's key in place of the number.
4. **Split.** Divide a range longer than $2G$ between two services, at a point fixed by the range, and merge the results at home. Each service's cache runs from the first anchor of its part's first epoch to the first anchor of the epoch after its last, so the two caches meet. Start each part's lists from the digest 0, and sort each part afresh, by its own values and first epoch, so that neither the digests nor the order pair the parts. Optionally, in a *relay*, the second service extends the first one's cache.
5. **Close.** When the answer arrives, check its proof, its anchors and all its leaves, and reach one *verdict* on the whole. Then run Derive and Join, even if every list is a decoy. If the wallet's own prover fails, send nothing.
6. **Replay.** If a service refuses, lies or stays silent, replay the roster to the next, with pads in any new epochs for notes spent meanwhile. In the last resort, read all the roster's epochs locally. Keep the roster until $z$ passes it.
7. **Pay.** Sync the last epochs locally, on a copy of the base. For a version of index $e$, a note has a *gap* if its leaf and the paths held do not reach epoch $e-1$. A payment from such a note waits.
8. **Pick.** When the wallet picks inputs, it takes notes in a fixed order, and waits while an earlier note in that order has a gap.

The last rule guards against *paying twice*, that is, settling one debt with two valid payments. If a user enters a payment again after a restore, we want it to share an input with the first attempt, so that only one can be mined. Skipping a note can defeat that, and so can choosing inputs by hand.

### A window into the future

Under these rules the service starts work only when the wallet returns. The user may instead open a *window*, in which the service gets future nullifiers and extends its proof while the wallet is away. A window has an end $W$, a multiple of 8, which may be raised while no version is *live*, that is, still able to be mined.

- **Open** only with no roster and no unmined version of index $\tau-1$ or more. Move $z$ to $\max(z,\tau)$ by local sync, check for spends, and hand one service a roster that runs to epoch $W-1$.
- **Extend.** The service works alone. If it finds a listed value $g$ in an epoch tree, it lists $D(g,0)$ in its place and reports the find with its path.
- **Fetch** and bind at every sync, on a copy of the base until $W$. The jumps of rule 1 count from $W$.
- **Replay** only expired epochs. If a mined version shows a list's value, pad that list from the version's index on.
- **Pick** without reading the roster, since a loss would erase it and change the picks. Ask the user before spending an input that is listed, or linked to a listed one (Section 5), and wait if the answer is no. A retry keeps the first input of any live version.

The service now knows nullifiers that have not expired, so mempools must check a transaction's proof before they reserve its nullifiers.

The picks do not always prevent paying twice. We ran [a toy model of these rules](../../code/sets/absence-proof-merging/window_loss_walk.py) for 40,000 random walks in each setting. No walk paid twice when the files were kept, or when they were lost with one payment in flight. With a loss and several payments allowed in flight, 5 walks paid twice, and 3 did even with no window. Picks that read the roster, to prefer unlisted notes, paid twice in 30 walks with one payment in flight and in 34 with several.

### What the rules cost in liveness

Rule 8 makes one note with a gap stop all picks, so services that refuse can hold up every payment until the wallet has read the roster's epochs itself. A read server that falsely reports a note unspent puts a value in the roster that nobody can prove absent, so the roster fails at every service and ends in local reads. And local sync, the last resort, needs every epoch tree since the base, so a tree that no archive serves stops the wallet.

## 5. What a service learns

A service that is handed a list in the clear must learn something, and we take that as the *allowance*. It sees the session, the range and the values, including those in a proof that it extends. It sees whether a listed value equals one shown elsewhere, and it may refuse by value. The *wide allowance* adds the values in another service's proof.

The attacker $C$ is an active coalition of services, mempools, miners, payers and payees, without the wallet's keys. It sees the wallet's requests, the chain and the mempool, with payments timed and inputs picked as the wallet does it. Two versions are *linked* if they come from one approved payment, or if they spend one note at indices at most one apart and so share a nullifier.

The coalition is fixed in advance, and the keys of the wallet and the host stay secret for good. They are long-lived, so whoever learns them later can sort the notes from the decoys in every past roster. An *honest* read server answers truly and stays outside $C$, which sees nothing of the reads. One that joined $C$ would see which epoch trees are read, as for a note found late, and in how many passes. The entries read would then be hidden only under the lattice assumption of the private reads.

We say that an item is *revealed* if the simulator is given it. A listed value is given only as its *name*, which is its note, decoy or pad together with its epoch, and names are given only up to one renaming. So the simulator learns which values are equal.

The theorem assumes that steps are *hiding*: an honest step's proof has a distribution that depends only on its circuit and statement. Theorem 9 of [the page on hiding](../zero-knowledge/proof-cycle-node-hiding.md) gives this up to a statistical error, for true randomness, under hypotheses on the circuits, which we assume for ours. We also assume *complete provers*, which never fail on a true statement, though [the inner prover of Own can abort](../systems/honest-prover-completeness.md).

**Theorem 3 (leakage, in sketch).** Assume ideal hashes, hiding steps, zero-knowledge payments, complete provers, finality, one key per note, honest read servers and correct checks for the wallet's own spends. Leave running times aside.

(a) Each service move in the table of Section 2 has a *single-list variant*, with one list in a cache and one Join before the cache is passed on. This variant can be simulated from the wide allowance and the merge points of the caches passed on.

(b) With no loss and no window, the requests of Section 4 reveal only:

- their times, ranges, numbers of lists and verdicts, and which rosters are repeated whole;
- with no base, the oldest note's age to within $G$, through the range;
- in a relay, where the first segment starts and which lists continue which;
- matches with versions that are not on the chain, and through them all linked versions, even one that is mined later.

No live or mined version itself shows a listed value. A payment that waits reveals a gap in its input or in a note ahead of it, so services can set the time of every such payment, up to the point where the wallet reads locally. After a loss, repeated values also reveal which notes are unspent, when they were first listed, and which decoys two rosters share.

(c) With no loss, a window also reveals $W$, the wallet's fetches, and that no version was live when the lists were handed over. It ties to the session every version on a listed note with index $`z-1\le e<W`$, and all versions linked to those. $C$ can bar them from the chain, and can fake a spend to a wallet that checks no proof. But it can put a listed value into an epoch tree only by mining the wallet's own version.

*Proof sketch.* Simulate the payments that the wallet sends. Promises never leave the wallet, and requests depend on them only through the verdict, since by Theorem 2 an accepted answer binds for any holder. So we can replace nullifiers, pads, decoys and sorting hashes by uniform strings, one for each name. An honest cache that is passed on can be proved again from its anchors and leaves, by Theorem 2, and its last step is an honest Join, which hides how it was made. A verdict reads only the answer, block headers and the values handed over, so the simulator can compute it.

The error is one zero-knowledge term for each payment, a hiding term for the caches passed on, and a term for guesses and coincidences. For $n_c$ caches, the page on hiding bounds the second by $2^{-116.7}\sqrt{n_c}$. With $n$ secret keys of 256 bits, $V$ listed values and $Q$ queries, the last is of order $(n+V)(Q+V)/2^{256}$, [which is](../../code/sets/absence-proof-merging/sessions.out) $2^{-117}$ for 16 lists over a year at $Q=2^{128}$. With seeded randomness, as in our prover, Theorem 11 of that page adds its PRF and collision terms, if the random strings do not repeat. The circuits compute $N$ and $D$ while we treat them as ideal, so the sketch rests on [the random-oracle heuristic](../../conventions.md#from-proofs-to-witnesses).

(a) The requests are the allowance's items, and only the merge points are new. If $C$ lacks a value and all digests above it, it cannot query $D$ there.

(b) Every move depends only on the chain's tips, $z$, the number of lists and verdicts. Rosters have disjoint ranges, so their names are fresh whatever the lists hold. The value $`\mathrm{nf}_f`$ occurs only in versions of index $f-1$ or $f$. It is first listed when it has expired and its note is unspent, so those versions are neither live nor mined. After a loss, unspent notes repeat from their first listing and spent ones do not.

(c) Whether the service finds a value depends only on that value and the epoch tree, so verdicts still need no key. A version matches exactly when one of its nullifiers is listed. Links carry the match onward, even past $W$, until a new payment two indices later, and a payee or a later roster can still tie that one. Every value in an epoch tree is a proved hash output (rule V6 of [the recursive ledger](../systems/recursive-pruned-ledger.md)), so putting a listed one there needs the key or a preimage. ∎

A full proof would need a formal game. Its last step would also need extraction in the presence of simulated payments, which the hypotheses do not give.

### Where our sessions exceed the allowance

In two respects the sessions do well. A cache that is passed on carries digests rather than values, and with a base the requests hide when notes were born. But they also reveal the padded number of notes, merge points and relays, and a wait reveals age. Each roster starts where the last one ended, so sessions can be chained. And the lists travel together, so one match, or one note's key, identifies the whole roster.

Miners can force such a match against our rules. Suppose that a wallet sends a version of index 10, which shows $`\mathrm{nf}_{10}`$ and $`\mathrm{nf}_{11}`$, and miners drop it. The note is still unspent, so a later session that covers epoch 10 lists $`\mathrm{nf}_{10}`$. A service that watched the mempool now knows whose session this is, and ties it to every linked version, including a retry that is mined. Similarly, a read server that falsely reports a note unspent makes the wallet list a nullifier that is on the chain. Appendix A addresses both.

A loss adds links. Decoys repeat after it, and in 7–12% of the runs of [a toy model](../../code/sets/absence-proof-merging/two_world_leak.py) with a loss, they linked two rosters that no note linked. A host that has lost its files also spends listed notes without warning. A window ties all the spends inside it to one identifier, its end dates the user's return, and a later roster can tie a spend after $W$ to it.

## 6. Costs

We count steps and bytes for the recursive design's 81 kB variant, with [a script](../../code/sets/absence-proof-merging/costs.py) that follows Section 2 and the proof of Theorem 2. A cache is 81 kB. With [our circuits](../../code/sets/absence-proof-merging/), on one core of a Xeon 8488C, [a step takes](../../code/sets/absence-proof-merging/times.out) about 0.28 s, plus its inner proof if it has one. That adds 0.11 s to a Serve on 412 rows and 0.95 s to a full one, and 0.18 s to an Own on 824 rows. The wallet uploads 32 bytes for each value, where local sync downloads a path of 2 kB. A *note-year* is one note's 103 values for a year.

| | Backward chain | Forward chain | Local sync |
| --- | --- | --- | --- |
| Longest list | 928 values | $2^{24}$ values | |
| Wallet's steps to derive a note-year's nullifiers, with full lanes | 0.11 | 0.115 | |
| Wallet's steps after the answer arrives | 2 for each cache | 1 for eight lists | |
| Service's steps per note-year, proving 8 notes every epoch | 13 | 52 | |
| 12 notes over a year, in 16 lists: wallet | 4 steps | 4 steps, 1.1 s | 4 steps, 1,648 rows, 1.5 s |
| The same: service | | 7 steps, 1,648 rows, 2.4 s | |
| 8 notes over 10 years: wallet | 18 steps | 11 steps, 3.0 s | 2 steps, 8,216 rows, 3.2 s |
| The same: service | | 7 steps, 8,216 rows, 4.7 s | |

The counts exclude the payment itself and the public lifts, and each time is a sum of measured steps, excluding the network and path reading. A public lift covers at most 98 epochs and needs a Serve and a Join. Ten years call for eleven lifts, roughly 6 s. A service spends this time once across all the sessions that can share the lifts, and otherwise repeats it for each session.

The last four rows are best cases for the wallet, since they assign each list to a single service and take a year's base to be exactly 103 epochs old. [The session rules cost it more](../../code/sets/absence-proof-merging/sessions.out).

- *Split ranges.* When rule 4 splits a range, the wallet needs a second cache, an extra Join for eight lists, and the Derive lanes that retrace one merge in each list. It can instead bind the parts in turn, loading the second part's promises from the facts that the first has bound. Ten years are always split. For 8 notes in two equal parts bound in turn, the wallet takes 12 steps, or 3.3 s, and the two services 6 steps in all.
- *Older bases.* The base of a wallet that was online moves only at multiples of $G$. So it can be up to 97 epochs older, and a year's lists have 103 to 200 values. From 113 to 196 values the wallet takes 6 steps, or 1.7 s, against 4 longer steps of local sync. Above 196 the range is split, which takes 8 steps. The session grows from 0.13 MB to at most 0.26 MB.

So a service saves the wallet little or no proving. The wallet no longer checks absence paths, but it must still derive every nullifier, 896 to a step. After a year, in the table's case, it saves the inner proofs on 1,648 rows, or 0.4 s, and no step. After ten years it spends nine or ten more steps to save one inner proof on 8,216 rows, and the two nearly cancel.

Against the backward chain, the gain is that lists can grow and merge. Up to 116 epochs, the backward chain needs no more steps. Recursion also gets deeper, by one with each Derive, each merge and each extension of 4 lists.

A window moves the wallet's work ahead of time. For eight notes, one Derive makes a year of promises in advance, and the service spends four steps on each epoch. Returning at $W$ then takes one Join before the payment. A return later than $W+5$ opens an ordinary session, and notes born inside the window gain nothing.

The saving is in bytes. A wallet that syncs locally must fetch its paths privately, or else show its nullifiers to the read server. [We compute](../../code/sets/absence-proof-merging/costs.out) that after a year offline a service saves 8–10% of all that the wallet downloads, at loads from 1 to 100 payments per second, and Appendix B works through the case of ten. The design's relay rules allow 6.7 payments per second, and its blocks hold [about 21](../../code/systems/recursive-design-specification/bytes.out) per second from the wallet of that appendix. So the loads of ten and more assume raised caps.

That comparison sets a service that sees the values against reads that hide them. A wallet could follow the same rules, decoys included, and fetch the paths for its roster in the clear. For 16 lists over a year [that is](../../code/sets/absence-proof-merging/sessions.out) 3.35 MB in place of the session's 0.13 MB. With the private reads of the last epochs it is 5.2–7.1 MB against 2.0–3.9 MB, so the service saves 0.2% of the whole.

A wallet that stays online opens no session and saves nothing, unless it uses a window. Either way, someone must keep an archive of the old epoch trees.

## 7. Lean, models and related work

### What Lean checks

[The Lean development](../../lean/sets/absence-proof-merging/) proves Lemma 1 (`child_srv`) and Theorem 1 for the steps' relations (`Der.tr`, `Val.sem`). For Theorem 2 it proves that lists can be served, merged and bound, in caches with one page in use (`serv_live`, `merge_live`, `bind_live`), and that the promise of part (b) exists, without the count (`any_live`). A year-long chain with symbolic hashes meets the hypotheses of Theorem 1, spends four served notes and refuses a spent one (`served_free`). Dropping any of eight tests of Join and Derive lets a false fact through (`dropped_false`).

Three more theorems carry Theorem 1 to the ledger's safety, trusting compiled code for a test of the circuit files. We use them under the conditions listed after Theorem 1, among them a test network's hash constant, which the test fixes. One starts from satisfying assignments, and extracts the inner tables from an ideal cipher's log, except with an explicit probability (`ends_N`), which holds for the ideal cipher and not for the real BLAKE3. Two start from the bytes of blocks (`rec_all`, `rec_chainP`), with a test version of the transparent pool at constant issuance, and assume the conditions on hash logs from Section 9 of [the end-to-end analysis](../systems/recursive-design-end-to-end.md), with our inner proof in place of the backward chain's. For these circuits, the two theorems' hypotheses on extraction, and those of `ends_N` on assignments, have no instance in Lean.

[Our circuits](../../code/sets/absence-proof-merging/) pass the test. Lean's validator, as compiled code, [accepts a chain](../../code/sets/absence-proof-merging/chain.out) of 12,816 blocks with real proofs, in which a payment rests on lists that were served, extended, merged and bound. Only seven of the blocks carry payments. [There are two lists](../../code/shared/recursive-proof/ledger/src/scenario.rs), of two values each, made and bound in two Serve steps, one Derive and four Joins. The verifier [refuses](../../code/sets/absence-proof-merging/faults.out) all of 30 false steps.

### Symbolic models

Two [symbolic models](../../code/sets/absence-proof-merging/) search for false facts under the step relations, on small terms and short chains. They find none with every check in place. For most of the checks, dropping that one alone lets a false fact through.

### Related work

The roles of wallet and service come from Tachyon's documentation and from [Bowe and Miers](https://eprint.iacr.org/2025/2031), who propose evolving nullifiers and call the outsourced work *oblivious synchronization*. They ask that a service cannot link a client to any transaction that reaches the ledger, a goal that our session rules miss (Section 5). [O'Grady, Meier and Policharla](https://eprint.iacr.org/2026/1987) credit proofs of absence under each past epoch's root to design notes for [Miden](https://polygon.technology/blog/polygon-miden-state-model) and [Aztec](https://forum.aztec.network/t/global-state-epochs/2704). The Aztec note also considers chaining the roots by a hash.

Proofs that carry implications are familiar from zkVMs, as conditional receipts. Merging proofs in a tree goes back to [Valiant](https://doi.org/10.1007/978-3-540-78524-8_1) (TCC 2008). [Bitansky, Canetti, Chiesa and Tromer](https://eprint.iacr.org/2012/095) extend it to proof-carrying data, and [Bonneau, Meckler, Rao and Shapiro](https://eprint.iacr.org/2020/352) use it to prove a blockchain's history in parallel.

Anonymous blocklisting also needs proofs of absence from a growing list. [Rosenberg, Maller and Miers](https://eprint.iacr.org/2021/1577) aggregate such proofs over one hidden identity, and [Kim et al.](https://eprint.iacr.org/2025/767) keep a single proof up to date. [Soóki-Tóth, Glasz, Kavousi and Seres](https://eprint.iacr.org/2026/832) let a client privately delegate the updates of its accumulator proofs. For payments, the mutator sets of [Szepieniec and Værge](https://eprint.iacr.org/2023/1208) have users maintain their own proofs, and in the system of O'Grady, Meier and Policharla users keep their own nullifiers.

## Appendix A. Starting the lists late

A dropped payment leaks because the same nullifier appears in a version and then in a list. But a host knows when it was last active. If it last acted at index 10, its versions show nothing later than $`\mathrm{nf}_{11}`$. So it can sync locally through epoch 11 and start the lists at epoch 12. The service then sees only nullifiers from while the wallet was offline, which no version has shown or will show. This optional rule changes no circuit, consensus rule or signing device.

**Late-start rule.** The host keeps an index $e_0$. It is the highest index of any finished sync, saved roster, or version or proving job that has left the host. It starts at the tip's index plus 1, is saved before the act that raises it, and never falls. The base's index $z$ is saved apart from the base. Take $\tau$ at the chain's final tip, freshly read. Put $s=\max(e_0+2,z,W)$, and change Section 4 as follows.

1. Open a session only if no roster is kept, no loan is outstanding (see below) and $\tau\ge s+6$. The roster covers epochs $s$ to $\tau-1$, from the first anchor of index $s$.
2. Read the absence paths below $s$ before making the roster. Save the roster and the new $e_0$ atomically, before anything leaves the host.
3. Sync locally below $s$ and from $\tau$ on, for the padded number of lists, with or without notes. The grid $G$ falls from 98 to 56, to stay within the 65 lifts of one Own step.
4. Send no version whose index is below $z$ or below a roster's $\tau$. If the host's view of the chain is lower than that, wait.
5. A replay repeats only the saved range.
6. If the files are intact but there is no base (at first use, or after an upgrade, a rescan or a failed check), rebuild it by local sync up to $\min(s,\tau)$. Open a session from the oldest birth, with its leak, only if the files are lost or the user asks.

A *loan* gives a payment's witness to an outside prover, who can then make versions of it (Section 6 of [the recursive wallet](../wallets/stateful-light-wallet.md)). Lending a payment that has an expiry raises $e_0$ to that expiry. An outstanding loan forces local sync. A loan with no expiry does so until the end of a sync that finds it finally mined or displaced, and $e_0$ is then raised to at least that sync's index plus 1. How loans should behave under forks is open.

**Lemma 2 (late start, in sketch).** Take the hypotheses of Theorem 3, except that a read server may misreport which notes were spent or received, while still serving true absence paths. Let there be one host, which keeps its files and is never copied or rolled back. Let it lend nothing, use no relay, open no window and open no session from the oldest birth. Then the requests reveal only their times, $(s,\tau)$, the padded number of notes, verdicts, replays of whole rosters, and waits. No listed value occurs in any version, whether dropped, live or mined.

*Proof sketch.* The value $`\mathrm{nf}_f`$ occurs only in versions of index $f-1$ or $f$, and only this host proves. Versions sent earlier, even before the rule's first use, have index at most $e_0$, so they show only epochs below $s$. Versions sent later have index at least $\tau$. A roster is kept until $z$ passes it, and $s\ge z$, so ranges are disjoint and names are fresh. Every move depends only on the tips, $e_0$, $z$, the number of lists and the verdict, so the simulator of Theorem 3 applies.

The wallet's own spends lie in epochs below $s$, whose paths it reads first. So a read server that hides a spend changes neither the lists nor their number. One that hides a received note changes only their number. ∎

A read server that lies is on the attacker's side. So the error gains a term for the privacy of each read, and the lemma leaves out the pattern of reads (Section 5). The padded number counts the notes that the wallet was told about. So a server that hides chosen entries, and watches whether that number crosses a power of two, has a test of whether they were the wallet's. This is a case of [selective failure](pruned-epoch-nonspend.md#5-private-reads).

Circuits and picks are untouched, so Theorems 1 and 2 still hold. [The theorem on paying once](../wallets/paying-once.md) is about a host that keeps all its files and follows that page's rules, on a ledger with its signed floor. The late start only makes such a host wait, so it keeps that guarantee. The theorem does not cover the losses after which our toy model pays twice (Section 4).

The rule has one new leak, since $s$ dates the last sync. It does not protect clones, rollbacks, restores, shared accounts or windows, and its clauses for loans have no proof. Picks still wait behind gaps, and a prover that holds one note's key can still find its roster.

The drawback is more local sync. [We compute](../../code/sets/absence-proof-merging/costs.py) it for 12 notes after a year offline, assuming the conditions of Appendix B. The step counts include the two taken by the payment.

| | Session rules | Late start |
| --- | --- | --- |
| Traffic for absence data | 2.0–3.9 MB | 5.7–9.4 MB |
| Wallet's steps to the first payment | 6 | 8 |
| Wallet's steps for all notes | 8 | 14 |
| Shortest time offline that uses a service | 6 epochs | 9 epochs |
| Replacing a lost base, as at every upgrade | 0.1–0.7 MB, for notes of 1 to 10 years | 0.19 GB for each year of the oldest note's age |

The first column takes the base to be exactly 103 epochs old. With the longer lists of an older base (Section 6), its 6 and 8 steps [become](../../code/sets/absence-proof-merging/sessions.out) 7 and 10, or 8 and 12 if the range is split. The start $s$ is off the grid, so a session shares fewer public lifts, and each one made for it alone costs the service two more steps.

## Appendix B. The service in a wallet's whole budget

Here we estimate what the service is worth to the *channel wallet*, the recursive design's stateful wallet, at ten payments per second. (Its stateless wallet scans the chain and uses no service.) [Our script](../../code/sets/absence-proof-merging/costs.py) prices private reads by [the cost model of that wallet](../../code/wallets/file-keeping-wallet/channel_wallet_reads.py), which also gives [its daily reads](../systems/daily-reads.md). Paths are read in batches of eight. Reading one epoch's absence paths privately costs 1.9 MB for 12 notes, or 191 MB per year, and 1.4 MB for up to eight notes, or 148 MB per year.

| Absence data | Session rules | Local sync, private | Local sync, in the clear |
| --- | --- | --- | --- |
| A year offline, 12 notes | 2.0–3.9 MB | 191 MB | 2.5 MB |
| Two ten-year-old notes, restored from the seed | 1.9–3.3 MB | 1.5 GB | 4 MB |

After a year offline, the session itself is only 0.13 MB of the 2.0–3.9 MB, and the rest is the private reading of the last one or two epochs.

**Catching up.** Absence data is a small part of what a returning wallet reads. After a year it also needs 0.63 GB of headers, 0.11 GB to learn which notes are spent, 0.22 GB of memos, and 0.99 GB of other lists and paths. The total is 2.15 GB with local sync and 1.96 GB with a service, so the service saves about 9% of the whole against private reads.

**Restoring.** To recover from its seed, this wallet reads *posts*, encrypted copies of its state that it has put on chain. It must read back through everyone's posts until it finds its own latest. With a post in one payment out of 30, that is 43 GB for each year, or 1.7 GB if its latest is four epochs old. On a ten-year chain it also rereads 8 GB: 6.3 GB of headers, 0.80 GB for spends and 0.85 GB of paths. A wallet that has been dormant for all ten years reads 430 GB of posts, beside about 20 GB for catching up.
