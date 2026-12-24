# Supplement: memos bound to their payment, and hash calls counted by tag

This page continues [the quantum reductions for a shielded ledger](quantum-ledger-reductions.md), which we call the main page. Its three sections can be read separately.

- **S17.** In our ledger, someone who has been shown a note can attach its encrypted memo to a payment of their own. Deriving the note's randomness from a seed inside the memo stops most such copies, at no cost in bytes or constraints. We sketch the proof.
- **S18.** If the hash is ideal, a reduction need be charged only for calls of the hash, and only for the use that it is aimed at. This makes room for $2^{64}$ honest approvals of payments. For a random function that the signature scheme and the KEM do not call, the bound on inflation for set W still stays below 1/2 up to $2^{63.3}$ queries, with $2^{38}$ transactions and leaving out wallets' scans.
- **S19.** When a sponge is replaced by a random function, the loss need be paid only once for a whole chain of collapsing games.

Notation, and results cited without a source, are those of the main page. The other S sections are in the supplements on [the clock](quantum-ledger-reductions-segments.md) (S1–S3, S6–S9), [options](quantum-ledger-reductions-options.md) (S4, S5, S10–S12) and [set W](quantum-ledger-reductions-set.md) (S13–S16, S20 and S21, with Theorems E and K1–K4). Theorems A, B and C are [the flat ledger's theorems](../systems/flat-ledger-theorems.md). Theorems B1 and B2, Proposition V and Lemma P2 are in [the page on privacy](quantum-ledger-privacy.md).

## The setting

The flat ledger has no recursion. A payment is a transaction with a *wallet proof*, of which only a few digests stay on chain, and a *block proof* vouches for the rest. Challenges come from random oracles $G$ and $G'$. Circuits compute one fixed hash $h$, whose uses are separated by *tags*: $h^{\mathsf{t}}(y,y';j)$ is the call with tag $\mathsf{t}$ on two 64-byte words and a number $j$.

The main page proves two variants safe against quantum attackers. One adds *pins*, which are statistically binding commitments. The other encrypts part of each witness under a key $ke$ that the sender never publishes, and that the reduction finds by a Grover search. *Set W* is the second variant with concrete parameters, and Theorem E is its bound. Part (a) covers inflation, double spends and altered payments. Part (b) adds theft, lost outputs and frozen notes, with a term $\varepsilon_u$ that depends on the signature scheme and the KEM.

These bounds contain the success of explicit programs compiled from the attacker. $\mathrm{Col}(f)$ is the probability that a *finder* outputs a collision of $f$. $\mathrm{Clp}(f)$ is the gap in the collapsing game, where a first stage hands over a superposition of preimages and a second stage must tell whether it was measured.

To get figures, we put in values for an ideal hash (Sections S3 and S20). Take $j$ output bits and stages of $t_1$ and $t_2$ calls, with $t=t_1+t_2$. Hash bound Y is our bound for a random function (Lemma Y), of order $(t_1^3+t_2^2)2^{-j}$, and M is its counterpart for a sponge on an ideal permutation. [Unruh](https://eprint.iacr.org/2015/361) (Lemmas 32 and 33) bounds the gap against a random function by $1251\,t^32^{-j}$. Hash bound R is $t^{1.5}2^{-j/2}$, a cautious value, which that bound implies whenever $t^32^{-j}\le 2^{-20.6}$.

## S17. Memos bound to their payment

### The replay

An address is a pair $(pk,ek)$, where $ek$ is a KEM key whose secret half is the viewing key $dk$. A payment is laid out as a *plan*, with an identifier $a$, which the user's signing device approves. Its output $j$, of value $v$, is the note commitment

```math
cm=[h^{\mathsf{cm}}(ow,a\Vert j\Vert pid;v)]_{\omega},\qquad ow=h^{\mathsf{ow}}(rcm,pk).
```

Here $rcm$ is random, $pid$ identifies the ledger, and $`[\cdot]_{\omega}`$ keeps $\omega$ bytes. Output 0 is change. For each other output the memo holds an *entry* $\mathrm{Enc}(ek;v,rcm,\text{text})$. The payee's wallet tries to decrypt every entry, and credits the note if it can recompute $cm$.

Nothing in an entry says which payment it belongs to. Suppose that Alice pays Bob five coins with the text "for invoice 17", and hires Mallory to make the proof. Mallory sees $ow$ in the witness, pays five more coins to it, and pastes in Alice's entry without being able to read it. Bob's wallet credits a second note with Alice's text. Anyone who is told the note can do the same. This is line 7 of the flat ledger's seven lines of leak. By copying the entry of one of Alice's inputs, Mallory can also plant a note on Alice and see when it is spent, which is part of line 4.

### The repair

We put a 32-byte seed $ns$ in the entry, which becomes $\mathrm{Enc}(ek;v,ns,\text{text})$, and derive the randomness from the seed and the note's position:

```math
rcm_j=[h^{\mathsf{ch}}(ns\Vert a,\,h^{\mathsf{en}}(ek);\,j)]_{32}\qquad(j>0).
```

Mallory may still learn $rcm_j$, but without $dk$ does not learn $ns$. In a payment with another $a$, the copied entry leads Bob's wallet to an $rcm$ that Mallory cannot predict, so Mallory cannot supply a matching commitment.

The effect is like that of the labels that [Shoup](https://eprint.iacr.org/2001/112) binds to a ciphertext. Orchard also derives commitment randomness from a note's seed, together with the nullifier of a spent note, and [Jivanyan and Feickert's](https://eprint.iacr.org/2021/1173) Lelantus Spark derives its masks from an encrypted nonce. Our rules are these.

- The seed $ns_j$ is drawn from the plan's key $ck_0$, as $rcm_j$ was.
- The device's routine Approve derives $rcm_j$ itself, from the request's $ns$ and the same bytes of $ek$ that it tests, encrypts to and displays. That takes 10 hash calls for the 1,184-byte key of ML-KEM-768. The payee's routine Scan uses its own $ek$.
- Telling someone a note (Tell) and handing a plan to a prover (Job) omit $ns$. Disclosing a viewing key (View) also gives $ek$.
- The change note's $rcm_0$ remains a call under the tag ch, with the number 0. The new rule is named in $pid$.

There is no circularity, since $a$ depends on no $rcm_j$ with $j>0$. Nor does $rcm_j$ depend on the anchor or the fee, so both can still change after approval. No size, constraint or validator rule changes, on the flat ledger or either variant, and set W includes the repair.

Theorems A, A1, A2, K3 and E, and the flat ledger's claim Restore, hold under the same hypotheses as before. Of their events only a lost output involves entries, and unless decryption fails, Scan repeats the device's calls.

### Two kinds of copy remain

*Twins.* A copy still works if it keeps $a$ and $j$. The identifier $a$ covers a plan's inputs and change, but not its other outputs. If the plan spends notes, altering those outputs takes a new approval. But a *deposit* spends only transparent coins. Its prover, together with whoever signs for those coins, can make a *twin*: another transaction with the same $a$, which keeps some outputs and replaces others. The kept ones are credited with their texts. A chain can hold the deposit or its twin, but not both.

*Copies of change.* Change has no entry of its own. The wallet derives $rcm_0$ from the first entry, and reads the value from 7 bytes under a pad $h^{\mathsf{pd}}(ok,a)$, where $ok$ is a secret of the account. A prover who copies that entry and $ow_0$ into another payment gets a note credited if they guess the new pad. That happens with probability $2^{-56}$ per transaction, and with 9 more bytes Theorem B3(b) bounds it by $2^{-77}$.

### Privacy

Theorem B says that an environment $\mathcal{Z}$ cannot tell the ledger from an ideal functionality $\mathcal{F}$ with a simulator Sim, which sees only a leak $L$. Each secret is marked from the start as *open*, if it may be disclosed, or *closed*. A plan that goes to a prover is open. Sim reports each posted transaction as (a) released by an honest wallet, (b) another version of an open plan, with its transaction id $m$, or (c) foreign. The proof halts at certain bad events, chiefly a *stray* transaction, which amounts to a forgery. We amend that game as follows, in the terms of Section 5 of the flat ledger's theorems and Section 3 of the page on privacy.

**Marks.** An honest plan's $ns$ is closed exactly when it pays an honest address whose $dk$ is closed. The value derived from it then has the mark of $rcm_j$ at its own $(a,j)$, and is closed at every other pair. All other seeds and derived values are open.

**Addresses.** The user's intent may name an honest payee by account and address number, and the wallet fills in the address unseen. This models a safe channel for addresses. The key $ck_0$ and the plan's symbol in $L$ depend on the filled intent. An address that $L$ has shown is *payable* if its $dk$ is open or if the move Show gave it out.

**Twins** are a new kind (t). A twin has the $a$, but not the $m$, of an open plan that is in $L$ when the block is posted. It is stray unless the plan has no real input, and the twin has the plan's size $n$, its transparent input $id\ne 0$, $\mathrm{fee}\le cap$, an anchor $`l\le l_{\mathrm{max}}`$ and the plan's change commitment. $\mathcal{F}$ tests all of these but the last. The rule that names a stray transaction's first fault looks for this one after the shown values.

**Credits.** Besides the outputs of kinds (a) and (b) to honest addresses, $\mathcal{F}$ credits only the following.

- (i) Outputs to payable addresses, with the note and text that Sim supplies.
- (ii) In a twin, the outputs that Sim reports as kept, as in kind (b). The plan stays unmined.
- (iii) In kind (c), at $j=0$, an open $ow_0$ (with pins, $rv_0$) at any value.

$\mathcal{F}$ records a note as a tuple (address, $rcm,v,a,j$). It refuses a tuple already credited on the chain, a $cm$ first credited with another tuple, and a second transaction of kind (a), (b) or (t) for one plan on one chain. Fillers, the empty outputs that pad a plan, count as tuples here if they are in kinds (a) or (b) or are kept by a twin. The field $a$ is compared as the transaction's string, and the first tuple is kept.

**Halts.** The game also halts for a *meet* when the open $ow$ of one of Scan's trials equals that of another symbol. Here a string counts as its symbol if $L$ held that note when the block was posted. A credit by decryption, on an entry that no honest plan made for that address, is now *blind* if the address was not yet payable when the block was posted. An intent is blind too if $\mathcal{Z}$ itself wrote in it an honest address that is not yet payable. The halt Collision, the event Clear and the collision terms $W'$ and $`\mathrm{Col}_{254}`$ now cover the tag ch.

So a closed text is credited only at its own note. And apart from twins and copies of change, an outsider can pay only a payable address. For this second point, $ek$ must be hard to guess. Let $\mathsf{pm}$ be the largest probability that the KEM's key generation gives to any one $ek$. This is the min-entropy condition of [Duman et al.](https://eprint.iacr.org/2021/1351), Section 3. They take the 32-byte seed in a key of Kyber, now ML-KEM, to be uniform, and then $\mathsf{pm}\le 2^{-256}$.

A *draw* is a key generation, the call $h^{\mathsf{en}}(ek)$ and one trial, and takes time at most $t_g$, whatever the randomness. (For ML-KEM, we take its sampling loops with the cap that FIPS 203 allows, as part of the scheme.) The total time $T$ now charges $t_g$ for each trial, so there are at most $T/t_g$ of them. As in Theorem A, $`W^{*}`$ and $W'$ are work factors for collisions on $\omega$ bytes and on 254 bits.

**Theorem B3 (privacy with bound memos; sketch).** Take this memo and this game, with no upgrade that changes the timing, tree depths or block capacity.

(a) Theorem B, its Corollary, Theorem B1, Proposition V and Theorem B2(a) hold with $`2T/W^{*}+2T/W'+2T\,\mathsf{pm}`$ added to $\varepsilon$. Theorem B2(b) and (c) hold with $`2t_gT/t_0^2+4\,\mathrm{Col}'+2T\,\mathsf{pm}`$ added. Here $t_0$ is a free parameter, which need not equal the $t_0$ in B2's term $\mathsf{bld}$, and $\mathrm{Col}'$ is the success of a finder of time $T'+t_0$ for collisions on $\omega$ bytes, or on 32 bytes under ch. If the game has "shown" in place of "payable", nothing is added.

(b) Let $N_p$ bound the transactions posted on all forks. We can remove case (iii) from $\mathcal{F}$, and the change address from what an open plan adds to $L$, for $`N_p2^{-56}+4T/W^{*}`$ more. In Theorem B2(b) and (c) the last term is $`4\,\mathrm{Col}'`$, with $t_0\ge 2^{29}t_g$. The first is $2^{-18}$ at $2^{38}$ transactions, but only its work limits how many $\mathcal{Z}$ posts. With the 9 more bytes above, $N_p2^{-77}$ replaces both terms.

*Proof sketch.* We follow the five hops of Theorem B. Hops (1) and (2), which make derived values uniform and replace closed entries by samples, are the same with $ns$ for $rcm$. A closed $ns$ is then used only as a prefix of $h$, so it joins $ok$ and $ke$ in the first layer of PRF keys. That adds $4C_k$ keys, with $C_k$ as in Theorem B1. An entry copied to another $(a,j)$ now gets a fresh uniform $rcm$, so its $cm$ is one of the hidden values called *terms*, and a copy that shows this $cm$ is stray.

*The last game is the ideal one.* For an open output, Sim draws $ns$, the entry and $a$, and records the derived $rcm$. It decrypts under payable keys. A sampled entry is unseen until it is in $L$. So until a halt it credits a note only at its own $(a,j)$, in kind (a), (b) or (t), and exactly when the commitment there is the plan's. A twin keeps the change exactly when it keeps the 7 bytes and the hash $\eta$ of the first entry.

The refusals match too. One tuple has one $cm$, whose repeat is stray, and the transparent pool accepts each $id$ once. One $cm$ has one tuple, fillers included: a closed $ow$ gives a term, and two open ones agree unless the game halts for a collision or a meet. A meet needs repeated randomness, a collision or, with pins, the event Seed.

*Stray twins.* As in step (ii) of Theorem A, or case (iv) of Lemma P2, a twin's witness has the plan's commitment $B$, and so meets the conditions on $n$, $id$, fee, anchor and change. If the plan had a real input, the twin would show a term under another $m$. No further transaction needs to be extracted.

*Blind credits.* Nothing that is shown depends on the randomness that generated the key $ek$ in question. So we redraw it until the credit recurs, as in Section S8 of [the flat ledger's supplement](../systems/flat-ledger-theorems-details.md), in expected time $2T$. Either $ek$ repeats, or two calls under en, ch, ow or cm collide (with pins, by their binding). Repeats cost $`T\,\mathsf{pm}`$, and so do blind intents. Against a quantum environment we pay outright for the trials that succeed with probability below $2t_g^2/t_0^2$, and redraw the others by Lemma 11(a).

For (b), recall that no move of the game discloses $ok$, which is closed in every honest account: View gives only $dk$ and $ek$, and an account whose view root is disclosed is corrupt. Until a halt, a transaction of kind (c) has the $a$ of no plan that is in $L$ when its block is posted: for a closed plan it would be stray, and for an open one stray or of kind (b) or (t). So after hop (4) its pad $h^{\mathsf{pd}}(ok,a)$ is uniform, and $\mathcal{Z}$ has learned of it only that earlier trials under this $a$ failed. Later scans repeat the same trial. On all three ledgers the trial reads the value from the 7 bytes and this pad, and recomputes $cm$ from it; with pins it does so through $vx_0$. So different pads give different calls under cm. Follow the path on which every trial fails. It fixes the pads that fit each posted commitment, so a trial with one fitting pad succeeds with probability at most $N_p2^{-56}$ in all. If several fit, two calls collide. Classically, redraw the pad until the trial succeeds again, which takes one expected try for each trial and gives another pad at least half the time. Otherwise search for another fitting pad by Lemma 11(a). With a pad of 16 bytes, at most $2^{51}$ of the $2^{128}$ pads give a value in range, and no finder is needed. Sim needed the change address only to report credits under (iii). An open $ow_0$ under a closed $rcm_0$ is drawn without it, an open $rcm_0$ puts the note in $L$ as before, and $\mathcal{F}$ fills in the address in kinds (a), (b) and (t). ∎

When $dk$ is closed and the payer is honest, the theorem removes line 7 and the uses of copied entries in line 4, apart from twins and copies of change. It gains nothing if viewing keys are disclosed, or if $\mathcal{Z}$ runs the payer (*Locality*, in Section 2 of the page on privacy). Anyone who learns $ns$, together with the value and the address $(pk,ek)$, can replay the entry again.

Six of the seven lines remain, and pins add two. These are the consequences that we know of; $L$ and Sim's powers alone define the leak. Twins and copies of change count in line 4, which says what a prover learns. A prover still sees the account, the signed data, the approval before its release, and the address secrets $nk$ and $bl$. If its job is never mined, it can recognize a later spend of those inputs and read the approval. It can do so for other notes too, with the help of a payer, a told party or a viewer, or if it can obtain the address.

Two models test the argument. In [a symbolic model](../../code/quantum-proofs/quantum-ledger-privacy/models/symbolic/memos.sh), the real ledger and $\mathcal{F}$ agree on all of 900 random scripts, while with the flat ledger's plain memo they differ on 52 of 450. In [a small executable ledger](../../code/quantum-proofs/quantum-ledger-reductions-memos/models/memo-ledger/ledger.py), three replays of an entry are credited with the plain memo and not with the seeded one, and a twin is credited with both.

## S18. Counting hash calls by tag

Our reductions rerun the whole history of the ledger many times, honest parties included, and Section 8 counts all of that time as calls of $h$. A collision bound is cubic in the number of calls, so honest work is expensive. Beside $2^{60}$ queries by the attacker, bound R leaves room for about $2^{70}$ other steps. That is far too little for the $2^{64}$ approvals that a signature key allows, at some $2^{17}$ steps each.

Yet most of this work is beside the point. The values of a random function under one tag are independent of its values under the others. So a finder aimed at note commitments should pay only for calls with the tag cm, and even an approval with 16 inputs makes only 32 of those. Lemmas S18.1 and S18.2 justify counting in this way. They improve the ideal values, and change nothing for a fixed $h$.

### A circuit with few queries

The obstacle is that the attacker decides when honest parties run, and the reduction runs everything in superposition, even on states that no real run reaches. Almost any step may be a call under cm on some branch, while a query bound needs a circuit with a small, fixed number of queries. We get one by letting each branch run ahead to its next relevant call and wait there, so that one query serves all branches.

A *part* $\mathsf{t}$ is the set of inputs of $h$ with one tag and with certain bits of the number fixed: the round of a digest, the height of a node, or 0 or 1 under the tag st. Each tag has one such rule, so parts are disjoint. A *gate* is a call of $h$ in the run. Each gate has a *kind*, which is a part, *free* or *idle*. Like a flag of Section 2, the kind is held in a register in which the gate and all later steps are diagonal. If the kind is a part, it fixes those bits of the input, and the data may still be in superposition.

A gate is *live* if it is among the first $`q_{\mathsf{t}}`$ gates of kind $\mathsf{t}$, or among the first $q$ free ones, and otherwise it idles. These caps must leave the distribution of the real run's output unchanged, so we ask the following.

- A gate is assigned a part only if the run is already diagonal in that part. All other calls are free, whoever makes them, and there are at most $q$ of them with certainty. The same $q$ bounds the superposed queries to each oracle, and the queries at seeds.
- Each $`q_{\mathsf{t}}`$ is computed from the protocol's formats, and never by dividing up a total. A kind also names the party that makes the call, and the $`q_{\mathsf{t}}`$ add over parties.
- The game's parties keep within their maxima with certainty, and never halt. They are the devices, the validator, the owner's Scan of the one transaction that Lost concerns, and the host and provers that serve the one payment of Frz. So the calls of Approve, and of Addr, which displays an address, are capped as $q$ is, and the payment of Frz is allowed all its nonces and all its tries for dummy inputs. As in the proof of Theorem A1, each of at most 16 dummies needs at most one try more than there are nullifiers in two epoch trees, which hold fewer than $2^{31}$, and a try takes two calls. With at most $2^{31}$ nonces in each round, that is under $2^{37}$ calls, once in the run. It moves no figure, and we leave it out of the table below.
- The attacker plays all other hosts, provers and wallets, and may halt them. Their caps bound its resources, as $q$ does.
- A classical call whose input has already been asked classically is answered from a dictionary, and its gate is idle.

Grinding shows what these rules mean. A round with $b$ grinding bits takes $2^b$ tries on average, and up to $2^{b+11}$. Let $N$ bound the proofs that are made, mined or not. We cap the tries of that round at $(1+2^{-10})N2^b$ over the whole run, and the provers that the attacker plays halt there. This costs hosts that keep their key $hk$ secret almost nothing. Up to the terms for guessing a key and for repeated digests, nobody else has asked the points that they try, so each try succeeds independently with probability $2^{-b}$. By Chernoff's bound they reach the cap with probability at most $\exp(-2^{-22}N)$. An attacker who knows $hk$ can look for payments that are slow to prove, but must then fit their tries within its caps. The tries on block proofs are capped in the same way.

For a set $\mathcal{T}$ of parts, put $`t_{\mathcal{T}}=q+\sum_{\mathsf{t}\in\mathcal{T}}q_{\mathsf{t}}`$.

**Lemma S18.1 (compiling by tag).** Let a starting time be held in a register outside the parties' space $\mathsf{A}$. The rest of the run and its inverse are, on all states, circuits with $`t_{\mathcal{T}}`$ queries to $h$ on $\mathcal{T}$.

*Proof.* Call step $t$ *due* if it is a live gate that is free or has its kind in $\mathcal{T}$. This is a function of the kinds up to $t$, and it holds for at most $`t_{\mathcal{T}}`$ steps. Let $`\mathsf{r}_0`$ hold the starting time. For $`1\le k\le t_{\mathcal{T}}+1`$, a register $`\mathsf{r}_k`$, initially 0, will record where a branch waits.

Stage $k$ walks over the steps $`t>\mathsf{r}_{k-1}`$, and then over the end of the run, which is always due. If $t$ is due, it swaps the values 0 and $t$ in $`\mathsf{r}_k`$. Otherwise it applies step $t$, provided that $`\mathsf{r}_k=0`$. So each branch advances to its next due step and no further, with no query on $\mathcal{T}$. After every stage but the last, one query serves the gate $`\mathsf{r}_k`$. It idles on inputs outside $\mathcal{T}$, where the rest of $h$ answers. At the end the kinds determine all the $`\mathsf{r}_k`$, so we can erase them. ∎

A sponge is less generous than a random function, because all tags share one permutation. We discount only calls on a first block, where we can see which input the call would complete.

**Lemma S18.2 (hash bounds by tag).** Let a collapsing game hand over only preimages in $\mathcal{T}$, or let a finder score only pairs in $\mathcal{T}$.

(a) Lemma Y and Unruh's bound hold with times that count only queries to $\mathcal{T}$, and we take R at these times too. They are $`t_{\mathcal{T}}`$ for each run, plus those of the reduction's own circuits, whose tags are hard-wired.

(b) Take Theorem M of [the collapsing bound for sponges](sponge-collapsing-bound.md), in its letters, so that $p$ and $p_c$ are the probabilities of hitting a given digest and a given inner state. The gates are now the calls of the permutation, which form one part, and $t$, $u$ and $\nu$ count them all. Call a forward call *harmless* if it is on a first block that is not itself an input in $\mathcal{T}$. Let $t'$ count the calls of a finder or first stage, less its harmless calls at fixed times. Then

```math
a,\ a_1\le 1.16\big((t'+1)^{1.5}\sqrt{p}+(t+1)^{1.5}\sqrt{p_c}\big).
```

If $p_c\le p$ and all inputs in $\mathcal{T}$ have one block, the term in $p_c$ drops, and $u$ may omit those calls too.

(c) Harmless gates may also come at times that are not fixed, if they have a kind of their own that fixes their direction, their inner part and the last lane of their block, which holds the tag. Then $t$ is multiplied by $t'+2$, with $t'$ taken for a single run.

*Proof.* (a) The truncation of $h$ on $\mathcal{T}$ is independent of the rest of $h$. Fix the rest, apply either bound to the circuits of Lemma S18.1, and average.

(b) In the proof of Theorem M, compare truncations and define types only on paths that spell inputs in $\mathcal{T}$. Outside the event Bad, the edge made by a harmless call ends a single path, which is outside $\mathcal{T}$. Under $O'$, only the other calls fill the other rows. Now use Lemma 5 and Theorem M(c) of that page.

(c) Compile by Lemma S18.1 twice: first on all gates, copying their kinds, and then on the gates that are not harmless. ∎

[The code folder](../../code/quantum-proofs/quantum-ledger-reductions-memos/) tests both lemmas on small instances.

### What each program is charged

Theorem E has several programs. The *entry games* of Lemma 7 are aimed at a proof's message digests, and Fill at its Merkle tree. Find and Find′ turn a witness into a collision. With the key searched (Theorem K1), Find also searches for a second key with the same hash as the witness's. Three more finders, for the cases X1 and X2 of Lemma 17 and for two keys, run the key search and make up the term Lev.

The table gives the honest calls that we allow each program, for the largest wallet proofs, which cover $K=1{,}022$ past epochs. A round has $b$ grinding bits, and a proof opens $\ell'$ of its $\ell$ columns. For each transaction we allow two passes of the relation and of Approve, and eight of Check and Tie. [A count from set W's formats](../../code/quantum-proofs/quantum-ledger-reductions-memos/readings/tag_counts.py) comes in under every entry.

| Program | Parts | Per transaction, 2 inputs | Per approval, 16 inputs |
| --- | --- | --- | --- |
| Entry game $(i,j)$ | the digest of round $i-j+1$ | $(1+2^{-10})2^b+8$ | 0 |
| Fill | columns; nodes of height $k$ | $\ell+8\ell'$; $\ell/2^k+8\ell'$ | 0 |
| Find′, X2 and, with pins, Find, on $\omega$ bytes | cm | $2^7$ | 32 |
| Find, Find′ and X1, on 64 bytes | the calls compared in Section S7's table, columns and nodes | $2^{18.2}$ | $2^8$ |
| Two keys and, with the key searched, Find | st with number 1 | 8, and the key search | 0 |
| $`\mathrm{Col}_{254}`$ | nm, pn, tx | $2^{13}$ | 2 |
| Any program, under bound M | all blocks | $2^{22.6}$ | $2^{10.5}$, and $2^{16.9}$ for one pass of the signer |

X1 needs only the calls that Section S7's table assigns to it, other than vk (Theorem K3), and these have one block each. Lemmas 13 to 17 and Theorem K3 compare nothing else, except that with pins $`\mathrm{Col}_{8\omega}`$ counts all tags for one run. A game that draws its round or height takes the average over them, and a finder with several classes of collision takes the sum.

The reduction's own work is discounted too. The key search asks only the tag st, so under bound Y, at one unit per call, set W's term Lev [falls](../../code/quantum-proofs/quantum-ledger-reductions-memos/readings/calls_by_tag.out) from $2^{-47.5}$ to $2^{-80.6}$.

### The same count for the oracles

Section 3 names the ledger's history by oracle digests. It pays $\varepsilon_Z$ for the disturbance caused by *name queries*, which compute such digests, and charges each as if a reading looked up its place $\Gamma$ times, the maximum. But most honest queries go to places that each reading looks up at most once. The next lemma concerns the oracles, so it sharpens the theorems themselves.

**Lemma S18.3 (cells).** Give name queries flags of their own. On the final state $\varphi$, let at most $2q$ be unset, $q$ for each oracle, and let at most $y_j$ be set at places of class $j$, at each of which every reading $`\mathrm{Rd}_z`$ makes at most $\Gamma_j\le\Gamma$ lookups. The classes cover all places, including those with $\Gamma_j=0$, and idle queries count in none. Put $Q_n=2q+\sum_jy_j$. Then Lemma 3 and Theorem S hold with

```math
\varepsilon_Z=16p_0(q+q_c)\Big(2q\sqrt{\Gamma}+\sum_jy_j\sqrt{\Gamma_j}\Big)^2,
```

and Lemma 2 holds with the bound $(2Q_n+3.6Q_n^3)p_0$. In the term for guessing the seeds of $U$ accounts, the attacker's queries plus $4U$ may replace $T$.

*Proof.* Let the kind of a name query be its oracle if its flag is unset, and the class of its place if it is set. In the proof of Lemma 3, split $\varrho$ by the events "query $t$ is the $k$-th of its kind". Later steps preserve these events, and they are orthogonal for different $t$. Use Minkowski's inequality over the kinds and $k$. The proof of Lemma 1(ii) counts only the lookups at the place of the cell that is asked, so it gives $\Gamma_j$ in place of $\Gamma$ for a query of class $j$. On $\varphi$, $\sum_zX_t$ is at most the number of challenge queries whose flag is unset, or set at a point of $\mathcal{P}$, which is at most $q+q_c$. The proof of Lemma S18.1 uses only that kinds are diagonal and capped, so it also compiles queries to an oracle. Lemma 2 is about the name cells alone, which only name queries touch. With the same kinds, compile the run to $Q_n$ name queries, and repeat the proof of Lemma 2 with $Q_n$ for $2Q$. The points at seeds have a role of their own. The game expands a seed under at most four roles, and asks each once, so the run compiles to the attacker's queries and $4U$ more on these points. ∎

With the searched key, the reading at a wallet proof's point is a 1-reading that looks up nothing in block proofs (Section 6). We allow a transaction $2^5$ queries with $\Gamma_j=1$, for its type, the digests in its statement and the links of the history. Many transactions ask for the digest of one type, but a reading looks it up once, so they add to $y_j$ and not to $\Gamma_j$. For the reading Pf of block proofs, we allow $2^{22.5}$ with $\Gamma_j=1$, as in Section S3, and $2^4$ with $\Gamma_j=N_1$, for its record. A signed approval adds none.

### Figures

[We compute](../../code/quantum-proofs/quantum-ledger-reductions-memos/readings/calls_by_tag.py) part (b) of Theorem E without $\varepsilon_u$, for set W with the key searched (Theorem K1) and $N=2^{38}$ transactions. Each call counts as one unit, where Section 8 charges eight for a step. The last two rows add $2^{64}$ approvals. Under R and Y, the signer and the KEM are independent of $h$. Under M the KEM's calls count in full, and these approvals use a signer on another hash, such as SHA-2. Mining calls neither $h$ nor the oracles, and adds nothing. The figures of this section leave out wallets' scans unless we say otherwise. The three numbers are the $\log_2q$ at which the bound reaches 1/2, $2^{-10}$ and $2^{-20}$.

| Further approvals | Calls counted | Y | M | R |
| --- | --- | --- | --- | --- |
| none | all calls of $h$ | 63.7; 59.2; 54.1 | 63.7; 59.2; 54.0 | 63.7; 59.0; 50.9 |
| none | by tag | 63.7; 59.2; 54.3 | 63.7; 59.2; 54.0 | 63.7; 59.1; 53.4 |
| $2^{64}$ | all calls of $h$ | 62.7; 56.8; 49.0 | 61.6; 54.8; 46.6 | 61.3; 51.4; 38.7 |
| $2^{64}$ | by tag | 63.3; 58.2; 51.6 | 61.6; 54.8; 46.6 | 63.3; 58.2; 51.5 |

So counting calls in place of time already makes room for the approvals, and for a random function the tags recover most of what they still cost. The cap on grinding matters little. If every wallet proof made all its $2^{b+11}$ calls of $h$ in each round, the last row would keep its entries for Y and reach 1/2 at 61.6 on M and 63.1 on R.

In [set W's prototype](../../code/quantum-proofs/quantum-ledger-reductions-set/toy-build/) the signer is SLH-DSA on SHAKE, and $h$ is TurboSHAKE256 ([Bertoni et al.](https://eprint.iacr.org/2023/342)), which shares 12 of SHAKE's 24 Keccak rounds. So under M we count that signer's calls in full. Parts (a) and (b) then reach 1/2 at $2^{62.1}$ and $2^{56.0}$ queries. Neither falls below $2^{-10.9}$ at any $q$, because $`\mathrm{Col}_{254}`$ counts the $2^{80.9}$ blocks of the approvals. If $h$ were SHAKE256 itself, at the price of larger proofs, the two would be sponges on one permutation. Most of the signer's inputs have one block, so Lemma S18.2(c) would leave $2^{11.2}$ calls per approval in the games on one-block inputs, and give $2^{62.2}$ and $2^{61.1}$.

Scans become affordable in the same way. With $2^{30}$ scanning addresses added to the second row, the worst of the three bounds reaches 1/2 at $2^{62.5}$ queries.

The $2^{64}$ is a total, over all accounts, of calls of Approve with at most 16 inputs, including refused and repeated ones. It covers one key at its limit, and not every key. The figures say nothing about theft, lost outputs or freezing, since they omit $\varepsilon_u$, whose forger still runs for the whole time $T$. Nor do they cover parallel queries (Section S2), the clock (Section S1) or privacy.

The count extends to the device of Section S11, which approves with a proof, if approvals have their own parts and use of $G$, named in $pid$, and their type's digest is asked once in the whole run, so that they add no name queries. The tags ap and aw join X1. The device is one of the game's parties, so the $k$-th call that passes Approve's tests is served by the $k$-th slot, which is always live and is padded to $2^{b+11}$ grinding tries. Theorem S11.2 then puts a value on forgery. Section S11 is for six-round wallet proofs, so take the middle set at W's widths, with $2^{40}$ accounts and $2^{64}$ approvals. Let the approval proof open 152 of 2,432 columns, with 16 and 14 grinding bits. [The bound on inflation and the term of that theorem](../../code/quantum-proofs/quantum-ledger-reductions-memos/readings/device_by_tag.py) together reach 1/2 at $2^{62.9}$ queries under Y and $2^{62.6}$ under R. Under M the padding makes the sum vacuous. For the flat ledger's own approval proof, with 144 of 2,304 columns and 6 and 8 bits, the figures are $2^{57.6}$, $2^{57.5}$ and, under M, $2^{56.6}$.

## S19. Paying for the capacity once per chain

Another way to get ideal values for a sponge is to replace it by a random function, using [the sponge's quantum indifferentiability](sponge-quantum-indifferentiability.md). At capacity 512, Corollary 23 of that page bounds the loss by $\Delta(t)=90t^{1.5}2^{-256}$, where $t$ counts calls of the permutation and blocks of calls of $h$. It needs capped input lengths and a start that is independent of the permutation. Corollary 24 then values a finder by Y at doubled calls plus $\Delta$, and a collapsing game by Y at doubled calls plus $2\Delta$.

Our reductions measure a chain of $\bar{\ell}$ preimages one link at a time, with a game for each. But one simulator serves every distinguisher, so we need to change worlds only at the two ends.

**Claim (once per chain).** For a sponge on one ideal permutation, the term $2\Delta$ may be paid once per chain in place of once per game. The terms of Y still add over the links, and $t_1$ includes one test of the whole chain.

*Proof.* The games of one chain share their second stage, and differ only in how many links are measured. Let their first stages all end alike. They copy all the links, test the chain by calls of $h$ as a function, measure the first $j$ links, and erase the copies. The test always passes in the real world, and a run that fails it is dropped. Let $y_j$ be the probability of accepting. Erasing a copy is exact, so a program that draws $j$ has the signed gap $`(y_{\bar{\ell}}-y_0)/\bar{\ell}`$ in both worlds. Each of $`y_{\bar{\ell}}`$ and $y_0$ moves by at most $\Delta(t_1+t_2)$ between them. In the ideal world each link is a valid game that passes on the simulator's state, and Y at doubled calls bounds its gap. ∎

So $\Delta$ has the weight $2/\bar{\ell}$ in the gap of Fill. In the signed sum of all entry games in the proof of Lemma 7, it has the weight $2N_0\sum\gamma_i$ in place of $2N_0\sum i\gamma_i$. Our figures use bound M instead. It is quadratic in the amplitudes $a$, $a_1$ and $u$, so its term for the capacity, $16.1(t+2)^32^{-512}$ in the second bound of Theorem M(b), has the order of $\Delta^2$.
