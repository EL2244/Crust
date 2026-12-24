# What the recursive and logged designs hide: proofs in the privacy game

This page continues [the privacy game for pruned shielded ledgers](privacy-game.md) and proves the results reported there. In the game, an attacker gives honest wallets instructions in pairs, the same side of every pair is run, and the attacker must guess which. We play it against two of our designs. [The recursive design](../systems/recursive-design.md) checks sums and signatures inside hash-based proofs that anyone can merge. [The logged design](../systems/logged-design.md) keeps the digests of its proofs on chain, and has a signing device that approves a payment by making a proof.

Half of a privacy proof is easy: a payment publishes hashes of secrets, and these look random. The other half is to show that nothing *fails* on one side only. Ask a wallet to spend two notes, which belong to two accounts on one side and to a single account on the other. Both designs refuse to spend from two accounts at once. So a payment appears on one side alone, and the attacker wins without looking at a hash.

Most of the leaks that we found are of this kind, and neither design passes the game as it stands. For each leak we add a *clause*, a rule that forbids the attacker that play. We then prove that under these clauses the sides are indistinguishable for a *plain wallet*, a model defined here that does without conveniences such as fee caps and default expiry dates. The *specified wallets*, on which the designs' cost figures rest, lose in many more ways, and we have no theorem for them.

There are two theorems for each design. With *opaque* memos, the memo is a public string and notes reach their payees out of band. With memos *in band*, the design's own encrypted memo delivers them.

| Design | Memos | Added clauses | Theorem |
|-|-|-|-|
| Recursive | Opaque | One owner, Ground, Age | R, in II.4 |
| Recursive | In band | Own inputs, Ground, Age, Shared keys | W, in II.5 |
| Logged | Opaque | One owner, Floor, Same anchor, Year 40, Long window | R1, in III.4 |
| Logged | In band | Those five, Shared keys, Text | R3, in III.5 |

These theorems take hashes to be random oracles, and proofs and the memo's KEM to be ideal. Those on the logged design also assume that AES is pseudorandom. All four cover a *later reader*, an efficient attacker who plays classically and may turn quantum after its last move.

Two more conditions apply. We shift the game's clock by 511 blocks, the time that the designs leave for an epoch to settle, and without this shift even the recursive design's plain wallet loses under its clauses. And only Theorem W keeps all the safety checks of the signing device. The other three switch some off, so they do not cover the specified devices. In Theorem R, for example, the device does not check that change goes to its own keys.

Lean checks simplified models of both designs against classical attackers (Part IV). For real proofs we have only sketches, on the logged design (III.7 and Part V).

## The game in brief

The full game is Appendix A of [its own page](privacy-game.md). A challenger draws a bit $b$ and runs one chain $L$. The attacker $A$ outputs a guess $b'$, and its advantage is $\vert 2\Pr[b'=b]-1\vert$. For each side $d$ the challenger keeps a *book* $K_d$, which says who would own which notes had that side been run. We write a pair as $x$ / $y$, with side 0 first.

A payment $u$ has a payer and $n$ *slots*. A slot is an input, a *sealed* output to an honest address, or an *open* output, whose opening $A$ receives. Its public data are the fee $f$, the balance $v$ that leaves the shielded pool, a height $r$, a memo, and a string *info* for the transparent pool (Zcash's public coins). What is left over, the *rest*, returns to the payer. The payment is proved against an *anchor*, the state of the chain at height $r$. That height lies in the *epoch* $\mathrm{ep}(r)=\lfloor r/E\rfloor$, with $E=4096$, and a note has a different nullifier in each epoch.

| Move | What $A$ gets |
|-|-|
| Addr | A new address |
| Pay, Redo | The upload of a new payment, or of an old one proved again at another $r$ or $f$. Each is a *version* of $u$ |
| Ask, Hear | A wallet's request to a *sync service*, which helps to prove a note unspent over a range $S$ of epochs, and the wallet's reaction to any answer. A request may be a *decoy*, about no note |
| Wake | Whatever a wallet sends unasked |
| Build | An honest merge, or a block, of the versions and strings that $A$ *names*. A Build of kind *none* returns only the openings of open slots, and fails only if a version has no upload |
| Give | Whether a wallet accepts a string as a note, by its algorithm Take |
| Block | Whether $A$'s block passes the test Valid. If so it joins $L$, and the payments that the test Has finds in it *land* |

$A$ may also order Addr, Pay, Redo, Ask and Wake *unseen*, for one side at a time. The *form* of a version is $(u,\mathrm{ep}(r),f)$. A form is *shown* once $A$ has seen a version with it, or has named one in a merge or a block.

The game's own clauses say what the two sides must have in common.

- **P.** A seen query has the same type, $r$, $f$ and $S$ on both sides, and a Build names the same strings and forms (for kind none, the same payments). Each payment seen or named has the same $n$, $v$, info and memo.
- **W1, W2.** On each side, inputs are distinct, unspent and born by height $r$, and values are in range.
- **J1 to J3.** With each seen Pay, Redo or Ask and each Build, $A$ gives afresh a bijection between the two sides' slots, for every payment seen or named so far. Under it, open slots match in address and value (J1). A *showing* is a slot of a shown form of epoch $e$, with *window* $\lbrace e,e+1\rbrace$, or a seen Ask, with window $S$. Two showings whose windows meet concern the same note, decoy or output on one side exactly if they do on the other (J2). Once a payment has been shown in two epochs, inputs match inputs (J3).

Three conditions on service keep a wallet from passing by doing nothing. Everything that it sends must pass through the game, apart from reads of the chain that show no secret (S1). A funded payment must be minable and reach its payee (S2), and well-formed requests must be answered (S3).

The game has levels, which let $A$ see uploads (U), see sync requests (D), and send and receive notes (N). Our theorems are at the top level, UDN. *Switch M* puts memos in band. Finally, a loss is *marked* if it arises only because the sides of a Build differ in height, time of proving, order or the version named. Marked losses lie outside the privacy notions that the game was written to capture.

## I. The leak, late matching and later quantum queries

Each proof gives a simulator that reproduces $A$'s view from the *leak*, which is what the game's clauses allow a scheme to show. To define the leak of side $d$, shuffle the slots of each payment uniformly, so that each has a *position*. An unseen move leaks nothing. Otherwise the leak gives:

- the data that clause P matches;
- the position, address and value of each open slot;
- for each new showing, its *links*: the earlier showings, by form and position or by Ask session, that concern the same thing in a window that meets its own;
- the positions of a payment's inputs, once it has shown forms in two epochs.

A Build of a merge or a block first gets only which pairs of forms of different payments share a note in windows that meet, among the forms that it names and those already shown. This does not depend on the shuffles, and by J2 it is the same on both sides. It lets a simulator decide that a Build fails without learning any position.

We want the leak to have the same distribution on both sides, and the natural proof is to couple the two shuffles by $A$'s bijection. But $A$ may give a new bijection with every query, so there is none to fix in advance. We wait until play is over and use the last.

**Lemma (late matching).** Suppose that $A$ sees only the leak of side $d$, and that failures, blocks, landings and the results of Give are functions of the leak, of $A$'s strings and of randomness independent of $d$ and the shuffles. Suppose also that a failing query gets no link or input position. Then the leak has the same distribution for $d=0$ and $d=1$.

*Proof.* Fix the other randomness and a value of the whole leak. These fix the queries, refusals and landings. The parts of the leak that read no shuffle are equal on both sides, by P, and by J2 as checked at each Build. The shuffles of payments that are never seen or named enter no leak, so we set them aside. The game does not count a query that fails, and the last bijection given with a counted query meets J1 to J3 for all counted queries. For a payment named only in failing queries, use the bijection given with any one of them, of which only J1 matters. Composing with these bijections maps the shuffles that give this leak on side 0, one to one, onto those that give it on side 1. ∎

**Ideal proofs.** We replace each proof system by a *proof box*, a trusted party that tests a witness, grants a proof that is independent of it, and later confirms what it has granted. When the hash is a random oracle, the statements call that oracle. [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) prove that the random-oracle model has no succinct arguments for general computations that call the oracle, so no general succinct proof system can realize the box in that model. Theorems R′ and R2 keep the box but avoid this obstacle, for classical attackers, by making the hash in the statements a fixed function.

**The four steps.** Call an honest hash call, and its value, *closed* while $A$ lacks one of its arguments. A closed value is *secret* while it has not been shown either, and unshown seeds and proofs count as secret too. A published nullifier, for example, is closed but not secret. Each proof names its bad events, which are collisions and guesses of secrets, and shows that outside them:

1. The book $K_b$ of the side that is run is true. It agrees with the chain about which notes exist and which are spent.
2. No failure depends on a secret.
3. The views agree. The real view is the simulator's output on the leak of side $b$, so the lemma applies.
4. Later quantum queries add little.

**Later quantum queries.** Step 4 is the same for both designs. Draw the simulator's view $z$ and its oracle $O$, counting the box as part of the oracle. Then draw fresh secrets, unshown proofs included, and reprogram $O$ at the points that hold a secret. This gives the real oracle. Suppose that, for each fixed $(z,O)$, any one point is reprogrammed with probability at most $p$, and let $A$ make $q'$ quantum queries after its last move. We apply the semi-classical one-way-to-hiding theorem of [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904). Their Corollary 1, used for each fixed $(z,O)$ because the points depend on $z$, bounds the probability of finding such a point by $`P_{\mathrm{find}}\le 4q'p`$. By their Theorem 1, $A$'s output probability on each side then changes by at most

```math
2\sqrt{(q'+1)P_{\mathrm{find}}}\le 4(q'+1)\sqrt{p}.
```

Their theorem improves the original one of [Unruh](https://eprint.iacr.org/2013/606), and holds with the depth $d'\le q'$ of the queries in place of the first $q'$.

We can also do without the square root, since $p$ bounds each point for every fixed $(z,O)$. Lemma P1 of [the quantum reductions](../quantum-proofs/quantum-ledger-privacy.md), with $z$ as its input, bounds the change by $4d'q'p$. At $d'=q'$ this is the order of a quantum search's success. So in each theorem below, a last term $8(q'+1)\sqrt{p}$ may be replaced by $8q'^2p$, which is smaller whenever the bound says anything.

## II. The recursive design

In both designs a wallet has two parts. The *device* holds the seed and approves payments. The *host* lays out each payment as a *plan* for the device to approve, and proves it.

### II.1 The scheme, with opaque memos

We follow Appendix A of [the design's specification](../systems/recursive-design-specification.md), writing $\kappa,\omega,\Gamma$ for the $k,w,B$ of the design's own page. Each use of the hash $H$ has its own tag, and a word has 256 bits.

**Keys and notes.** An account has a secret $\mathrm{sk}$, a viewing secret $\mathrm{vr}=H(\mathrm{sk})$ and a host key $\mathrm{hk}=H(\mathrm{vr})$. A word $\mathrm{avk}$ hashes its signing key, a second *token key*, and $H(\mathrm{vr})$. Address $j$ takes a blind $\beta$ and a nullifier key $\mathrm{nk}$, each of the form $H(\mathrm{vr},j)$. The address $\mathrm{pk}$, and the commitment $\mathrm{cm}$ to a note with value $v$, nonce $\psi$ and randomness $\mathrm{rcm}$, are

```math
\mathrm{ak}=H(\mathrm{avk},\beta),\quad \mathrm{pk}=H(\mathrm{ak},H(\mathrm{nk})),\quad \kappa=H(\mathrm{rcm},\mathrm{pk}),\quad \mathrm{cm}=H(\kappa,\psi,v).
```

The note's nullifier in epoch $i$ is $`\mathrm{nf}_i=H(H(\mathrm{mk}),i)`$, where $\mathrm{mk}=H(\mathrm{nk},\mathrm{ak},\mathrm{rcm},\psi)$. The design computes $`\mathrm{nf}_i`$ as one hash split in the middle, and we assume that its halves act as two oracles.

**Payments.** A request to pay lists the inputs and outputs, and gives each output a fresh uniform seed. The plan draws its other randomness, including $\tau,s,\theta$ and $\zeta$ below, from $\mathrm{ck}=H(\mathrm{hk},z,\text{request})$ with $z$ fresh. An output has $\psi=H(\rho,s)$ and $\mathrm{rcm}=H(\text{seed},\psi)$, where $\rho=H(\tau,g)$. The *ground* $g$ is an input's $\mathrm{cm}$, or the hash of a transparent input's id. It can be spent only once, and this makes $\psi$ unique.

The inputs and outputs, called *actions*, are shuffled and put in groups of four. Each has $\alpha=H(\theta,\mathrm{cm})$, and group $j$ publishes one *descriptor*,

```math
D_j=H(\mathrm{rk},H(\Gamma,\rho,\sigma,p,e_{\max})),\quad \mathrm{rk}=H(\gamma,\mathrm{ak}_1,\dots,\mathrm{ak}_4),\quad \Gamma=H(\alpha_1,\dots,\alpha_4,H(\kappa_{\mathrm{chg}},\omega,\mathrm{feemax})).
```

Here $\gamma$ hashes $\zeta$ with the range of groups signed, $\sigma$ and $p$ carry a running sum and a flag from group to group, and $`e_{\max}`$ is a hidden expiry. The fee, at most $\mathrm{feemax}$, comes out of a *fee note* of value $\omega$. The remainder is the change, $`\mathrm{cm}_{\mathrm{chg}}=H(\kappa_{\mathrm{chg}},D_{\mathrm{last}},\omega-f)`$.

What goes on chain is the *body*. Its signed part, hashed to the txid, holds $n$, $v$, the *branch* (the set of consensus rules in force), the expiry, the *id* (that of the first transparent input, or 0 if there is none), a digest of the transparent section, all $D_j$ and the memo. The other part can change between versions. It holds the epoch $e$, the fee, the change, and a *pair* of words for each action: $`(\mathrm{nf}_e,\mathrm{nf}_{e+1})`$ for an input and $(\mathrm{cm},\psi)$ for an output.

**Proofs.** Each group has two statements, or *items*. The action item covers its notes and sums, and the authorization item says that its account signed the txid. For each past epoch since an input's birth, the action item shows that the nullifier falls in a *gap* of the *epoch tree*, the sorted Merkle tree of the values published then.

The box gives a fresh uniform proof for any passing step whose child proofs are handed in. A proof shows the hash of its list of items and anchor, with a circuit id and a rank, which for honest proofs depend only on the list's length. A block proof shows the proof inside it. Anyone may prove either item, split or join lists, *lift* a proof to any later anchor, copy it, or take the steps that cache and serve proofs of absence. These are the steps of Section 2 of [the recursive pruned ledger](../systems/recursive-pruned-ledger.md), which are more general than the design's circuits. The box also accepts the simulation trapdoor, after [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010). It is a preimage of a public constant, so nobody generates a secret, and whoever found one could forge proofs.

**Heights.** An anchor's epoch lags the chain by 511 blocks, and we shift the game's clock to match. Block $t$ of the game is block $t+511$ of the design, and block 0 stands for blocks 0 to 511, all empty. The anchor after block $r$ then has epoch $\mathrm{ep}(r)$.

**The plain wallet** is one account with one signer. It reads all of $L$ at each call, and Wake sends nothing.

- Setup uses no randomness, and Addr returns $\mathrm{pk}$ for a fresh $j$.
- The string info holds the expiry and the transparent section: input ids, outputs, *mints* (notes made in the clear, which reach wallets by Give), and the inputs' keys, which sign the txid once for each plan. An empty info means no expiry and no section.
- Pay makes a plan with $\omega=\mathrm{feemax}=\text{rest}+f$, on a fresh address of the payer, and $`e_{\max}=2^{32}`$. The user approves, the inputs' owner signs (a one-time key, if there are no inputs), and the host proves at height $r$. The device skips its three checks on memo and change, labeled [86], [dVirt] and [81] in the specification. The upload is the body, section, $r$ and proof. An opening is $(\mathrm{pk},v,\psi,\mathrm{rcm})$, together with the note's seed if it has one.
- Pay fails exactly if $n$ is outside 1 to 4,095; a value, $v$ or $\omega$ is out of range; an address, info or memo is malformed or too long; $v\ne0$ without a section; the inputs have two owners; there is no ground; inputs are equal, spent or unborn; $f>\omega$; or a group needs 16,384 gaps or more. Redo proves the kept plan again. It repeats the last three tests, and fails if Pay did.
- Take accepts if $\mathrm{pk}$ is the address, $\mathrm{cm}$ is a leaf of the note tree and not already held, and no body shows the note's $`\mathrm{nf}_e`$ at its own $e$. The note is born in the leaf's block.
- Valid is consensus, and Has asks whether the block lists that body.
- Build fails, showing nothing else, if the result is too large, or if an upload fails its check, is dead or expired, or repeats a word of a pair, a change, a txid or a nonzero id. A block also fails if an upload is invalid on $L$. Otherwise Build sorts the uploads, lifts them to the tip, merges them into one proof (if there are any) and takes one fresh step, which for a block it wraps as the block proof. A block's transparent bytes depend only on $L$, the sorted sections and each txid, $v$ and $f$, and its header only on $L$ and the block.

The design's default wallet uses no sync service, so it does not offer level D. To show that the rules could support one, we also allow a *list wallet*. Its Ask sends $`(i,\mathrm{nf}_i)`$ for each $i\in S$, with $\mathrm{mk}=H(\mathrm{hk},\text{name})$ for a decoy, and the service proves these words absent. Hear accepts only proofs of exactly these words at anchors of $L$, and sends no reaction. The prover uses those that fit, and reads $L$ for the others.

### II.2 What is not served

The plain wallet has its price. An approval without expiry never lapses, only the rest caps the fee, plans and signatures are kept forever, no old block is compacted, and nothing guards a retry against paying twice. The specified device would refuse its opaque memos.

It also falls short of S2 and S3 in several ways. It refuses plans with two owners, no ground or very old notes. A version dies 511 blocks before its window ends. A balance $v\ne0$ needs a section, which must expire within 8,192 blocks if it has no input. The info must parse and fit, funding may not exist, and a memo is at most $2^{15}$ whole words.

Otherwise S2 and S3 hold outside the bad events of II.4, by Step 2 there and statement A2(f) of [the design's safety statements](../systems/recursive-safety-statements.md). For this the transparent pool must pass funded bodies and those with no section, and the epochs on which S2 demands sync service must lie below that of the tip.

### II.3 Three leaks

Each of these clauses is a condition on both books, and without it a Pay can fail on one side.

**One owner.** *The inputs of a Pay have one owner.* This is the leak that we began with. Consensus gives a group one account, and the device demands the same of a whole payment. We see no cheap repair. A group for each slot would need new device rules, $n\le1023$ and four times the bytes, and in payments from several accounts theft by a co-payer is not ruled out (Appendix I of [the specification](../systems/recursive-design-specification.md)).

**Ground.** *A Pay has an input, or its info names a transparent input.* Take $v=f=0$ and a single slot, an input / a sealed output of value 0. Side 1 has nothing from which to derive its nonces, and fails. We have no repair that keeps nonces unique, but the clause excludes only worthless or unfunded plans.

**Age.** *In each version, the four largest ages of inputs sum to less than 16,384.* An input's age is $\max(0,\mathrm{ep}(r)-\mathrm{ep}(\text{birth}+511))$, the number of gaps that it needs, and one proof of fixed size holds the gaps of a group. So a Pay on four notes that are 4,097 epochs old, about 40 years, fails where one on young notes succeeds. Consensus would allow more, and here is a sketch of how a wallet could do without the clause, at the cost of more proving. For each input it chains the steps that cache absence proofs, a few epochs at a time, as in the proof of Theorem 11(c) of [the recursive pruned ledger](../systems/recursive-pruned-ledger.md), and it proves the action item over the cache. The proof of Theorem R uses *Age* only in Step 2, to find room for a group's gaps, and a cache has room at every age. Cache proofs lie below the last step, so they are unshown proofs like any others, and only add to $Z$. That last step shows the same circuit id and rank whatever lies below it, since each circuit has a fixed rank (Part III of [the design's privacy and liveness proofs](recursive-privacy-liveness.md)). Step 1 already lets $A$ take these steps. The sketch is for the box's steps: Theorem 11 does not cover the design's own circuits and epoch trees.

The first two clauses, and *Own inputs* in II.5, can be weakened to say that the condition holds in both books or in neither, for each payment seen or named. The leak then gains that bit.

The shift of heights matters too. Without it, let both sides spend a note $h$ at $r=E+600$ and let $A$ drop the upload. Then spend $h$ / $h'$ at $r=3E+10$. The game's windows do not meet, so J2 allows this. But the second anchor still has epoch 2, and $`\mathrm{nf}_2`$ repeats on side 0.

### II.4 Theorem R

**Theorem R (recursive design, opaque memos).** Take the scheme of II.1, with or without the list wallet, and assume the following.

1. Every tag of $H$, the hash of the epoch trees and the trapdoor map are random oracles that the box reads. They give 256 bits, except that the trapdoor map and its constant have 512. Seeds (every $\mathrm{sk}$ and token key among them), fresh randomness and proofs are independent uniform words.
2. There is one branch, and the signature scheme is perfectly correct and calls no oracle.
3. The transparent pool is any deterministic test of block heights, its own bytes, txids, section digests, ids, $v$, $f$ and mints, under which no two bodies share a nonzero id and no two mints share an id.
4. $A$ is classical up to its last move. It then makes $q'$ quantum queries to the oracles and the box's check. It simulates any later grants of proofs itself, and their calls count.

Let $Z$ bound the number of honest seeds, random words, proofs and oracle calls. Let $Q\ge9$ bound these together with all other calls, their arguments and the words that $A$ writes. Under *One owner*, *Ground* and *Age*, the advantage is at most

```math
\frac{2(QZ+Q^2)}{2^{256}}+8(q'+1)\sqrt{\frac{Z}{2^{256}}}.
```

For $Z=2^{64}$, the first term reaches $1/2$ at about $Q=2^{127}$, and the second at about $q'=2^{92}$. The proof uses the consensus rules of [the recursive pruned ledger](../systems/recursive-pruned-ledger.md), which extends a simpler *base ledger*. The claim that Sections 10 to 13 of the specification are an instance of these rules rests on comparing the two texts.

The design's own signer is [hash-based](../signing/recursive-hash-signer.md), and one more term covers it. Model its calls by oracles of their own, which read no secret but the key's own seed, and fix their tables. The signer then calls no oracle, and the proof uses only that honest signatures verify, so the bound holds on average over the tables. But this signer can give up, with probability at most $2^{-170}$ over random tables for any seed and message. An account's seed and message are uniform outputs of other calls, so this adds at most $2Z\cdot2^{-170}$.

*Proof.* **The simulator** draws addresses uniformly, and fails where the common data call for a refusal. When $u$ is first seen without failing, or named in a Build, even a failing one, it draws each $D_j$, draws $\psi$ and the seed of each open slot, and signs the section. These values and the signing randomness count as shown.

When $u$'s first form is shown, the simulator treats every other position as if it held an input. For each of the two epochs in order, it copies the word from a linked showing that has one, and otherwise draws it. In a later form it does this at the input positions that the leak has given, and keeps the pair elsewhere. It copies or draws the words of an Ask in the same way, and draws one change for each $(u,f)$.

It grants honest proofs unchecked, and runs Hear, Valid and Has as they are. It decides whether a Build fails from the shared notes, the shown words and $L$, keeping no pair if so, and outputs a successful Build untested. It accepts a Give exactly if $\mathrm{pk}$ is the address, $\mathrm{cm}$ is a leaf and no accepted Give had this $\mathrm{cm}$. It programs no oracle.

**Bad events.** Draw a uniform value for each seed, each proof and each closed call. Every closed call has a secret argument, its *guard*. Keys and a plan's randomness are guarded by a seed, $\mathrm{sk}$, $\mathrm{vr}$, $\mathrm{hk}$ or $\mathrm{ck}$, and the hash of the signing key by the token key. The main calls have these guards, and the others hash a secret value.

| Call | $\mathrm{avk}$ | $\mathrm{ak}$ | $\mathrm{pk}$ | $\mathrm{mk}$ | $\mathrm{nf}$ | $\rho$ | $\psi$ | $\mathrm{rcm}$ | $\kappa$ | $\mathrm{cm}$ | $\alpha$ | $\Gamma$ | $\gamma$ | $\mathrm{rk}$ | $D_j$ |
|-|-|-|-|-|-|-|-|-|-|-|-|-|-|-|-|
| Guard | $H(\mathrm{vr})$ | $\beta$ | $H(\mathrm{nk})$ | $\mathrm{nk}$ | $H(\mathrm{mk})$ | $\tau$ | $s$ | seed | $\mathrm{rcm}$ | $\kappa$ | $\theta$ | $\alpha$ | $\zeta$ | $\gamma$ | $\mathrm{rk}$ |

Signing keys, the shuffle and the mask on the running sum enter calls only beside a guard. *Bad 1* is that a closed value equals another value, or that a secret is written or hashed in public. *Bad 2* is that two distinct hash calls collide, that one gives 0 or all ones, or that the trapdoor map gives its constant. The simulator reads no secret, so these have probability at most $QZ/2^{256}$ and $Q^2/2^{256}$. Assume that neither occurs.

**Step 1: the book $K_b$ is true.** The danger is that $A$ recombines honest proofs into a body that spends or makes an honest note, and that the challenger does not recognize. The box tests every witness, so statements A1 and A2 of [the safety statements](../systems/recursive-safety-statements.md) apply to $L$, with step 7 of Part 2 of [the base ledger's supplement](../systems/hash-signature-ledger-games.md) for the design's epoch trees. So every group has a witness, no $\psi$ or $\mathrm{cm}$ is made twice, and no two bodies share a txid.

A value fixes the call that made it, and unshown proofs are secret. By induction on steps, each item of a checked body was therefore either proved by $A$ or released with a shown form. An action item that $A$ proves computes its descriptors, pairs and change by public calls, and an authorization item computes $D_j$ in the same way. So if one of these words is closed, its action item was released for some $u$, and that group's $D_j$ is closed. Then the authorization item was released too, which fixes the txid and all descriptors. Hence all the action items were released, at the body's epoch $e$. The pairs depend only on $(u,e)$ and the last item fixes $f$, so the body is that of a shown form. An open slot's $\mathrm{cm}$ cannot be made elsewhere either, since that would compute its closed $\psi$.

So $u$ lands with one body, and a note is born in the book when it becomes a leaf. Distinct notes of the book have distinct $\mathrm{cm}$, and hence distinct $\psi$ and $\mathrm{mk}$, so a note is spent in the book when its nullifier is on $L$. The range checks on outputs, fee notes and mints put each leaf's value in range.

**Step 2: no failure depends on a secret.** A plan balances by the choice of $\omega$. Clauses W2 and J1, with Step 1, give the ranges and $f\le\omega$, and W1 gives distinct unspent inputs with paths. An unspent note's $`\mathrm{nf}_i`$ is not in its epoch tree and is neither 0 nor all ones, so it lies in a gap. The trees fit their depth, and *Age* bounds the gaps of any group. Using a service's proof is optional and happens below the last step, and Hear reads only the shown words of its request, $A$'s string, $L$ and the box. With *One owner* and *Ground*, the remaining refusals read only $n$, $v$, info, memo and open slots. Take accepts sealed notes and rests. A note given for the first time is unspent, and a repeated Give fails whether the note is held or spent.

A Build of kind none tests nothing more. In any other Build, every live version lifts to the tip, by Lemma 8 of [the recursive pruned ledger](../systems/recursive-pruned-ledger.md). Ids are common to both sides, and words repeat only along the links of J2. Suppose that a live version's input was spent in a block of the design's epoch $y$. By W1 the version was made before that block, so both windows hold $y$, and the version shows the $`\mathrm{nf}_y`$ that the block published. Between different payments, J2 makes this happen on both sides or neither. Two forms of one payment repeat a txid, and a landed payment fails on $L$ by its id or, under *Ground*, by an input.

**Step 3: the views agree.** Each $\mathrm{pk}$, $D_j$, $\psi$, sealed $\mathrm{cm}$, nullifier and change is uniform when first shown. It repeats exactly when its address, its payment, its note and epoch, or its $(u,f)$ does. Sorting the slots by random words gives a uniform shuffle, groups follow positions, and Build reads only bodies, strings and $L$. So the view is the simulator's on the leak of side $b$, and the late-matching lemma applies.

**Step 4: later quantum queries.** The real oracles are the simulator's, changed at closed calls and unshown proofs. Given the view, the oracles and the shuffles, the guards are uniform, so a point changes with probability at most $Z/2^{256}$. Apply Part I on each side. ∎

The same argument works for a fixed hash, after Theorem 7 of [the base ledger's supplement](../systems/hash-signature-ledger-games.md), if we assume that the hash is a PRF wherever the scheme keys it.

**Theorem R′ (fixed hashes).** Keep the hypotheses of Theorem R, but let the hashes be fixed functions and $A$ classical. Advantages are for programs that run the game once, with $Q$ more hashes and at most $Z+1$ queries. Let $\varepsilon$ bound the PRF advantage against all the calls under any one of the keys

```math
\mathrm{sk},\ \mathrm{vr},\ \mathrm{hk},\ \mathrm{ck},\ \mathrm{nk},\ H(\mathrm{nk}),\ \mathrm{mk},\ H(\mathrm{mk}),\ \zeta,\ \gamma,\ \mathrm{rk},\ s,\ \text{seed},\ \mathrm{rcm},\ \kappa,
```

each in the argument where the scheme puts it. For $\mathrm{ck}$ this includes the call $H(\mathrm{ck},\mathrm{ck},i)$ that sorts the slots, which is the one key cycle. Let $\varepsilon'$ bound the probability of finding a preimage of a uniform word under any tag, and $\varepsilon_c$ that of Bad 2 in the real run. Nobody sees $A$'s own hashing now, so it counts only in the programs' time. The *public* calls are those that the box and the tests make on $A$'s witnesses and strings, and Bad 2 speaks of these and the honest calls. Let $Z$ also bound the number of keys of all kinds, and let $Q\ge Z$ bound the words written or mined. The advantage is at most $2(\varepsilon_c+Z(\varepsilon+\varepsilon'+2Q/2^{256}))$.

*Proof.* Pay $\varepsilon_c$ first. Then answer from the challenger's book, grant honest proofs unchecked, and halt if two notes that were taken share a $\psi$. Raise a flag on a tie, on a public call that outputs one of the closed words of Step 3, and when $A$ writes one of those words, or a proof, while it is still secret.

Now replace the calls under each key by a random function, in the order listed. Values such as $\mathrm{ak}$, $\rho$, $\alpha$ and $\Gamma$ need no hop, since they are never shown and reach the view only as arguments under a listed key. Skip one-time accounts, which reach only $\mathrm{rk}$, and skip the last three keys for open slots, which are known at Pay. The keys $\mathrm{mk}$ are told apart by $\psi$. The hops on $\mathrm{hk}$ and $\mathrm{rk}$ cut the loops that run through the request and through $`D_{\mathrm{last}}`$. Each hop bounds the change in the probability that $A$ gives a chosen output or the flag is raised. The last game is the simulator's, where halts only remove outputs, and a flag is a preimage, a tie or a guess. ∎

None of these hops rewinds $A$, so we expect the bound to hold for a later reader too, with $\varepsilon$ taken against such attackers and the last term of Theorem R added.

Neither theorem reaches real proofs. Statement Z7 of [the safety statements](../systems/recursive-safety-statements.md) does, in another game and for the base ledger's wallets, but it takes a trapdoor constant drawn at random and bars transparent ids held by $A$ (III.2 of [the design's privacy and liveness proofs](recursive-privacy-liveness.md)).

### II.5 Memos in band

Under switch M, each output has a text, and the public memo becomes a number $k$ of *memo cells* to fill. A sealed slot's opening is now only a pointer to its cell, so Give hands the wallet a pointer, and Take decrypts what it finds there. We give the plain wallet the design's default memo (Section 4 of [the recursive pruned ledger](../systems/recursive-pruned-ledger.md)) and turn all of the device's checks back on.

An account now derives three more secrets, $\mathrm{ik}$, $\mathrm{ovk}$ and $\mathrm{chg}$, and from $\mathrm{ik}$ eight KEM key pairs $(\mathrm{ek},\mathrm{dk})$. Each address has a 120-bit index and carries one of the eight keys. The memo has one cell, or *entry*, for each group, and an entry [takes 2,112 bytes](../../code/zero-knowledge/privacy-game-proofs/) with its group. An entry holds a KEM ciphertext $\mathrm{ct}$, and the note's details masked under an *entry key* that comes from the shared secret. The mask on $\mathrm{pk}$ also reads the note's $\mathrm{cm}$, which Take finds in the entry's own body. For the payer's records, it also holds the entry key masked by $H(\mathrm{ovk},H(\mathrm{ct}))$. An entry uses two *random words*, and both are derived rather than fresh, so that the device can rebuild it. The KEM's comes from $\mathrm{ovk}$ and the note. The other comes from $\mathrm{ck}$, computed on the request before it has seeds, and gives the note's seed.

The plain wallet pads every payment to $c=\max(k,\lceil(n+1)/4\rceil)$ groups, with void outputs and a return note of value zero that it never takes. The rest stays in the fee note. It pays every issued address as a stranger's, and it accepts notes of value zero. Take accepts only an entry made for the index of the address named, under the key that this index picks. An open slot's opening gives the positions of its note and its entry, and both random words. Mints are not served, nor is $c>574$, for which the memo would exceed $2^{15}$ words. If $`k<c`$, the memo has more cells than were asked for.

*Ground* and *Age* stay, one clause widens, and one is new.

**Own inputs.** *The inputs of a Pay are the payer's.* The device checks that change goes to the account that signs (check [92], a part of [dVirt]). So when Alice / Bob pays with Alice's note, side 1 fails.

**Shared keys.** *Two seen addresses share a wallet in $K_0$ exactly if they do in $K_1$.* Call Addr for an address of Alice's, and then for one of Alice's / Bob's. On side 0 the two carry the same KEM key one time in eight. We see no cheap repair.

The KEM must also give a fresh $\mathrm{ct}$ under every key that passes the wallet's key test, including $A$'s. With a contrived KEM in which $A$'s key fixes $\mathrm{ct}$, the mask $H(\mathrm{ovk},H(\mathrm{ct}))$ repeats and opens an earlier entry. Hashing $`D_{\mathrm{last}}`$ into the mask, and breaking ties between entries by position, should remove this assumption at no cost in bytes.

**Theorem W (recursive design, memos in band).** Model the KEM by three oracles. The first maps a two-word $\mathrm{dk}$ to an $\mathrm{ek}$, uniform among at least $2^{768}$ keys that pass the key test. The second maps any key and one random word to a uniform $\mathrm{ct}$ and a uniform one-word shared secret. The third decapsulates these and refuses any other $\mathrm{ct}$. Keys $\mathrm{ek}$ and ciphertexts each have a fixed width of at least three words. Take the hypotheses of Theorem R, except that note seeds are now derived, and let $a$ bound the number of honest address indices on either side: one for each Addr and one for each plan, which pays its change to an index of its own. Under *Own inputs*, *Ground*, *Age* and *Shared keys*, the bound of Theorem R holds with $a^2/2^{120}$ added.

*Proof.* The leak gains which seen addresses share a wallet, the texts of open slots, and $4c$ positions in place of $n$. All are the same on both sides. The simulator draws eight keys $\mathrm{ek}$, with no $\mathrm{dk}$, for each class of addresses. It makes the entries of open slots, reads $A$'s entries from the oracle's table, and draws everything else. For a Give, it looks for the entry's $\mathrm{ct}$ among the encapsulations to the address's key that $A$ made, or that were made for open slots. If it is there, the simulator unmasks the entry with that shared secret, makes Take's tests against the address string, and then answers as in Theorem R. Otherwise it answers *fail*.

Step 1 reads no memo. Devices accept by construction, and each mask is used once. Decapsulation gives no new value, and its arguments count as hashed. Note seeds are now calls, guarded by a random word, $\mathrm{ck}$ or $\mathrm{chg}$. The new guards are $\mathrm{ik}$, $\mathrm{ovk}$, $\mathrm{chg}$, $\mathrm{dk}$, an entry's two random words, its shared secret and its key. Masks and index words guard nothing, and $A$ can compute a mask from a guess at what it hides, so we leave them out of Bad 1.

If $A$ copies a sealed $\mathrm{ct}$ into an entry of its own, with or without the masked words, then by Step 1 its body lacks that note's $\mathrm{cm}$. So the entry meets an unused mask, which gives the right $\mathrm{pk}$ with probability $2^{-256}$. Masks count in $Z$, so the share of $QZ/2^{256}$ that Bad 1 leaves unused pays for this. A Give that points at the original entry fails, because the note is held, spent or another's. The shuffles are uniform, entries are sorted by fresh hashes, and the lemma's bijection extends to the padding. Step 4 stands on the new guards. The added term covers ties between address indices. Each index has 120 uniform bits, so on each side two of them agree with probability at most $a^2/2^{121}$. The term reaches 1 at $a=2^{60}$. ∎

For a real KEM we have a sketch, with the hops in II.4 of [the design's privacy and liveness proofs](recursive-privacy-liveness.md) and the formats in Sections 4 and 5 of [the recursive pruned ledger](../systems/recursive-pruned-ledger.md). It uses IND-CCA security ([Cramer and Shoup](https://eprint.iacr.org/2001/108)), correctness and spread ciphertexts (see [Hofheinz, Hövelmanns and Kiltz](https://eprint.iacr.org/2017/604)), and weak robustness and anonymity, WROB-CPA and wANO-CCA (see [Grubbs, Maram and Paterson](https://eprint.iacr.org/2021/708)). The last authors note that a KEM which rejects implicitly, as ML-KEM does, is never WROB-CPA as it stands. So we read correctness and robustness for a decapsulation that refuses whatever does not re-encrypt, as the design's reader and the third oracle of Theorem W do. We also need the rejection value to be a PRF.

The PRF term is multiplied by the number of keys, and the others by the number of keys times the number of ciphertexts. Robustness takes the number of keys once more, and spread a further $2Z$. The sketch keeps the random oracles and covers only classical attackers. It also needs a fifth clause, that open slots use keys that key generation can output, unless the key test passes no others.

### II.6 The specified wallet

Each of the defaults below loses the game by itself, when it is turned on in the plain wallet. Here $\mu$ is the minimum fee.

| Default | What the wallet or miner does | A play that tells the sides apart |
|-|-|-|
| Last epoch | An approval with no expiry serves for two more epochs | Unseen Pay at tip 1 / $3E$, then a seen Redo at $3E$ |
| Birthday | A wallet has no anchors below an epoch start that precedes its first address | At tip $E+1000$, Pay at $r=E-600$ with no input, by an old / new wallet |
| Grid (marked) | Block proofs use anchors at multiples of 16 | Unseen Pay at $r=16$ / 17, then Build at tip 17 |
| Date | The public expiry is set from the tip | Unseen Pay now / 8 blocks later, then a seen Redo |
| Groups | With $l$ inputs and $m$ outputs there are $\max(m,\lceil(l+m+1)/4\rceil)$ groups | Two inputs and a sealed output / one input and two |
| Whole rest | The rest comes back as two notes | Spend a rest / another note twice, and count the repeated words |
| Fee cap | The fee note is worth $4\mu$ | $f=\mu$ with a rest of 0 / $3\mu$ |
| Ladder | A fee doubles only after a full block | Unseen Pay before / after a full block, then a seen Redo at $2\mu$ |
| Nonzero | Notes of value zero are not spent | An input of zero / nonzero value |
| Counts | A payment has at most 64 inputs | 65 inputs / 64 and a sealed output |
| Dust | Small notes are swept into unused positions | Give dust to Alice, land a payment by Alice / Bob, then spend the dust |
| Wait | A second payment to a payee waits until the first is 10 blocks deep | Pay $a$ / $a'$, land it, then pay $a$ / $a$ |
| Resend | A pending upload is sent again | Pay, wait four blocks, and wake the payer / another wallet |
| Arrival (marked) | A miner keeps the first of two conflicting uploads | Build on the two, in one order / the other |

The list is not complete. A wallet that fetches from the last tip it held shows that height, and a block prover that skips the fresh step shows which version it took. The design's optional [sync sessions](../sets/absence-proof-merging.md) (Section 4 there) lose at level D, because nine notes / eight send 16 / 8 lists, and the first range asked for shows a note's age.

### II.7 Levels

The losses of II.3 and II.5 do not need a strong attacker. Given a funded transparent input, the plain wallet needs their clauses at every level of the game. Only the assumption on $A$'s KEM keys is confined to level N, and among the defaults, *Resend* needs level U.

None of these bounds assumes that signatures are unforgeable. In Step 1, what stops $A$ from authorizing an honest group is that it cannot open the descriptor.

## III. The logged design

We begin with the first stage of [the logged design](../systems/logged-design.md), which has no merging, and with accounts that have one signer. It loses the game at every level, both with the game's epochs of $E=4096$ blocks and with its own of $2^{15}$. It has no sync service, so it does not offer level D. The theorems carry over to the second stage (III.8).

### III.1 The scheme, with opaque memos

The design has a hash $H$, tagged by use, and an oracle $G$ that no statement calls. The *name* of a value $y$ is 255 bits of $H(y)$. Widths are those of the design's Appendix A. Seeds are independent and uniform, and they and any key with no stated width have 32 bytes.

**Keys and notes.** Two maps, $F$ and $P$, encrypt fixed blocks with AES-256, taking their argument as the key. An account $\mathrm{kd}$ hashes $\mathrm{vk}=F(\mathrm{ask})$, where $\mathrm{ask}$ is its signing key. An address is $\mathrm{pk}=H(\mathrm{ak},H(\mathrm{nk}))$, where $\mathrm{ak}=H(\beta,\mathrm{kd})$, with a 16-byte *locator*. Both $\beta$ and $\mathrm{nk}$ come from $G$ on the locator and the account's secret *viewing root*. A note with value $v$, made as output $j$ of its group, has

```math
\mathrm{ow}=H(\mathrm{rcm},\mathrm{pk}),\quad \mathrm{cm}=H(\mathrm{ow},\psi,j,v),\quad \mathrm{mk}=H(\mathrm{nk},\mathrm{cm})\oplus H(\mathrm{rcm},\mathrm{cm}).
```

Its nullifier in epoch $x$ is the name of $y=H(\mathrm{mk},\mathrm{cm},x)$.

**Payments.** A payment goes on chain as a *bundle* of $N$ actions. Here each action has an input position, an output position and a *part* of the memo. A spare input position holds a *dummy*, with $y=H(s,x)$ for a random $s$, and a spare output position holds a *filler* of value zero. Actions come in groups of two, with a public pad if $N$ is odd. Group $g$ has a value $B_g$ that hashes a random $\theta_g$ first, and then the sums, inputs, account, change, fee *cap* and last permitted anchor $`l_{\max}`$. The chain shows its name $a_g$, and the nonce $\psi_g$ hashes $g$ and all these names.

**Proofs.** Each group has a proof by the host, and the first groups also have an *approval proof*, which shows knowledge of a signing key. The two meet in a blinded key $`\mathrm{rk}_g=P(\alpha_g)\oplus M\,\mathrm{vk}`$, where $M$ is a public matrix and $\alpha_g$ is a random 32-byte blind that the plan draws afresh for each group. A proof consists of a *stub*, the digests that stay on chain, and a long *proof body* that does not. Its *ports* are values that it shares, off chain, with the block proof that checks it. A group's ports are its values $y$, $B_g$, $`B_{g-1}`$ and $`\mathrm{rk}_g`$, and an encrypted witness $(\nu,\mathrm{tg},\mathrm{ce})$ of fixed width, which is there for the extractor. The tag $\mathrm{tg}$ and the pad on $\mathrm{ce}$ are $H(\mathrm{ke},\nu)$, for a key $\mathrm{ke}$ that the host draws and never shows.

The txid covers everything but the anchor, fee, change, nullifiers, stubs and transparent signatures. The *core* is the bundle with its parts hashed and without stubs or signatures, and the wtxid is $G$ of the core, stubs and signatures. A *release* is a version as uploaded: its core, parts, signatures, stubs, $\min(\lceil N/2\rceil,2)$ approval proofs, and proof bodies with their ports.

The box records a proof's type, statement, group, stub and ports, and only on a true witness. A group's statement is the whole core with the anchor's roots, and an approval proof's is the txid. Honest stubs are uniform, while $A$ picks its own stubs and proof bodies. A proof body shows its record, and a test needs the whole record. A block proof shows all its proof bodies, and its length depends only on their kinds. It verifies exactly if all have records, each group agrees with its approval proof on $\mathrm{rk}$, and the names on chain are the names of the ports. Anyone may copy, split and make block proofs, but nobody can lift a proof to a later anchor.

**Heights.** We shift the clock as before. Block 0 stands for 512 empty blocks, so the anchor is $l=r+512$ and its epoch in the design is $e=\lfloor r/2^{15}\rfloor$. A release that could still be mined in the next epoch has the flag $p=1$ and shows nullifiers for both. This happens when $r\bmod 2^{15}\ge2^{15}-4607$, and otherwise $p=0$. We call $\lbrace e,e+p\rbrace$ the *span* of $r$, and $(u,r,f)$ the *triple* of a version. The design's circuits, or *proof types*, serve only $e\le512$, which is about 40 years.

**The plain wallet** is one account with its device, whose link to the host is unseen. There is one branch, wallet format and build of the host's code, and Setup has no secret.

- Pay runs the device's Plan, keeps the plan with its approval proofs and signatures, and runs Release. The wallet takes $N=\max(n+1,2)$, whatever the numbers $i$ of inputs and $o$ of outputs. It sets the cap to $w=\text{rest}+f$, and $`l_{\max}=2^{56}-1`$. Output 0 pays the rest to a fresh address, and with no input $\mathrm{kd}$ is a throwaway account's. Inputs with dummies are shuffled over all $N$ positions, and outputs with fillers over positions 1 to $N-1$. The two shuffles are uniform and independent. Each $\mathrm{rcm}$ is fresh, and each dummy keeps its first $s$. The memo is cut into parts by a rule that reads only the memo and $N$. The info holds the expiry, the transparent part and its signing keys.
- Plan passes exactly if the payer owns all inputs; $N\le4095$; $`w\ge\mathrm{floor}_1`$, the minimum fee at $p=1$; the data are in format, with output values in $[0,2^{51})$; the screen can show the transparent part (a test of that field alone); transparent inputs are spent by signature, under an expiry; and transparent outputs less inputs equal $v$.
- Release, which is also Redo, fails only for want of a plan, a proof type or a witness. It makes no test of the minimum fee, the anchor's life or the tip. Every release is kept, or its randomness is, and a repeated triple gets the same release.
- Take accepts $(a,v,\mathrm{rcm},\psi,j)$ in exact widths if $`v<2^{51}`$ and $\mathrm{cm}$ is a leaf, perhaps a mint, that it has not taken before. The note is born at its first leaf.
- Build of a block sorts by fee band, wtxid and group, and makes the block proof. One string may be the coinbase, which is otherwise empty. It fails exactly if another string is not an upload or Valid refuses.
- Valid is the design's rules 1 to 10, with a transparent pool that meets (Tr) in Section 3 of [the logged ledger's theorems](../systems/logged-ledger-theorems.md). That pool is deterministic, does not call $G$, and reads no nullifier, stub or block proof. Its signatures are a function of the same kind, of key and txid. Has asks whether the block lists a bundle with that core.
- There is no Ask and no hired prover, and Hear and Wake send nothing. The wallet either streams whole blocks from a trusted node over an unseen link, or rereads the chain at each call. A read that resumed at its last height, or at a note's birth, would show a secret.

Two of the device's rules are off. It does not rebuild the memo parts. Nor does it apply its rule on transparent coins, that they and a deposit's change lie on the payer's key, which would name the payer. So the specified device refuses both opaque memos and $A$'s transparent coins.

### III.2 What is not served

With the padding, a payment with two inputs, a payee and change needs one more group. That [adds 411 bytes](../../code/zero-knowledge/privacy-game-proofs/sizes.py) to the bundle on chain, and doubles the upload, which now holds two group proofs and two approval proofs. Without a separate cap, all the change can be burnt as fee. The guarantee against paying twice narrows (Theorem S7.4 of [the supplement on pruning and wallets](../systems/logged-ledger-theorems-pruning.md)). Since dummies are never redrawn, anyone who sees a payment's witnesses can block it for the rest of an epoch, by getting a dummy's nullifier mined first. The wallet also keeps its plans and releases, and so gives up [the goal that its files be only a cache](../../goals.md#r39).

The following are refused or never valid, against S2 and S3:

- a fee below the minimum, and so $f=0$, or $`w<\mathrm{floor}_1`$;
- an info that does not parse, cannot be shown or does not balance $v$, and a $`v<0`$ beyond the mature transparent coins;
- transparent coins that have two owners, lack a live expiry, or are spent by approval proofs in place of a signature;
- a height $r$ over 4,095 blocks old, or from $513\cdot2^{15}$ on;
- $n=4095$, or a memo that reaches $2^{19}$ bytes in a part or 4 MB in a block;
- inputs that are not all the payer's.

Otherwise S2 follows from Step 2 of III.4, given that a block's contents split into lists that fit its block proofs, that the transparent pool passes mature signed coins, and that the shielded pool's balance stays nonnegative. The last is supply integrity, Theorem A(a) of [the logged ledger's theorems](../systems/logged-ledger-theorems.md).

### III.3 Six leaks, and five clauses

| Row | Cause | A play that tells the sides apart | Clause | Repair |
|-|-|-|-|-|
| 1 | Consensus gives a bundle one account | Spend two notes of one wallet / of two. Side 1 fails | One owner | None found |
| 2 | The device needs change on the inputs' account | Alice / Bob pays with Alice's note. Side 1 fails | One owner | Let change go elsewhere |
| 3 | The device tests $`w\ge\mathrm{floor}_1`$ | Pay with $`f<\mathrm{floor}_1`$ and a rest of 0 / a large rest. Side 0 fails | Floor | Drop the test, at no cost |
| 4 | Epochs are eight times as long as the game's | Spend $h$ and drop the upload. In the same $e$, 8,192 blocks later, spend $h$ / $h'$. A nullifier repeats on side 0 | Long window | Perhaps epochs of 4,096 blocks, with anchors that live 3,584. Proof types would then end in year 5 |
| 5 (marked) | A block shows each bundle's anchor | Unseen Pay at $r$ / $r+1$, then Build a block and read $l$ | Same anchor | Add lifts, though stubs would remain |
| 6 (marked) | Proof types run out | Unseen Pay at $e=512$ / 513, then a Build of kind none. Side 1 fails | Year 40 | Perhaps new types |

The clauses are these.

- **One owner.** For each $u$ seen or named, counting the new query, the payer owns all inputs in $K_0$ exactly if it does in $K_1$.
- **Floor.** For each such $u$, $`w\ge\mathrm{floor}_1`$ in $K_0$ exactly if in $K_1$.
- **Same anchor.** The two sides of a Build of a block hold the same multiset of triples. A triple is *shown* in the same way as a form.
- **Year 40.** A Build of kind none names only versions with $`r<513\cdot2^{15}`$.
- **Long window.** J2 holds, under the same bijection, with triples for forms and spans for windows. At $E=2^{15}$ this follows from J2, given the shift of heights.

The specified wallet again loses in more ways, and this list may not be complete. It anchors ten blocks below the tip, and so do these plays unless they say otherwise. The game names a plan's anchor and inputs, so where the wallet would pick others (lines e and h), we read its default as a refusal.

| Line | Default | A play that tells the sides apart |
|-|-|-|
| a | $N=\max(i,o+1,2)$ | Three inputs / two and a sealed output show $N=3$ / 2 |
| b | The cap is set by the payment's bytes | A fee below the cap, with a rest of 0 / a large rest |
| c | $`l_{\max}`$ is near | Unseen Pay now / 3,000 blocks later. A Redo fails on side 0 |
| d | Fees below the minimum are refused | Unseen Pay with $f=0$ / the minimum, then a Build of kind none |
| e | The wallet refuses an expired anchor, any anchor but the one ten blocks below the tip, and transparent coins that are spent or too recent | As in line d. The loss is marked if the wallet keeps the plan before it refuses |
| f | Releases are not all kept | Build on a seen version / a new one with the same triple. The stub repeats on side 0 (marked). If only the last release is kept, an unseen Redo on one side displaces it |
| g | Wake resends the wallet's pending uploads | Alice / Bob pays, and then Alice is woken |
| h | A note in a release that the wallet holds is not picked again | Unseen Pay of $h$ on side 0, then a seen Pay of $h$ / $h$ |

### III.4 Theorems R1 and R2

**Theorem R1 (logged design, opaque memos).** Take the scheme of III.1, with $H$ and $G$ random oracles. Assume that a later reader, given the oracles, distinguishes $P(\alpha)$, for uniform $\alpha$, from a uniform string with advantage at most $\varepsilon$. Let $T$ bound the total work of all parties, as in Section 2 of [the logged ledger's theorems](../systems/logged-ledger-theorems.md), and on either side let there be at most $a$ addresses, counting those for change, and $g$ groups. After its last move $A$ makes $q'$ quantum queries to the oracles and the box's tests. It simulates any later records itself, and their calls count. Under P, W1, W2, J1 and the five clauses, with or without J2 and J3, the advantage is at most

```math
T^2\,2^{-251}+a^2\,2^{-128}+2g\varepsilon+8(q'+1)\sqrt{T/2^{256}}.
```

Since $P$ is AES on seven blocks, we can take $\varepsilon=\mathrm{prp}+21\cdot2^{-128}$, where $\mathrm{prp}$ is a later reader's advantage against AES-256 as a pseudorandom permutation, again given the oracles. The reduction runs the game once and passes the reader's queries on, adding lookups among the box's records and the wtxids set in $G$, each one step of quantum-addressable memory. This is way (c) in Section 2 of [the quantum reductions](../quantum-proofs/quantum-ledger-privacy.md). Simulating the oracles by way (a) would take about $q'(T+q')$ more gates. At the $T=2^{88}$ and $q'=2^{64}$ of Part IV that is $2^{152}$, past the $2^{128}$ steps of a quantum search for the key, where $\mathrm{prp}$ says nothing.

The term in $a$ is for two addresses that draw the same locator. In the last term, $T$ may be replaced by the number of honest keys, random values, stubs and calls, like $Z$ in Theorem R. This is because Step 4 changes a point only if it holds one of these as a secret of at least 32 bytes, at a place that its format fixes.

*Proof.* **The leak** is that of Part I, with triples for forms and spans for windows. A slot's position is now its place in the shuffle of inputs with dummies, or in that of outputs with fillers. We drop the last item, the positions of all inputs, because a dummy's nullifiers change from epoch to epoch as an input's do. For the same reason we keep only links between different payments. We add the bit that Plan passed, which is common to both sides by P, W2, J1, *One owner* and *Floor*.

The proof of the late-matching lemma then needs only J1 and *Long window*. The leak shows the positions of open slots and of linked inputs, and the last bijection matches each of these sets with its like on the other side. On either side, each set has uniform distinct positions in a range that $N$ fixes (past 0 for outputs), so the bijection couples them.

**The simulator** draws addresses uniformly, and fails according to that bit and $r$. When $u$ is first needed, it draws each $B_g$ and $`\mathrm{rk}_g`$, puts real notes for the open slots at their positions, draws the other commitments, signs, and grants the approval proofs.

For a new triple, the value $y$ for a payment, position and epoch is kept if it exists, copied if a link has it, and otherwise drawn. The simulator draws one change for each $(u,f)$, and fresh $\nu$, $\mathrm{tg}$, $\mathrm{ce}$ and stubs. It draws the wtxid when a triple is first seen or named, and sets it in $G$ when the triple is shown. It first decides whether a Build fails, from the shared notes, spans, on-chain bytes and $L$. A Give runs Take against the earlier Gives, and everything else is computed.

**Bad events.** The closed values are the honest $y$, apart from those of pads, the honest $B_g$, and the $\mathrm{cm}$, $\mathrm{ow}$ and $\mathrm{rcm}$ of sealed notes, rests and fillers. There are three bad events.

- $A$'s calls, witnesses or strings, or values that tests compute from these alone, hold an unshown honest stub, or an unshown honest key or random value of at least 32 bytes. This includes $\mathrm{ak}$, $\mathrm{mk}$ and closed $\mathrm{ow}$, but not $\alpha$, $\mathrm{ask}$, $\mathrm{vk}$ or $\mathrm{kd}$.
- Two distinct calls to $H$ or $G$ agree on the bits that a name keeps.
- Two honest locators, or two honest 32-byte random values, agree.

**Step 1: the book $K_b$ is true.** Each group of a valid block, or of a string that Build can put in one, has a record on its whole core. To use an honest record takes its stub, so its triple was shown, and in a block Has finds it. Otherwise $A$ gave a witness for every group of the bundle. If such a bundle shows the name of a closed $y$ or $B_g$, the block proof makes that value its port. The witness then computes it from $\mathrm{mk}$, $s$ or $\theta_g$, and $\mathrm{mk}$ is uniform to anyone without $\mathrm{nk}$. Likewise, if the bundle, a mint or a Give computes a closed $\mathrm{cm}$, it holds $\mathrm{ow}$. All of these are bad events.

So only landings publish honest nullifiers, the challenger's unseen Takes accept, and distinct notes of the book differ in $\mathrm{cm}$. Two triples of $u$ that were valid in one block would share a nullifier, so there is no doubt which has landed. Nor can $u$ land again in a later block. If it has an input, W1 bars new versions once it has landed, in epoch $x$ say, and an older version that can still be mined has $x$ in its span. If it has none, a positive fee makes $`v<0`$, so it has a transparent input, which (Tr) takes only once. The argument reads no approval proof.

**Step 2: no failure depends on a secret.** By W1 and Step 1, the inputs are distinct leaves under the anchor, with no nullifier published. The epochs below $e$ are complete, and their trees fit, since full blocks give at most 342 subtrees, as many as a proof admits (Appendix B of the design, and the record of an epoch tree in [the supplement on formats](../systems/logged-ledger-theorems-soundness.md)). So each input has a gap in each, and the proof types allow every input $e$ gaps, whatever its age. The groups agree on one account. Clause W2, with the game's largest value below $2^{51}$, gives the ranges, the sums and a fee within the cap. So a witness exists, and a version fails only on Plan's bit or on $e$. A failure on $e$ is common to both sides by P, *Same anchor* and *Year 40*.

A failing Build reads only common data, on-chain bytes and which triples share a nullifier. If two do, both spans hold its epoch, so *Long window* makes this happen on both sides or neither. That covers an input already spent on $L$: by W1 the version was made before the spend landed, so if it can still be mined, its span holds the epoch of that block. Two triples of one payment share one exactly if their spans meet. A tie in the sort would repeat a nullifier.

**Step 3: the views agree.** Outside the bad events, $\mathrm{pk}$, $\mathrm{tg}$, $\mathrm{ce}$ and the closed $y$, $B_g$ and $\mathrm{cm}$ are uniform when first shown. Then $\alpha_g$ is read only in $`\mathrm{rk}_g`$, which we make uniform at a cost of $\varepsilon$ for each group. A closed $y$ repeats exactly when its note and epoch do, or its payment, position and epoch, whether or not it is a dummy's. A release does not read the tip, and repeats exactly when its triple does. So the view is the simulator's on the leak of side $b$, and the lemma applies.

**Step 4: later quantum queries.** Apply Part I before the hop on $`\mathrm{rk}_g`$, for each fixed view, oracle, shuffles, $\alpha$ and $\mathrm{ask}$, with $\mathrm{ak}$, $\mathrm{ow}$ and $\mathrm{mk}$ drawn as secrets. ∎

Since no statement calls $G$, we can also fix $H$ and keep $G$ ideal, which is the model that the design was made for.

**Theorem R2 (fixed hash).** Keep the hypotheses of Theorem R1, but let $H$ be a fixed function and $A$ classical, and let $T$ cover $2^{12}$ calls for each note. As in Section 2 of [the logged ledger's theorems](../systems/logged-ledger-theorems.md), let $\mathrm{prf}$ bound the PRF advantage against $H$ under up to $T$ uniform 32-byte prefixes. Let $W'$ and $`W^*`$ be work factors for collisions of $H$ on 255 bits and on 62 bytes, so that the explicit finders built below succeed with probability at most their time divided by these. The advantage is at most

```math
2\left(4\,\mathrm{prf}+g\varepsilon+T/W'+T/W^*\right)+a^2\,2^{-128}+T^2\,2^{-251}.
```

*Proof.* Let the game halt, testing again at each query, in five cases:

- closed values $y$, $B_g$ or $\mathrm{cm}$ of two origins agree;
- two calls of the last game below agree on 62 bytes, or for names on 255 bits;
- a witness, mint or Give of $A$'s computes one of those closed values;
- a call of $A$'s holds an unshown stub, or a key of $G$ (a seed, a root, or a host, plan or release key);
- two honest locators, or two honest 32-byte random values, agree.

We follow the probability that $A$ gives a chosen output or the game halts, so that halts are paid for only at the end. First replace $G$ under those keys by random values, and drop the honest witnesses. Then replace, in turn, $H$ under $\mathrm{ke}$; $P$ under $\alpha$; $H$ under $\theta$, $\beta$, $\mathrm{nk}$, $s$ and closed $\mathrm{rcm}$; and $H$ under closed $\mathrm{ow}$ and $\mathrm{mk}$. An $\mathrm{ow}$ has 64 bytes, so its first 32 serve as the prefix, and the reduction draws the others itself. Last, plant each closed $y$, $B_g$ and $\mathrm{cm}$ as $H$ of a fresh random value under an unused tag.

Now a witness that computes a closed value gives a collision with its planted preimage. So every halt is a collision, a guess or a repeat of honest randomness, and we need no assumption on preimages. Each $\mathrm{pk}$ is computed from uniform words. The one key cycle, in which a proof's randomness hashes its witness, lies inside $G$. ∎

The levels of that Section 2, divided by $\sqrt2$ as there, give $W'=2^{127}$ and $`W^*\ge2^{239.5}`$. The term $2T/W'$ is linear in $T$, so it exceeds $T^2\,2^{-251}$ until both reach $1/2$ at $T=2^{125}$. At the $T=2^{88}$ of Part IV [it is](../../code/zero-knowledge/privacy-game-proofs/bounds.py) $2^{-38}$.

For a later reader we expect the same bound with the last term of Theorem R1 added. There $\mathrm{prf}$ and $\mathrm{prp}$ would be taken against quantum attackers with classical queries, which [Zhandry](https://eprint.iacr.org/2012/182) calls standard security.

### III.5 Memos in band

Under switch M the memo parts deliver the notes, in the format of Appendix A of [the design](../systems/logged-design.md). An account's viewing root now gives eight KEM key pairs, and two keys for sending, $\mathrm{ok}$ and $\mathrm{og}$. An address gains one of the eight keys $\mathrm{ek}$, and a word $\mathrm{sa}$ of its own that ties a part to this address among all that share the key. Each plan draws 16 random *plan bytes*.

- A payee's part holds a KEM ciphertext $\mathrm{ct}$, whose randomness comes from $\mathrm{og}$, the address, the plan bytes and the position. Masks derived from the shared secret hide the locator, the value and the text, and the note's $\mathrm{rcm}$ is derived from that secret too. A filler's part is made for a throwaway key.
- Part 0 belongs to the rest. It shows the plan bytes, and hides $w$ and the payer's records under masks derived from $\mathrm{ok}$ and the root. The rest's $\mathrm{rcm}$ comes from $\mathrm{ok}$, and the plan bytes serve as the locator of its address.

A sealed slot's opening is a pointer, made of a txid and an index. Take runs the design's *trial* there, which decrypts the part, recomputes the note and compares its $\mathrm{cm}$ with the one on chain. The note must be new to the wallet, and its locator must be that of the address named. Part 0 has a trial of its own. An open slot's opening adds the value, the text and the KEM's randomness.

The device now rebuilds the parts, but its rule on transparent coins stays off. We assume a screen that can show every value, cap and address fingerprint, so that its test reads only the transparent part and the list of texts. The plain wallet takes $N=\max(n,k+1,2)$, at [1,676 bytes of memo](../../code/zero-knowledge/privacy-game-proofs/sizes.py) per action, whereas the specified wallet ignores $k$. Line 81 of [the game](privacy-game.md) gives $k\ge o$ on each side, so $N\ge o+1$ leaves output 0 for the rest, and $N\ge n\ge i$ leaves a position for each input. The memo has more cells than were asked for unless $N=k+1$. Three more things are not served: a text that the device's screen cannot show, an $N$ above about 2,100, which would not fit in a block, and the Give of a mint, whose delivery we do not model.

Memos add two rows to the table of III.3, and two clauses.

| Row | Cause | A play that tells the sides apart | Clause |
|-|-|-|-|
| 7 | A wallet's addresses share eight keys | As in II.5, $\mathrm{ek}$ repeats one time in eight on one side | Shared keys |
| 8 | The device refuses a text that it cannot show, if there is such a text | Pay a sealed slot with that text / an ordinary one. Side 0 fails | Text |

- **Shared keys.** As in II.5, counting the new address.
- **Text.** For each $u$ seen or named, counting the new query, the device can show all its texts in $K_0$ exactly if it can in $K_1$.

The design specifies no repair for row 7. Its Appendix C sketches one-use addresses that cannot be linked, but in that sketch anyone who holds an address can find the payment made to it.

**Theorem R3 (logged design, memos in band).** Model the KEM by random oracles $\mathrm{Gen}(\text{seed})=\mathrm{ek}$ and $\mathrm{Enc}(\mathrm{ek},x)=(\mathrm{ct},\kappa')$, and an oracle $\mathrm{Dec}(\text{seed},\mathrm{ct})$ that inverts $\mathrm{Enc}$ under $\mathrm{Gen}(\text{seed})$ and is random elsewhere. Seeds, the randomness $x$ and the shared secret $\kappa'$ have 32 bytes. Keys and ciphertexts each have a fixed width of at least 96 bytes, and every $\mathrm{ek}$ passes the key test. Take the hypotheses of Theorem R1, with $q'$ counting queries to these oracles too. Under its clauses, *Shared keys* and *Text*, its bound holds.

*Proof.* We follow the proof of Theorem R1. The leak gains which seen addresses share a wallet, and the texts of open slots. By *Text*, the bit that Plan passed is still common to both sides.

The simulator draws eight strings $\mathrm{ek}$ for each class of addresses. It makes real parts for the open slots, and draws part 0 and the parts of sealed slots and fillers uniformly. This is right as long as each plan's 16 bytes are new, and since they are the locator of the rest's address, the term in $a$ covers a repeat. Calls to $\mathrm{Gen}$ and $\mathrm{Enc}$ join the bad events. An open slot's keys and $\mathrm{rcm}$ count as shown when its KEM randomness is.

It remains to answer a Give without the KEM's seeds. If the trial's $\mathrm{ek}$ and $\mathrm{ct}$ belong to a call to $\mathrm{Enc}$ that $A$ made, or that was made for an open slot, the simulator reads the shared secret from that call and runs the trial. Every other trial runs on a shared secret that $A$ has not seen, or for part 0 on $\mathrm{ok}$ and the root, and the simulator lets it fail. To see that the real wallet agrees, suppose first that the pointer of such a trial leads to an honest output. The core hashes the parts, so the part is the one that the payer made. Then the trial either gives the wrong locator or $\mathrm{cm}$, or gives a note that was already taken when the payment landed. At any other output, the right $\mathrm{cm}$ would mean that $A$'s witness held the trial's $\mathrm{ow}$. We count that value as closed, so this is a bad event.

In Step 4, each newly reprogrammed point holds a secret: a KEM seed, KEM randomness, a root, the host key from which fillers draw their bytes, $\mathrm{ok}$, $\mathrm{og}$, or a key derived from the shared secret of a sealed slot or filler. ∎

The argument about Give leans on two features of the game. The challenger delivers each sealed note the moment that it lands, and a wallet is reminded of every note that it has taken. A wallet that accepted a pointer to a note that it already held would tell $A$ the payee and the value.

For a real KEM we have a sketch, along hop 2 of Section S8 of [the supplement on pruning and wallets](../systems/logged-ledger-theorems-pruning.md) and Lemma 4 of [the last step of the privacy theorems](privacy-theorem-last-step.md). It uses the KEM assumptions of Section 7 of [the logged ledger's theorems](../systems/logged-ledger-theorems.md). These are correctness, spread ciphertexts, IND-CCA, wANO-CCA and WCPR-CCA, the last of which says that a ciphertext made for another key decapsulates to a pseudorandom string. Only correctness is evaluated there, for ML-KEM. For a later reader they must be read as in the Assumption after Theorem S7.5 of that supplement.

### III.6 Levels, and what is hidden beyond the game

Again the leaks need no strong attacker. All eight rows give a win with U, D and N off. Where $A$ needs to see that a version failed, a Build of kind none shows it. In place of a dropped upload, as in row 4, $A$ has a block built and leaves it unmined. By lines a and b of III.3, the specified wallet loses even *note privacy*, the special case of the game in which $A$ reads a single payment from its block. A wallet that lends its plans to a hired prover would lose at level D.

In two respects the plain wallet hides more than the game asks, because Theorem R1 holds without J2 and J3.

First, proving a payment again in another epoch does not reveal how many inputs it has, so J3 is not needed. A dummy's nullifiers change with the epoch just as a note's do. The price is an input position in each of the $N$ actions.

Second, spans are often shorter than windows. Take $E=2^{15}$, and let one note be spent by versions of two payments, in adjacent epochs. The game allows a scheme to link them. Here the note does not link them if the earlier has $p=0$ and no other version shows that note. At $E=4096$ nothing is gained, since spans meet whenever windows do.

### III.7 Real proofs: two sketches

The box does two things that a real proof system must earn. It hides the honest witnesses, and it makes $A$ hand over its own. [The logged ledger's theorems](../systems/logged-ledger-theorems.md) have a tool for each, for the design's interactive oracle proofs compiled with $G$. Their hypothesis (Z1) says that a proof's messages can be simulated from its statement, ports and challenges, and their Theorem M extracts $A$'s witnesses even beside simulated proofs. We see two routes from there to the game, and each has gaps.

**Directly.** Step 1 needs that $A$ cannot show a closed value in a bundle of its own. Lemma S7.2 of [the supplement on pruning and wallets](../systems/logged-ledger-theorems-pruning.md) proves this for the names $a_g$, which appear on a valid chain only with the core of a release. For nullifiers and commitments we would run its proof again. We simulate the honest proofs by (Z1), make the hops of Theorem R2, and apply Theorem M to all groups of the bundles whose core was never shown. Much as in that lemma, each side adds further $\mathrm{prf}$ terms and

```math
\varepsilon_M+T/W_d+T^2\,2^{2-8d}.
```

Here $\varepsilon_M$ is the error of Theorem M, and $W_d$ is the work factor for collisions on digests of $d$ bytes.

The gap is a failing Build, which reads the wtxid and the true length of releases that have not been shown. The simulator of III.4 draws the wtxid early and sets it in $G$ later. But hypothesis (Pg) of Theorem M allows $G$ to be programmed only at the challenges of proofs. So the block prover must decide its refusals without the wtxid and on worst-case lengths, as it does in Section I.1 of [the last step of the privacy theorems](privacy-theorem-last-step.md). Part V follows this route further, with a Build of that kind.

**From Theorem B.** The design has a privacy theorem of its own, Theorem B of [the logged ledger's theorems](../systems/logged-ledger-theorems.md), whose proof is itself a sketch. It compares the ledger, with memos in band, to an ideal functionality. A *user* there is the party that drives the honest accounts. By the theorem's Corollary, two users whose leaks and visible behavior have the same distribution are at most $2(\Delta+\varepsilon)$ apart, in the notation of that page. So we could take the game's two sides as the two users, and translate each move into the functionality's.

The functionality has its own vocabulary. It marks each secret from the start as *open*, which may be disclosed, or *closed*, which never is. Show discloses an address, and Tell a note's opening. Scan lists an account's notes, and Post adds a block. Its Take, Seal and Publish are the block prover's moves, which take in an upload, make the block proof and hand out the result.

| In the game | In Theorem B |
|-|-|
| A new wallet | A newly named account, closed, with closed decapsulation keys |
| Addr | Addr with $\mathrm{sa}$ open, and Show if the move is seen |
| Pay | A closed Plan, with $\mathrm{rcm}$ open at the open slots, and then Release and Tell |
| An unseen version | A Release on its old tip, delayed until a Build passes, and then Take, Seal and Publish |
| Give | Scan, cut down to the address and pointer named, less the notes of earlier Gives |
| Block | Post |

This translation has four gaps.

1. A Build of kind none needs Tell, which works only on a plan whose release has already leaked. That leak includes its anchor, fee and inputs, which the game has not matched.
2. A block prover that reads the wtxid must publish first. This reveals forms that a failing Build does not enter in the books.
3. The functionality's Release refuses expired anchors and low fees, which loses as in lines d and e of III.3. And none of its moves shows the KEM's randomness, which an open slot's opening holds.
4. We have not shown that the two leaks have the same distribution whatever the functionality's simulator answers, as the Corollary requires.

For a later reader this route would also need Theorem S7.5 of [the supplement](../systems/logged-ledger-theorems-pruning.md) and Lemma 8 of [the last step](privacy-theorem-last-step.md). Both are sketches, under the Assumption that follows Theorem S7.5.

### III.8 The second stage

In the design's second stage, a *merge proof* vouches for up to four children, which are groups or other merge proofs, and replaces their proof bodies. A child can later be *cut* out, leaving only a digest called its *label*. In an ideal box, merging needs no new clause, once *Same anchor* also covers Builds of a merge, which show each core's anchor.

We put the switch between the stages, which is a change of branch, inside block 0. The second stage has no encrypted witness, so the ports $\nu$, $\mathrm{tg}$ and $\mathrm{ce}$ go.

A Build of a merge tests its inputs as in Section I.1 of [the last step of the privacy theorems](privacy-theorem-last-step.md). It runs the tests in the sorted order below, not in the order named, because the rule on transparent coins can depend on order. Those tests read kinds, sizes and worst-case lengths, the rules on form, nullifiers and transparent coins, and the box, so Step 2 of III.4 covers them. It fails if two inputs hold the same bundle. Otherwise it sorts them, breaking ties by their bytes, and fills merge proofs four at a time, under Merkle roots of its own (Section S8 of [the supplement](../systems/logged-ledger-theorems-pruning.md)). A Build of a block may do the same before it makes the block proof, by any fixed rule that reads only $A$'s strings and, of the versions named, their triples, kinds, sizes and sorted order, so that a failure shows no position. Both kinds take merged uploads as strings too. On both sides alike, a merge refuses a tree of more than 16 levels or about 1,740 groups, the limits in [the logged ledger's theorems](../systems/logged-ledger-theorems.md), and anything that is already under a block proof.

In the box, a merge proof has a length fixed by its type. It shows all its inputs, even those that were cut, and passes exactly if its uncut children do. A block proof over merge proofs verifies as in III.1, for the groups that are uncut under them: each has a record, and the names on chain are the names of that record's ports. Anyone may merge, cut, put proofs side by side, or reunite two cuts of one tree, and a cut child may carry any label.

With *Same anchor* applied to merges as well as blocks, Theorems R1, R2 and R3 hold by the same steps. The design's rule 4 says that the proofs of a valid block cover each of its groups exactly once. So each group still has a record on its whole core, with ports that match the names on chain, and Step 1 stands. Build is still a function of the bytes that it is given. In Theorem R2 the hop on $\mathrm{ke}$ goes, and $`4\,\mathrm{prf}`$ becomes $`3\,\mathrm{prf}`$. All eight leaks remain. In particular, row 5 and line f of III.3 show that the design gives up [the goal that released proofs be unlinkable](../../goals.md#r18).

This says less about merging than it may seem to. The two sides of a Build name the same strings, Build has no clock, and $A$ already holds the uploads that were dropped. So the game never tests what is revealed by the shape of a tree, its batches, the times of arrival or the labels of cut children. Proposition S8.2 of [the supplement](../systems/logged-ledger-theorems-pruning.md) is about those. The game's syntax has no room for mergers and block provers that work to a clock, in either stage, or that use Merkle roots kept by another party. And our model leaves out a switch whose date is set after genesis, which Section I.7 of [the last step](privacy-theorem-last-step.md) sketches for Theorem B.

### III.9 The flat design: a sketch

The logged design extends [the flat design](../systems/flat-design.md), which has no merging and whose device makes an ordinary signature. We take its format from Sections 3 and 5 of [the flat ledger's theorems](../systems/flat-ledger-theorems.md). It too loses the game, and we expect that six clauses suffice for a plain wallet with opaque memos.

The timing, the dummies and the uniform shuffles are as in III.1, and anchor and stub stay on chain. We take the same plain wallet and the same order in a block. Names keep 254 bits and commitments 57 bytes. The rest goes to one address that is never shown, and with opaque memos we give it a fresh $\mathrm{rcm}$. So two of the device's rules are off: it derives neither the memo's cells nor the change's $\mathrm{rcm}$. The design treats the transparent pool as an interface, and we assume one with the properties that III.1 lists. One proof covers the whole bundle, there are no mints and no Ask, and any fee $f>0$ is allowed.

In place of the blinded key, the proof carries the signature encrypted under a random key, which is itself wrapped under secrets of the inputs. So the term in $\varepsilon$ goes, and the proof of Theorem R2 would replace $H$ under that key last.

Of the leaks in III.3, rows 1, 2, 4, 5 and 6 stay, and row 3 goes with the minimum fee. Two are new.

**Sizes.** Consensus requires $N\in\lbrace2,4,8,16\rbrace$, so the leak in line a of III.3 can no longer always be padded away. For $n\le15$ the wallet can take the least allowed $N\ge n+1$, which hides how the slots split into inputs and outputs. This moves a payment with two inputs and a payee from $N=2$ to $N=4$, and with the design's memos from 2.1 to 4.6 kB on chain with ML-KEM-768, or from 2.6 to 6 kB with ML-KEM-1024 (Section 7 of the flat ledger's theorems). But a Pay with 16 inputs / 16 sealed outputs fails on side 1 alone, which has no room for the rest. No $n>31$ is served, and since $N$ fixes the memo's length, neither are memos of other lengths. As in III.2, $f=0$, old anchors and epochs past the last proof type are not served either.

**Addresses (row 9).** An account has $J$ addresses, a number fixed at genesis, and our wallet hands them out by a counter. Address 0 takes the rest, so Addr has $J-1$ to give. Call Addr $J$ times, for an address of Alice's / of a new wallet each time, and side 0 runs out. This is also a loss of service, against S3.

Each of the two needs a clause.

- **Fit.** A payment has $i\le16$ and $o\le15$ in $K_0$ exactly if it does in $K_1$.
- **Count.** In each book, each wallet is asked for fewer than $J$ addresses.

The proof of Theorem R1 should then carry over under *One owner*, *Same anchor*, *Year 40*, *Long window*, *Fit* and *Count*.

With memos in band, $k$ is at most 15. Each address has its own KEM key, so row 7 goes, but *Text* stays (item 16 of [the flat ledger's assumptions](../systems/flat-ledger-premises.md)). Here $A$ can copy an honest memo cell into a bundle of its own. The copy delivers a note only if $A$ knows its $\mathrm{ow}$, and so only for an open slot, which is alike on both sides. A real encryption scheme would need SPR-CCA security, under which cells cannot be told from samples made without the key or message (hop 2 in Section 5 of [the flat ledger's theorems](../systems/flat-ledger-theorems.md)).

## IV. What Lean checks

[The Lean development](../../lean/zero-knowledge/privacy-game-proofs/README.md) states [the game](../../lean/zero-knowledge/privacy-game-proofs/opaque/Game/PrivacyGame.lean) at level UDN, for any scheme, and bounds the advantage against a simplified model of each design with its plain wallet. It keeps the delicate parts of the game: a failing Build is not entered in the books, and $A$ may change its bijection with every query. The theorem `late_matching` is the lemma of Part I for the counted queries, and each model's proof treats the failing ones. In this form of the game, malformed strings and negative note values cannot be written, a sorted list is a multiset, and heights are unbounded.

In both models all hashes are one random function, and proofs are records in the proof box of Part I, which $A$ can read. The function is uniform on a finite list of points and 0 elsewhere, and each bound holds for every list that contains some list depending on $A$. The step to a function that is uniform everywhere is on paper. Every run ends after reading finitely many points, each with finitely many values, so by König's lemma all runs together read a finite set of points, and on a list that contains this set the two advantages are equal. The attacker is any tree of classical calls. Later readers, Theorems R′ and R2, the second stage and the flat design lie outside the Lean development.

### The bound

In this part the letters are those of the Lean statements. Hashes take values below $N$, and there are $U$ wallets. The *width* of a query limits the size of what it holds: the slots of a Pay, the members of a Build, a block, the range of an Ask, and the arguments of a call. In the recursive model it also limits the memo, the info and the answer sent to Hear.

**Theorem (`counted`).** Take either model with opaque memos, under all the game's clauses and the model's form of those added in Theorem R or R1, described below. Let the recursive model's signatures be perfectly correct. Suppose that in every run $A$ makes at most $c$ calls to the hash and the box, and at most $n$ queries to the game, all of width at most $w$. Then its advantage is at most $4QZ/N$, where for [the logged model](../../lean/zero-knowledge/privacy-game-proofs/opaque/Counted/LoggedCounters.lean)

```math
\begin{aligned}Z&=14U+n(w+1)^2\left(178+8\left\lfloor\frac{n+4608}{2^{15}}\right\rfloor\right)+4n^2,\\Q&=Z+c(w+1)(w+2)+n(w^2+w+12)+1,\end{aligned}
```

and for [the recursive model](../../lean/zero-knowledge/privacy-game-proofs/opaque/Counted/RecursiveCounters.lean), with $m=\lceil w/4\rceil$,

```math
\begin{aligned}Z&=19U+n(w+1)\left(36w+322m+4\left\lfloor\frac{n}{4096}\right\rfloor+437\right),\\Q&=Z+c(w^2+w+9)+n^2(120w^2+59w+191)\\&\qquad+n(8w^2+21w+2m(w+1)+33310)+17074694.\end{aligned}
```

Lean proves this for general parameters, and we have put in the designs' epochs, lags and group size. Refused queries and empty blocks count towards $n$, and any attacker qualifies if we cut it off where it oversteps. The recursive formula takes heights below $2^{32}$ and trees of depth 29, where the design's block trees have depth 25, because the model has one depth for a block's tree and an epoch's.

For example, take $N=2^{256}$, $U=2^{32}$, $c=2^{64}$, $n=2^{30}$ and $w=2^{12}$, a width that falls short of the recursive design's longest memo, $2^{15}$ words. Then the advantage is at most $2^{-93}$ in the logged model and $2^{-100}$ in the recursive one ([`figure`](../../lean/zero-knowledge/privacy-game-proofs/opaque/Counted/Figures.lean)). Lean states whole powers of two, and [the bounds themselves](../../code/zero-knowledge/privacy-game-proofs/bounds.out) are just above $2^{-94}$ and about $2^{-100.4}$. These figures belong to the models, where every hash and seed has 256 bits and collisions among $A$'s own calls cost nothing. The bounds of Parts II and III pay for those collisions and for repeats among the designs' 120- and 128-bit values. Put Lean's counters in for $Q$, $Z$ and $T$, where $T$ is the logged model's $Q=2^{88}$, and allow one new address for each query, counting those for change. Against a classical attacker, [we compute](../../code/zero-knowledge/privacy-game-proofs/bounds.py) about $2^{-73}$ for Theorem R, $2^{-60}$ for W and $2^{-68}$ for R1 and R3, where the last two add $2^{42}\,\mathrm{prp}$.

A later reader adds the last term of each bound. Take $q'=2^{64}$, the aim of [profile P1](../../conventions.md#profiles-p1-and-p2), and Lean's $Z$ for the number of honest secrets, which is $2^{62.5}$ in the recursive model and $2^{72}$ in the logged one. As displayed, the term is about $2^{-30}$ for R and W, and $2^{-25}$ for R1 and R3. Without the square root (Part I) it is about $2^{-62.5}$ and $2^{-53}$, and reaches $1/2$ near $q'=2^{94.7}$ and $2^{90}$.

The proof of `counted` first plays the game on symbolic terms. It bounds the advantage by $2Q(Z_0+Z_1)/N$, on the hypothesis that $Q$ and $Z_d$ bound the counters of that play on every path of side $d$ (`Recursive.plain` and `Logged.passes_plain`). Then `counted` bounds the counters.

A bound on the advantage does not rule out a wallet that hides by never paying, so Lean also proves that ours answer. Under the hypotheses of `counted`, the probability of a needless failure is at most $8QZ/N$ ([`served_counted`](../../lean/zero-knowledge/privacy-game-proofs/opaque/Counted/Served.lean)). For a wallet that never pays, an example play makes it 1 (`idle_caught`). This covers a seen Addr, Wake, Pay or Redo that passes the wallet's stated tests, as well as Ask in the recursive model and a Build of kind none in the logged one. Other Builds, Give and Block are tested only by example plays on one toy oracle (`long_run`). S1 and S2 lie outside the Lean statements.

Lean also proves that neither model passes the game as it stands. Without *Floor*, an attacker on three wallets, within the other sizes above, has advantage 1 against the logged model, for every value of $`\mathrm{floor}_1`$ from 2 to $10^8$ units ([`floor_needed`](../../lean/zero-knowledge/privacy-game-proofs/opaque/Counted/SureWins.lean)). Without *Ground*, one has advantage at least $1-2^{-218}$ against the recursive model, taken with epochs of two blocks and trees of depth 4 ([`ground_needed`](../../lean/zero-knowledge/privacy-game-proofs/opaque/Counted/GroundNeeded.lean)). A logged wallet that sends a request with each Pay, or resends when woken, loses under all five clauses (`traffic_loses`, at a minimum fee of 20,000 units).

Example plays on the toy oracle test the rest of the definitions. They win once any one added clause is deleted (`plain_rows`, and the theorems named `drop_age` and the like), or once nullifiers ignore the epoch, slots are not shuffled or commitments have no randomness ([`planted`](../../lean/zero-knowledge/privacy-game-proofs/opaque/Game/PlantedFaults.lean)). They also show that each of 28 parts of the game's own clauses is needed, against [a model of the prime design](../systems/prime-lean-checks.md), which keeps Tachyon's layout on the recursive design's proofs ([`needed`](../../lean/zero-knowledge/privacy-game-proofs/prime-opaque/Game/CappedToyHashRuns.lean)). The part that matches the number of slots is deleted together with the bijection.

### How the models differ from the designs

[The recursive model](../../lean/zero-knowledge/privacy-game-proofs/opaque/Game/RecursiveScheme.lean) is built on [the base ledger](../systems/hash-signature-ledger.md). It keeps that ledger's keys, notes, descriptors, ground, trees and timing, and its statements with their witnesses. Lifts are granted by definition. The public tests are arbitrary parameters: any test of $v$, info and memo at Pay, of the chain and its txids at Valid, of a service's answer at Hear, and of the public fields and txids at Build. Ask is the list wallet's, though the prover never uses an answer, and Has compares the pairs, change, epoch, fee and id.

The model drops proofs as strings, note seeds, the fresh words in addresses, one-time keys, the signatures of the transparent section, and the design's own epoch trees and caches. It takes *One owner* and *Ground* as conditions on each book, without the weakening of II.3.

Its wallet is also not quite that of II.1. Take recognizes a repeated note by its address, $\mathrm{rcm}$ and $\psi$ rather than by $\mathrm{cm}$, and Pay skips the test for equal inputs. The proof does not use the uniqueness of nonces, and it lets $A$ record an action item on any words that $A$ has hashed itself, which is how we model mints. A variant of the plain wallet has the specified tests and no such records, and so no mints (`lit_counted`). It adds $2q^2/N$ for collisions, where $q$ counts the oracle points that the run and a collision finder read. The bound on $q$ is a hypothesis, so this variant gives no figure.

[The logged model](../../lean/zero-knowledge/privacy-game-proofs/opaque/Game/LoggedScheme.lean) keeps the device's tests on owner, minimum fee and format, the two independent shuffles, dummies, spans, kept plans and proof types. It has no proof relation, and Release tests its inputs against $L$ directly. It drops names, locators, trees, signatures and the wtxid, and computes $\mathrm{mk}$ by one call. Blinded keys, approval proofs, stubs and encrypted witnesses are fresh random values, so their secrecy is assumed, and there is no term in $\varepsilon$.

Ask and merging always fail. Beyond its tests on proofs, anchors and nullifiers, Valid reads only a bundle's public fields, and neither its txid nor its place in the block. The model keeps J2 and J3, and its *Long window* is a little stronger than ours. It also counts a triple that was made unseen on both sides, once its form is shown.

### Memos in band

[A second form of the game](../../lean/zero-knowledge/privacy-game-proofs/in-band/InBand/PrivacyGame.lean) has switch M, with texts, the number $k$ and pointers, and `counted` ([logged](../../lean/zero-knowledge/privacy-game-proofs/in-band/InBandCounted/LoggedCounters.lean), [recursive](../../lean/zero-knowledge/privacy-game-proofs/in-band/InBandCounted/RecursiveCounters.lean)) and [`served_counted`](../../lean/zero-knowledge/privacy-game-proofs/in-band/InBandCounted/Served.lean) hold for it too. The logged model takes its seven clauses, has $54U$ in place of $14U$, and adds $9c$ to $Q$. The recursive model has the plain wallet only, takes *Own inputs*, *Ground*, *Age* and *Shared keys*, bars payments to the address 0, and has $43U$ in place of $19U$. The width now limits the padded payment, and so $k$, and in the logged model the length of a pointer. Both figures are unchanged.

Encryption is ideal in a stronger sense than in Theorems W and R3, so Lean does not check those. A memo cell is one word. A hidden table opens it to whoever presents a secret that hashes to the cell's key, and a filler has no key. There is no KEM, and there are no masks, formats, lengths of texts, derived randomness, records for the payer, decryption failures or crafted keys. Devices rebuild nothing, and Take is not the specified one. The rest is handed over whole, and neither model has to fill exactly $k$ cells. The recursive model holds least of the memo. Its cell is a fresh name, the same on both sides, which serves as its own pointer and is bound to the payment by an added consensus rule.

Wallets look up the table by an address's public key rather than by its secret, so each `counted` should be read together with [`take_dec`](../../lean/zero-knowledge/privacy-game-proofs/in-band/InBand/KeyOpening.lean). That theorem says that a cell which Take accepts at an ordinary address, neither a change address nor a zero one, does open under a secret key. Even the two together miss some faults in the handling of keys, because the game itself does. If all wallets shared one set of eight keys, for example, each could read the others' memos. Yet every cell would still open under a secret key, and since the game never corrupts a wallet, $A$ would see the same on both sides.

## V. The logged design on real proofs: a sketch from the Lean validator

The direct route of III.7 needs two things of real proofs: that they can be simulated, and that $A$ cannot copy a closed value even after it has seen simulated ones. For one implementation, Lean has forms of both, up to some terms on $H$. [The Lean validator](../systems/lean-validator-trust.md) $V$ checks blocks of the first stage byte by byte, and [its further theorems](../systems/validator-further-theorems.md) add a prover, a simulator and a block prover. Those theorems are about proofs. They do not say that payments are private, since nothing in them hides the ports, and the device's tests lie outside them.

We sketch how they can replace the box in Theorem R2. The result, Theorem J, is for classical attackers and a somewhat altered scheme. It takes two more assumptions, leaves some terms on $H$ without a value, and does not show the service condition S2.

### V.1 What Lean supplies

Theorem 4 of the further theorems, [`hidden`](../../lean/systems/validator-further-theorems/Hiding/HidingStatement.lean), speaks of a *scene*, which is any classical program that queries $G$, requests proofs, and ends with a chain. It may request an approval proof, or the proof of an *octet*, up to eight consecutive groups that have one prover and share a stub. It may also *plant* values, as hashes under an unused tag, just as the proof of Theorem R2 does. A request is served only if it passes a *guard*: it is well formed, its circuit passes a test `ok` on the prover's masks, its ports match the names in its statement, and its witness is valid.

A scene can be run in five *modes*, which lead from proving to simulating. Mode 0 is the real prover. Mode 1 draws the challenges in advance and programs them into $G$, and mode 2 also replaces the hashes of unopened Merkle leaves by random strings. Mode 3 is the simulator, which reads only the statement and ports. Mode 4 also drops the guard's test of the witness.

Let $T$ bound the number of requests, and the number of calls to $G$, counting those of the provers and of $V$. In mode $m$, put

```math
\sigma_m=2\Pr[\mathrm{Shadow}]+\Pr[\mathrm{Stall}],\qquad \delta_m=\sigma_m+(T+1)^2\,2^{-250}+T\,2^{-200}.
```

Shadow is the event that a query to $G$ holds a digest made under a key that was never shown, and Stall is a collision of $H$ on 60 bytes, among the strings whose digests the provers send to $G$ and those that are planted. The theorem has four parts that we use.

- **Hides.** Between modes 0 and 3, the probability of the scene's output changes by at most $\delta_1$ plus its change between modes 1 and 2.
- **Fails.** Every request that passes the guard gets a proof that passes its check, except with probability $\delta_1$ in mode 0 and $\delta_4$ in mode 4.
- **Stray.** Call a bundle a *stray* if it shows a planted value as a $\mathrm{cm}$, or the name of one as a nullifier or an $a_g$, although its core went to no prover. In mode 4, a valid chain holds a stray with probability at most $`T\,2^{-129}+(T+1)^2\,2^{-250}+2^{-110}+\Pr[\mathrm{Short}]+\Pr[\mathrm{Wide}']`$. Short is a collision of $H$ on 255 bits within the run. Wide′ is one on 60 bytes among the strings found by an extractor, which we let rerun the scene on $2^{128}$ tapes.
- **Seals.** Call a block *ready* (the prover's program [`owed`](../../lean/systems/validator-further-theorems/Hiding/Code/GroupProver.lean)) if it passes all of $V$'s tests but those on proofs, with its block proofs counted at their longest. If a block is ready and its proof bodies pass, the block prover completes it to a valid block within $2^{54}$ calls, except with probability $`T\,2^{-128}+T^2\,2^{-250}+2^{-110}`$. Its calls count in $T$, so it must begin by call $T-2^{54}$, and this bound is never below $2^{-74}$.

The last two also hold for a *lax validator*, which tests little in the last block besides its proofs.

These parts alone do not replace the box. Nothing in them says that an honest wallet's requests pass the guard, or that the statements handed to the block prover are $V$'s own, so even a block prover that did nothing could satisfy them. A second theorem, `joins`, supplies three lemmas that close part of this gap, and we assume the remainder (V.3). Neither theorem models the wtxid, the order of a block, the true lengths of proofs or seeded randomness. We alter the scheme to do without these.

### V.2 Changes to the scheme

We start from the scheme of III.1, and add no clause.

**Oracles.** The oracle $G$ is the validator's. The wallet's own calls go to a second oracle $G_w$, which we assume to be independent of it. Provers use true randomness, where the design's device derives its own from its seed.

**Setup** makes the circuit files for one branch, with the numbers of III.1, and then draws the public randomness with which $V$ tests them. Everything fails unless $V$ accepts the empty chain, each circuit passes `ok`, the digest of the approval proof's circuit has 32 bytes, and a size test `Roomy` holds, as it does at these numbers. Valid is $V$, and Has and Take read the chain as $V$ parses it.

**Plan** keeps its tests. It also demands signed data in $V$'s format, a test that never reads the anchor or fee. It sets the cap to 0 past the first group, and requests each approval proof once.

**Release** requests one proof for each triple and octet, on the statements that $V$ would derive from the core and the blocks below $l$. Paths and gaps come from the parsed chain, and all answers are kept. As in III.1, it makes no test of the minimum fee, whereas the prototype's prover [refuses](../../code/systems/validator-further-theorems/prover.out) $f=0$, as in line d of III.3.

**Build**, at height $t$, sorts by fee band and then by txid in place of the wtxid. It fills the lists for the block proofs up to their caps, lays out the block and computes its header. It fails unless all of the following hold.

1. Each anchor has $`t-4096<l\le t`$, and the txids differ.
2. Each upload's stubs have 420 bytes for each octet and 180 for each approval proof that its core counts.
3. Each of the block's twelve byte columns is under $2^{28}$ bytes, and before any block proof is added, the block parses to the uploads' cores.
4. Each upload, alone in a block, is ready for the lax validator, and its proof bodies pass their checks.
5. The whole block is ready.
6. The block prover makes fewer than $2^{54}$ calls, and $V$ accepts its block.

Plan, Build and the format of uploads are not in Lean. A failing Build still reads the signed data of unshown versions, and their order. That does no harm, because these are either matched by clause P or drawn by the simulator when the payment is first named.

**Service** suffers a little. The validator has two proof sizes where the design has three, so one decade pays for a larger proof, and the last size still serves $e\le512$. A block proof [counts at its longest](../systems/validator-further-theorems.md), 172 kB of the block's 4 MB. So a block holds at most 23 of them, against the design's 64, and has 3.83 MB left beside one. An info holds at most 255 transparent inputs and 255 outputs, and a prover may fail, with probability at most $\delta_1$.

How many groups a list or a block can hold, and so the largest $n$, depends on the circuit files, and the sketch does not fix it. [Tests](../../code/systems/validator-further-theorems/closer.out) run the block prover on lists of up to five groups.

### V.3 Theorem J

The three lemmas of [`joins`](../../lean/systems/validator-further-theorems/PrivacyJoin/JoinStatement.lean) are facts about code, with no game and no probability. Let `Roomy` hold, let $G$ be any total function, let $V$ accept $L$, and let cores be in $V$'s format.

- **L1 (requests pass the guard).** Take a core whose anchor is at most the next block's height, and whose epoch $e$ is served by a proof type that passes `ok`. Its octets pass the guard of mode 4, with any ports that are in format and match its names. A witness that is valid under some roots becomes valid under $V$'s when it is given the paths and gaps of $L$, provided that each real input was born below $l$, claims its true epoch of birth, and has no nullifier published from that epoch to $e-1$.
- **L2 (words can be swapped).** A block that is valid or ready is *fresh*, which means that it shows no nullifier of an epoch in which that nullifier was already published. Replace a ready block's nullifiers, change commitments and stubs by others of the same lengths, and recompute its header. The result parses to the same bundles but for these words. It is ready if it is fresh, and for the lax validator it need not even be fresh.
- **L3 (the statements are the validator's).** The statements that a ready block hands to the block prover are those that $V$ derives from its cores, with its stubs. A statement determines its core, a well-formed bundle has a core in format and statements with the right txid, and stubs that pass have the lengths above. Lean adds a few more such facts on formats.

From the validator's safety theorem, `joined`, we also use that $V$ is a program that calls $G$, and that a chain which it accepts parses (`Reals` and `Always`). The two assumptions that remain are these.

- **L0 (honest releases are well formed).** Take a release of a plan that passed, with $`0\le f\le w<2^{51}`$ and $e\le512$, whose words are either true or planted. It is well formed, names the branch, and has ports that are in format and match its names. If its words are true, then $`\mathrm{rk}_g`$ passes the approval proof's guard, and for any epochs of birth below 4096 the host's witnesses are valid under some roots. Also, $V$ accepts a bundle only in a block $`t<l+4096`$.
- **L4 (running time).** The number $T$ bounds the worst-case work and calls of each whole run below, in every mode, including Setup, $V$, the provers, the trees and the device. It counts $2^{12}$ for each note or position, $2^{54}$ for each of the $q$ Builds, and $2^{54}$ more.

The last sentence of L0 follows from the inner lemmas `run_ok` and `ledgerV_ok`. In [a test](../../code/systems/validator-further-theorems/relation.out), the witnesses of all 24 groups that the prototype's wallet proved were valid in the sense of L0.

The sketch passes through three games: the real game $\mathsf{X}$, a game $\mathsf{Y}$ that delays its proofs, and a game $\mathsf{Z}$ that plants the closed values. Each becomes a scene once its other randomness is fixed, and so it has the terms of V.1. We average those terms over that randomness, and take the largest over both sides and both outputs.

**Theorem J (real proofs; sketch).** Take the scheme of III.1 with the changes of V.2, and assume L0 and L4. Let $H$ be a fixed function, $G$ and $G_w$ random oracles, and $A$ classical. Under the clauses of Theorem R2, the advantage is at most the bound of that theorem plus

```math
T\,2^{-125}+(T+1)^2\,2^{-246}+2(\gamma+3\sigma+\pi).
```

Here $\gamma$ is the absolute change in the output probability of $\mathsf{Y}$ between modes 1 and 2. The term $\sigma$ is the largest of $\sigma_1$ for $\mathsf{X}$, $\sigma_1$ for $\mathsf{Y}$, and $\sigma_4$ for $\mathsf{Z}$. The term $\pi$ is $\Pr[\mathrm{Short}]+\Pr[\mathrm{Wide}']$ for $\mathsf{Z}$, as a scene that runs the block prover itself and ends with its chain.

These three terms measure the pseudorandomness and collision resistance of $H$ inside particular games, two of which hold the witnesses. For each scene, the theorem [`hide_games`](../../lean/systems/validator-further-theorems/Hiding/HideGames.lean) bounds $\gamma$ by a sum of PRF advantages against $H$ behind fresh 32-byte keys, with one advantage for each request, over the $2^{19}+2^{10}$ salts of its leaves. It bounds $\Pr[\mathrm{Shadow}]$ by two such advantages plus $(2^{29}+1)T^2/2^{480}$, where testing for the event takes $2^{29}$ hashes for each request. Stall, Short and Wide′ are collisions on parts of the output of $H$. The Lean theorems give none of these terms a value.

We can price $\pi$. As in [the validator's Corollary 2](../systems/lean-validator-trust.md#from-a-reduction-to-bits), with at most $T/4$ reruns on average, $2\pi$ is at most about $`T\,2^{-126}+T^2\,2^{-240.5}`$. That [reaches](../../code/zero-knowledge/privacy-game-proofs/bounds.py) $1/2$ near $T=2^{119.7}$, before either stated term does. The time priced there also covers the finder's decoding, at $2^{57.2}$ steps for each block proof and under $2^{91}$ in a run. This raises the first of the two terms by about $2^{-69}$ for each block proof, and by at most $2^{-35}$. Finally, since L4 makes $T$ at least $`(q+1)\,2^{54}`$, the added sum is never below $`(q+1)\,2^{-71}`$, and at $W'=2^{127}$ the term $2T/W'$ of Theorem R2 is never below $`(q+1)\,2^{-72}`$.

*Proof sketch.* As for Theorem R2, we let the games halt and pay for the halts at the end. We keep that proof's halts, read on the game's own calls, except for those on $A$'s witnesses and on stubs. In their place we halt at a bundle whose core is unshown and which shows a closed $\mathrm{cm}$, or the name of a closed $y$ or $B_g$. The bundle may be on $L$, or be a string of the current Build that passes alone. We test at each call of $G_w$, once a block has joined $L$, and once a query's words have been made, with the values $y$ up to epoch 513. The test always comes before any request, landing or answer.

**Delay the proofs.** In mode 0, move from $\mathsf{X}$ to $\mathsf{Y}$. This game has the halts, replaces $G_w$ under secret keys by random values, and requests each proof only when it is first shown. Draw the prover's randomness for each request in advance. Since $G$ is one fixed function, and the statement and witness are fixed by the plan, the triple and the blocks below $l$, a proof made late then equals the one made early. To decide whether a Build fails, $\mathsf{Y}$ first runs tests 1 to 5 on a mock block. There each unshown triple has blank stubs and the least unused words as nullifiers and change, its proofs go unchecked, and freshness is tested apart, on the true nullifiers and with repeats inside the block. By L2, used in both directions, the verdict is the same.

Short of a halt, Steps 1 and 2 of III.4 hold, by L0 to L2 and with the new halt in place of the box's records. So a version of $\mathsf{X}$ fails only on Plan's bit, on $e$ or because the prover fails, and otherwise it passes its check, by L0 and L3. This move costs $\delta_1$ for $\mathsf{X}$, by *Fails*.

**Simulate them.** As the scene's output we take "$`A`$ outputs $b'$ or the game halts" on one side, and "$`A`$ outputs $b'$ with no halt" on the other. By *Hides*, going to mode 3 costs $\gamma+\delta_1$. All requests have valid witnesses, so mode 4 is the same game, and neither the guard nor the simulator reads a witness there.

**Replace the hashes.** Make the hops of Theorem R2, from the one on $\mathrm{ke}$ onwards. The first makes $\mathrm{tg}$ and $\mathrm{ce}$ uniform, and after it nothing reads the witnesses. The reductions now run the simulator, $V$ and the block prover, which L4 counts. The last game is $\mathsf{Z}$, in which the closed values are planted.

**Pay for the halts.** Let $\mathsf{Z}$ also halt if a request gets no proof that passes its check, or if test 6 of a Build fails, and let it end at its first halt. By L0 and L1, requests pass the guard, so by *Fails* the first costs $\delta_4$. If test 6 fails, the block was ready, by L2, and its proof bodies passed, on the statements that L0 and L3 give. We pad the scene so that this run of the block prover begins at call $T-2^{54}$, and use *Seals* once.

The halt on a bundle with an unshown core now finds a stray, since by L0 and L3 no prover was given that core. If the stray is a string of a Build, we give it a block of its own, by *Seals* for the lax validator. Either way we use *Stray* once. Each side has now paid $\gamma$, three terms $\delta_m$, *Seals* twice and *Stray* once, and the two sides' total lies within the stated sum.

Short of a halt, $\mathsf{Z}$ reads only the leak. It draws a payment's signed data when the payment is first named, and only shown triples land. If one of the two late halts ends it, we count that last query. The late-matching lemma then applies as in III.4. ∎
