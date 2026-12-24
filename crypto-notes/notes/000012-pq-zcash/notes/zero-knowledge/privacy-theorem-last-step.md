# The last step of two ledger privacy theorems

A privacy proof by game hopping ends with a sentence that is easy to wave through: the last game is the ideal world. For a shielded ledger whose blocks are built by the attacker, that sentence is a theorem of its own. The last game compares bytes, while the ideal world compares *symbols*, which say what a value is ("the nullifier of note $o$ in epoch $f$") without giving its bytes. When do the two agree?

Here is a small case. Alice asks whether one of her notes (shielded coins) is still unspent. In the last game her wallet looks for the note's nullifier on chain. In the ideal world a trusted party looks up whether a payment of hers that spends the note has been mined. The answers differ if the nullifier reaches the chain in some other way. Another honest nullifier might happen to equal it. Or the attacker might copy it, from a payment that Alice has broadcast, into a transaction of its own, and get that accepted.

We list such accidents, call them *stops*, and end the game at the first. Up to that point an invariant keeps the two worlds in step, move by move. The argument never uses the soundness of the ledger's proofs, which is needed only to show that stops are rare. It changes nothing in the protocol and adds nothing to the stated privacy bound, which already has a term for every stop.

This page takes the step for two of [our ledgers](../../11-designs.md). The [flat design](../systems/flat-design.md) has no recursion: validators derive every proof's challenges from digests kept on chain. Part II (Sections II.1 and II.2) proves its last step, for one format and fixed timing, as Theorem II.

The [logged design](../systems/logged-design.md) adds a signing device that proves, in its *first stage*, and then lets anyone merge proofs, in its *second stage*; the upgrade between the two is the *switch*. Its honest mergers handle proofs that the attacker sees late or never, so the ideal world must predict their answers without having the bytes. Part I (Sections I.1 to I.7) gives a model that does this, and proves its last step on one set of rules, as Theorem I. Section I.7 sketches how it carries across scheduled upgrades that keep the ledger's timing and its room for notes. Oracles are ideal throughout, and attackers are classical except in the sketches of I.6.

## The step

The privacy theorem is called Theorem B both [for the logged ledger](../systems/logged-ledger-theorems.md) and [for the flat one](../systems/flat-ledger-theorems.md). It compares two worlds. In Real, an environment $\mathcal{Z}$ drives the honest wallets by *moves*, and plays everyone else. In Ideal, a functionality $\mathcal{F}$ keeps the wallets' secrets, and a simulator Sim writes every byte that $\mathcal{Z}$ sees, knowing only a listed leak. The theorem bounds the distance between the worlds by $\Delta+\varepsilon$.

Its argument leads from Real through hops (0) to (5), or (1) to (5) for the flat ledger, to a last game $\mathsf{L}$ in which hidden values are uniform. The hops and some of the stops cost $\Delta$. The other stops, called *halts*, cost $\varepsilon$. We take the hops and these bounds from the two theorems' pages, with the simulation, extraction and correct circuits on which they rest. For the logged ledger the hops and bounds are themselves a sketch, and so is its Theorem B. What remains is to show that $\mathsf{L}$ and Ideal are identical until a bad event, in the manner of [Bellare and Rogaway](https://eprint.iacr.org/2004/331).

Both results are about the models stated here, which fix the tests that wallets and mergers make and what those tests read. A real wallet can leak more than the models list, for instance by making other tests. The proofs are on paper, and the appendix lists toy programs that run parts of each model.

## I.1 The model

In Part I, sections with plain numbers, such as Section 3, are those of [the logged ledger's theorems](../systems/logged-ledger-theorems.md), whose notation we use; the appendix matches it to the design's own page. S1–S5 are in the supplement on [soundness](../systems/logged-ledger-theorems-soundness.md), S6–S8 in the one on [pruning, wallets and privacy](../systems/logged-ledger-theorems-pruning.md), and S9–S11 in the one on [the stages](../systems/logged-ledger-theorems-stages.md).

### The ledger in brief

Section 3 specifies the ledger and S7 the wallet. $G$ and $G'$ are random oracles, $H$ is a fixed hash with a tag for each use, and a *name* is a 32-byte hash of a 64-byte value. $T$ bounds the work of a run. The validator V has rules V1 to V12, and a rule (Tr) for the transparent pool of public coins. A *branch* is the set of rules in force between two upgrades.

**Addresses.** An account has a viewing root $vr$, and a digest $kd$ of its *policy*, which lists its keys $vk$ (each the image of a secret $ask$) in numbered *seats*, and a threshold $t$. An address comes from a *locator* $lb$. With $vr$, the locator gives a blind $bl$, a nullifier key $nk$, a secret $sa$ and the index $i$ of one of eight KEM keys $(dk,ek)$. The payer needs the address's *string* $(par,pk,ek,lb,sa)$, whose fingerprint is $fp$. Here $par$ names a wallet format, and $pk$ hashes $nk$ with the blinded policy $ak$.

**Notes.** A note of value $v$ has an owner field $`ow=H_{\mathrm{ow}}(rcm,pk)`$, and its commitment $cm$ hashes $ow$, $v$ and the note's origin $(\psi,j)$. Its nullifier $nf_f$ changes with the *epoch* $f$, a fixed run of blocks. It is the name of a value $y_f$, whose key $mk$ comes from $nk$, $rcm$ and the padded commitment $cw$. The nullifiers inserted in epoch $f$ form the set $`\mathcal{N}_f`$. A note is *live* on a chain if it was made there, in some epoch $\beta$, and $`nf_f\notin\mathcal{N}_f`$ for all $f\ge\beta$. Miners create notes by *mints*, which are paid to a *handle* $(ow,iv')$.

**Bundles.** A transaction, or *bundle*, has $n$ *actions*, each with an input, an output and a memo *part*. Unused inputs are *dummies*, whose nullifiers come from a key $s$ drawn at some try $tr$, and unused outputs are *fillers*. Actions are proved in *groups* of two. Group $g$ shows the name $a_g$ of a hash $B_g$, which commits to its inputs and a running balance under a blind $\theta$. The *list* $(a_g)$ determines the outputs' $\psi$.

**Paying.** The *host*, the computer that proves, turns the user's *intent* into a *plan*, a payment laid out for approval, with txid $m$. If it spends notes, each of $t$ signing *devices* replies with an *approval proof* on $m$ for a commitment $rk=\mathrm{Com}(vk;k)$, and the host makes up the number to $R$ with throwaway keys. It then picks a fee and an *anchor* $l$, a past state of the chain with note root $rt_l$ and history digest $hist$, and proves the groups in *octets* of up to eight. The result is a *release*. A proof's round digests $d_i$ are its *stub*, and its challenges come from queries $q_i$ to $G$ that contain them. A bundle's *core* is the portion that proofs read. In the first stage, a group's proof also carries an *encrypted witness* $(\nu,tg,ce)$, under a key $ke$ that only its prover knows.

**Merging.** Mergers pass around *objects*, which hold bundles and their proofs. A merge proof has *slots*, each filled by another merge proof or by a *content*, which is a group's proof with its approval proof, if any. A slot refers to what fills it by a hash, the *label*, which remains if the slot is *cut*. What fills an uncut slot is also called *live*, and a merged group's proof keeps only its stub and its *head*, the opening of its first digest. The *tops* are the proofs that fill no slot. A *batch* of merge proofs shares Merkle roots, and anyone can serve as their *keeper*.

**Scanning.** Part $J>0$ holds a KEM ciphertext $ct$. Its key $ss'$ unmasks three zero bytes and the payee's locator, which tells the wallet the address. With a digest $dg$ of $ct$ and that address's string, $ss'$ gives a key $ss$, which unmasks the value and memo text and gives $rcm$. Part 0 serves the payer. It holds a nonce $iv$ and, masked, the *send records* $sr$ and the change before the fee, $w$. Their digest $\eta$ gives the change's $rcm$, under an account key $ok$. A wallet finds its notes by *trials*: it opens each part, tests its zero bytes, the index $i$, the value's range and $cm$, and *credits* the note if all fit. A *rebuild* tests an address string against a send record.

Below, $ac$ is an account, $\pi$ a plan, $\rho$ a release and $o$ a note. A KEM key is identified by $(ac,par,i)$, and an output's *own position* is its $(\psi,J,\text{part},cm)$. Only one input, in Lemma 3, depends on the width of a value, so the argument also covers the [variant with wider random values](../systems/approval-count-bounds.md).

We assume what Theorem B assumes (Section 7, S8 and [the list of assumptions](../systems/logged-design-premises.md)). In particular (Tr), the ids of coins included, reads neither $G$ nor $G'$. It passes a bundle with no transparent part $tp$ exactly when the net outflow $vbal$ is 0, reading nothing else of the bundle, nor its position. Merge proofs and block proofs are deterministic, and complete unless a round runs out of nonces. We also take this completeness to hold record by record: a prover reads the records and bodies in its slots or items, and nothing else of the log. The model leaves out the *ring route* of S6, on which transparent coins are spent under an approval proof in place of a signature. Its privacy is the conjecture after S6.7.

### The real world

The environment picks all moves, times and cached values, and sees all answers. It plays payers, payees, corrupt accounts, relays, keepers, miners and the transparent pool. It gets the transparent keys from the move Peek, and so signs $tp$ itself. The transparent signers see only releases that are *told*, which means given to Sim in the ideal world.

Honest accounts use their own devices. Requests to devices, their lengths and times, device links, couriers and stores are all unseen. An ideal move founds shared accounts, with one policy to an account name, on $N$ distinct seeds, where $2\le t\le N\le 16$. An account is corrupt if a member, its founding or a reader of one of its requests is. A corrupt host corrupts each account whose $vr$, Addr or Approve it reaches, and a revealed seed corrupts all of its accounts. No honest policy contains such keys.

*Carriers* are the honest mergers and block provers, which $\mathcal{Z}$ is free not to use. We model them narrowly. They treat two bundles as the same exactly when the core and all stubs agree. They compare merge proofs only in the move Unite, by label or $q_1$. They keep a statement $x$ and a depth for each top, and no other state. A carrier that distinguishes bundles in another way, or lets another answer compare merge proofs, must first call Publish, which tells what it holds. So must one that reads a bundle's full hash $wid$, or refuses because of V7 (the rules for merge proofs), V10 (the block's caps) or true lengths.

An intent fixes $par$ (for fillers too), $n$, the inputs and the outputs. Each output has a value, a memo text and a payee, which is a string or, unseen, an address. The intent also fixes the signers, their firmware ids $bid$, whether the plan is *lent* to another prover, $vbal$, the expiry, the transparent coins' key names and values, $tp$ with its dated ids, $w$, the fee cap $cap$ and the last anchor $`l_{\mathrm{max}}`$. It may name a root that the plan must extend. Only the plan's key $ck_0$ reads that root, and testing it is left to the host. Paths, reads, idle values and free siblings are canonical.

Real moves run the code of S7 on the arguments listed below, with inputs named by past credits. The tests of Approve stay inside the moves. So do these tests in Release and Job: the branch, the anchor's age (V2), the proof type, the minimum fee, the rehash of $hist$, that the host has kept all approval proofs or runs the plan's *build* of the software, the relation, and Check, which verifies the finished proof. Everything else that a host does (picks, defaults, $tr$, the test at the tip, waits and retries) is a program that $\mathcal{Z}$ runs over the moves. Clones, restores, rollbacks, drops and false caches are just repeated or missing moves, a fork is another tip, and new firmware takes no move at all.

### Marks

Users disclose some secrets on purpose, as when they share a viewing key or lend a plan. So each value that a user might disclose has a *mark*, *open* or *closed*. $\mathcal{Z}$ picks it for good at the move that fixes the value, unless a rule below decides it. An open account exposes its policy, and never $vr$ or $ask$. The moves Show (which needs $sa$), View, Pak, Tell and Job give out only open values, and $\mathcal{Z}$'s own randomness is open.

- An account and each $dk$ are marked when named. Addr marks an address's $sa,bl,nk$ and a handle's $bl,nk,rcm$. Plan marks the plan, each $rcm$, and the change, which has an address of its own.
- Within each account and $par$, an undrawn $lb$ or $iv'$, or an $iv$ of no plan, has all its marks closed, and an $\eta$ of no plan gives a closed $rcm$.
- An open $bl$ needs an open $nk$ and an open account. An open plan is lent and has real inputs, all with open $rcm$ and $bl$. The secrets $\theta,k,s,ke$ share the plan's mark.
- $mk$ is closed if $nk$ or $rcm$ is. An $ow$ is open if its $rcm$ or its plan is, and a handle's always is.
- An output is *open* if its string is not honest, or if $dk$ and $sa$ are both open, and then its $ss$, $rcm$ and memo text are open. It is *half* if only $dk$ is open, and otherwise *closed*. The half case is a disclosed viewing key at an address whose string is not shown. The key then [detects payments](../../goals.md#r37): it gives the part and its locator, but not the value or memo text.
- A trial's $ss$ is closed exactly when $sa$ is, or when $ct$ is that of a closed output on this key. Under a closed $ss$, $rcm$ has an honest output's mark at that output's $(\psi,J,\text{part})$, and is closed elsewhere.

An address's $pk$, KEM key and locator have separate symbols. Show, or a told open output, joins them with $sa$ and makes the address *payable*.

### The functionality

$\mathcal{F}$ keeps the marks, the blocks, the plans, the credits on each tip, and a *ticket* for each object that a carrier holds. To it a note is a *tuple* (address, $rcm,v,\psi,j$) of symbols or strings, and it keeps one tuple per $cm$. It also keeps Sim's randomness, as uniform functions $\Xi$ of symbols, which Sim reads only at told symbols.

It speaks to Sim in two ways: TELL hands over data, and ASK waits for an answer. Their arguments are the whole leak. At each TELL, Sim *registers*, once, the strings that it computes for the symbols, and $\mathcal{F}$ can map these strings and the open values of $\Xi$ back to symbols. Registers and answers are Sim's whole influence. A move with no TELL or ASK is *silent*. $\mathcal{Z}$ reaches $G$, $G'$ and the devices through Sim, and the devices only on corrupt keys.

Formats and ranges are tested first, and a move that fails its tests only answers 0, unless we say otherwise. The ledger's id $pid$, the distinct $par$, the commitment matrix $M$, the rules and the first roots are constants, registered at the start. Other roots come from headers, and a core holds its branch. It is also a constant which branches, types and wallet formats a build, a $bid$ or a carrier's program serves. Each move names its program, and $\mathcal{F}$ tests this at the outset, telling nothing.

**Making payments.** The arguments $fr$ and $fr'$ are the host's fresh randomness.

- **Addr** names an address or handle by $par$, $fr$ and an account that devices admit (S7). Its $lb,i,iv'$ come from $\Xi$. An $lb$ or $iv'$ that repeats within one account and $par$ names the earlier one again.
- **Plan**(intent, branch, build, $fr$) tests that the inputs are distinct, belong to the plan's account and were once credited on a valid tip. It runs the tests of Approve, draws the orders of inputs and outputs, and answers a bit.
- **Release**(plan, tip, $l$, fee, build, $fr'$, all $tr$, a bit *kept*) tests $`l\le l_{\mathrm{max}}`$, the next block's branch, V2, that the build lists V's proof type, the minimum fee and $cap$. It tests clauses 1 and 2 of the relation (inputs exist, and were not spent in past epochs) from its spent marks and blocks. Either all approval proofs were kept, or the build must be the plan's. A release to $\mathcal{Z}$ TELLs the leak Lk, below. A release to a carrier must have no $tp$, and gives a ticket.
- **Job**(open plan, the rest as for Release) lends the plan. It TELLs Lk, and gives out the signed data, the parts, the witnesses less $ke$ and the throwaway approval proofs, but no $ask$.
- **Reply**(told open plan, $`g<t`$) TELLs a device's reply. A told release gives all its replies.

**Carrying them.** The *history* $\mathcal{X}$ of a ticket is the least set that holds the ticket and, with any member, that member's inputs (cut ones too) and its batch.

- **Take**(bytes, tip) hands a carrier an object from $\mathcal{Z}$. It ASKs for the outcome of the tests, and for the kinds, sizes and depth. At each later test, a *taken* bundle maps back to a release exactly when its core and all its stubs do.
- **Merge** (of one batch), **Cut**, **Join** and **Seal** (which makes a block proof) test kinds, sizes, depth before cuts, that positions are in range and distinct, worst-case lengths, V1–V3, (Tr) and that roots are unmoved. A block proof's lists of items must fit, and must name the object's tops and heads (item 37, on moves, in the list of assumptions). Repeats are found by release symbol, and for contents also by $g$. Nullifiers are compared as strings. For a release, told or not, $\mathcal{F}$ computes the nullifiers itself from $\Xi$ and the registers by the table of I.3, and reads the others in taken bytes and blocks. This gives V3, and finds *rivals*, bundles that show the same nullifier. On taken bundles $\mathcal{F}$ runs V1–V3 on the bytes, and (Tr) on all of them jointly, in the object's order. Other faults, such as a repeated $q_1$ or a breach of V10, show only at Post.
- **Unite** combines two cuts of one top. It tests that the merge proofs are equal, that nothing is live twice and that there are no rivals. Merge proofs are *equal* if they have the same program, type, depth, position, batch, roots and slots in order, where slots are compared by release symbol and $g$, recursively. Tips, tickets, cuts, joins and unions do not count.
- A Unite is *loud* if either history holds taken bytes, or if two unequal merge proofs at or under the tops, cut ones too, have all their slots equal. In these cases symbols may not settle whether the bytes agree. So a loud Unite tells as Publish does, whether it passes or fails, and then ASKs as Take does. Its result counts as taken.
- **Publish**(ticket) TELLs the *shape*, which is the carriers' moves in $\mathcal{X}$ with their arguments, and the Lk of each release there, leaving out what was told before. Those releases are now told. A first post to $\mathcal{Z}$'s keeper is also a Publish. The keeper's answers are taken bytes, and $\mathcal{F}$ ASKs for the bit of that Merge.

A wallet makes its own block proof by Release, Seal and Publish. If it has a $tp$, the release goes to $\mathcal{Z}$ and comes back by Take.

**Mining them.** **Post**(block) is called once for a block, after its parent. It ASKs whether the block is valid, for its fees, and for the *case* of each bundle:

- (a) it has the core and roots of a told Release (a Job does not count);
- (b) it has the $m$ of a told open plan, and is within that plan's $cap$ and $`l_{\mathrm{max}}`$;
- (c) it is foreign.

The *tips* are the blocks that were reported valid along with all their ancestors, and $\mathcal{F}$ reads cases and reports only for these. It tests V2 itself. On each tip it gives the inputs of bundles (a) and (b) a *spent mark*, which records the epoch. It credits their outputs to honest addresses. It credits appended mints on told handles, at their value, and no other mint. It also credits the outputs that Sim reports, with note and memo text, for payable addresses; a report may repeat one of its own credits.

$\mathcal{F}$ *ends the run* if a bundle (a) or (b) has a spent input, if a bundle (b) comes before its $t$ replies, if a chain has a second bundle of one plan or one tuple twice, or if a $cm$ was first met with another tuple. Here fillers have tuples and outputs to $\mathcal{Z}$'s strings have none, and $\psi$ and an open $rcm$ are compared as strings.

**Reading and disclosing.** Scan and Peek answer on the $par$ that the named build lists, from credits, marks, blocks, registers and $\Xi$.

- **Scan** gives the credits (address, $v$, memo text, and whether the note is live) and the send records, with each $fp$ as a symbol. A record is *sure* exactly when an input of its bundle is credited at the tip, on those $par$.
- **Peek** gives one of three things: a rebuild beside a credited change, as one bit that is true exactly when the string is the output's; a random value that has a role of its own, such as a transparent key; or a nullifier of a dummy or of List.
- **Show** discloses a string, **View** a pair $(dk,ek)$, **Pak** a pair $(ak,nk)$, **Key** the $vk$ of any key, and **Handle** a handle. For a note that was once credited, **List** discloses $nf_f$ and **Tell** discloses $(pk,v,rcm)$. Tell also serves outputs of told plans. Each of these TELLs the symbol, $par$, the marks and the open values.

### The leak

The leak Lk has three layers. First come *numbers*, which Sim gets as they are: the branch, $n$, $R$, $vbal$, the expiry, $tp$, the fee, $l$, the roots $rt$, $hist$ and (in the first stage) $zid$, and the length and KEM of each part.

Second come *symbols*, which Sim can only compare for equality. A plan's symbol is (account, branch, build, intent, $fr$). A release's is (plan, $l$, roots, fee, build, $fr'$, and $tr$ beside a dummy, but not beside the idle action that V fills in when $n$ is odd). An action shows a nullifier for each epoch $f$ with $e\le f\le e+p$, where $e$ is the anchor's epoch index and $p$ is 0 or 1. Its symbol is $(o,f)$ for a real input, and (plan, action, $tr,f$) for a dummy.

Third come *open values*, action by action:

- with an address, its marks and, if $bl$ is open, its account, $t$ and key symbols;
- with a handle, its address, exactly when $rcm$ is open;
- at an input or a List, the note and $f$, exactly when $nk$ and $rcm$ are open;
- of a half output, $par$, the KEM key and the locator, and of an open one, the string and memo text;
- at Tell and under an open $rcm$, the note;
- of an open plan, $tr$, the builds of plan and release, the seats that its groups take, $w$, $cap$, $`l_{\mathrm{max}}`$ and the values by position.

## I.2 Stops, the last game, the theorem

*Game 0* is Real with the stops tested, and with nothing programmed. Its carriers run the tests of I.1 on bytes. When we run the tests of $\mathcal{F}$ in a game before $\mathsf{L}$, the nullifiers of a release are that game's own. Before each answer the game scans all valid tips under all named keys of honest accounts. There are twelve stops: seven halts, and five events that we list after the hops.

### The seven halts

The halts chiefly watch *terms*, which are honest values that should turn up only where honest wallets put them. They are the following, as far as the game evaluates them:

- the $y_f$ of notes that were once credited;
- in closed plans, the $y_f$ of dummies and the $B_g$;
- each $cm$ under a closed $ow$, in trials and rebuilds too. A trial's $ow$ and $cm$ count, here and in Meet, only once the zeros, $i$ and the range fit.

Values that V fills in are not terms. A bundle is a *true (b)* if it has the $m$ of a told open plan, comes after that plan's $t$ replies, spends leaves under its $rt_l$, and does not depart from the plan. Departing is the event Dev of Section 6, which includes a fee above $cap$ and an anchor past $`l_{\mathrm{max}}`$. We read it over credited notes and the nullifiers of epochs $e+i$ with $i\le p$.

The first halt catches the attacker's copy in Alice's example, and the second the coincidence.

- **Stray.** One of three things happens on a valid chain. A mint, or a bundle not of case (a), shows a term or its name as an $nf$, $a$ or $cm$, except that a true (b) shows the nullifiers of its plan's real inputs, each at its own action. Or a bundle that is neither (a) nor a true (b) has the list of a plan, told or not. Or a $cm$, a plan or a spend repeats on the chain.
- **Meet.** A term, its name or an $fp$ equals a value of the same kind that belongs to another symbol, or to a trial whose inputs differ in more than the $cm$ shown. The kinds are $y$ (real or dummy), $B$, $cm$, their names and $fp$, and the $cm$ of an output to $\mathcal{Z}$'s string counts too. Or, at one $(\psi,j)$, a trial's open $ow$ equals the open $ow$ of a filler or of a trial for another address. Or two keys of honest accounts, throwaway keys aside, have the same $vk$, which is tested when they are named.
- **Collision.** Calls of the last game on no closed key, other than those under the tag pl of hop (5), collide on 62 bytes, or as in the event (Sc) of Section 6 (on 255 bits), or in a role where $G$ or $G'$ makes a digest. Those digests are $hist$, $rec$, $zid$, $nx$, ty, $Wd$, labels, links, key names and hashes of requests.
- **Stale.** A first digest of an honest group proof or of a simulated approval proof stands, before it is told, as the $d_1$ of a group or approval query made by $\mathcal{Z}$ or on its stubs or requests. (For approval proofs this is tested when they are told.) Or two honest first-round tries, with different symbols or nonces, have the same digest.

In the other three, $\mathcal{Z}$ hits on a secret that it has not been told.

- **Guess.** A part 0 on a valid tip opens to a plan's $\eta$, under that plan's account and $par$ and with the zeros fitting, at a $(\psi,iv)$ that belongs to no told plan of that account.
- **Early.** Away from honest outputs, a trial opens to a locator, under that locator's KEM key, on a tip posted before the locator was told. The locator may have been drawn before or after.
- **Blind.** A string that $\mathcal{Z}$ gives, in a rebuild or in a Plan that passes, holds an untold $pk$ or locator, or hits a closed $sa$. To *hit* is to agree on 32 bytes of $`H_{\mathrm{en}}`$ applied to that field alone, under a number used for nothing else. Blind is tested again at Addr.

The tests take time $T$, and read the values computed under closed keys but never the keys, so the hops can replace those keys. They read blocks, told bytes, the first digests of untold group proofs and, told or not, the values of plans and the $vk$ and key leaves of honest accounts. Everything else in untold proofs and merges feeds only the event Stop.

### The hops

These are the hops of S8.

- **(0)** Bytes are computed only when they are first told, and silent moves get their bits from the tests.
- **(1)** The values of $G$ under hidden keys turn uniform, indexed by symbol. The tests inside moves give way to those of $\mathcal{F}$. Trials on mints that precede the telling of their handle are dropped.
- **(2)** The $ct$ of honest outputs go into a table, under their keys and, for rebuilds, under their randomness. Trials under other keys at those outputs are dropped. Under a closed $dk$, $ss'$ turns uniform and $ct$ is *moved*, that is, made for a fresh key.
- **(3)** The octets of closed plans are simulated, as are the approval proofs of honest keys and of closed plans. Untold octets are simulated too, so that Stale can be tested: their challenges are drawn, but the points of $G$ are set only at TELL. Every $q_i$ contains $d_1$, so outside Stale nobody queries those points earlier.
- **(4)** A random function $`\mathrm{RF}_y`$ replaces $H$ under each closed key $y$, and $G$ turns uniform under each $dg$ so drawn. Under a closed $k$, $rk$ turns uniform.
- **(5)** Uniform terms are *planted*: each becomes $`H_{\mathrm{pl}}(s^{*})`$ for a fresh $`s^{*}`$. So are $ak$ under a closed $bl$, and an open $ow$ of a filler or under a closed $rcm$. No relation uses the tag pl, so a witness that computes a planted value gives a collision.

### The last game

The game $\mathsf{L}$, after hop (5), holds symbols, marks, flags, valid blocks, told bytes and tickets like those of $\mathcal{F}$. Its oracle $G$ is a set $\mathcal{P}$ of programmed points laid over a function $G_0$. The uniform values that the hops introduce, those of the $`\mathrm{RF}_y`$ among them, are its *cells*. The game is lazy: it makes bytes, sets points and replays $\mathcal{X}$ when they are told. Apart from names, untold values feed only the tests for stops.

Yet $\mathsf{L}$ still works on bytes. It identifies a note by its $cm$, and takes a string for an address exactly when it equals that address's string. Plan, Release and Job keep the tests that hop (1) leaves. These cover numbers, the firmware's lists, formats, $ek$ and the branch. They also check that the $cw$ are distinct, that an input made in epoch $\beta$ has its leaf $\mathrm{wd}(cm,\beta)$ under $rt_l$, and that $`nf_f\notin\mathcal{N}_f`$ for $`\beta\le f<e`$.

Trials run on a valid tip under $(ac,par)$, for honest $ac$, and a trial that fits is a *pass*. There are five kinds.

- **(m)** A mint is credited exactly when its $(ow,iv')$ is a handle told before the Post.
- **(ch)** Part 0 is tried for change, on $`\mathrm{RF}_{ok}`$ and the cells at $(ac,par,iv)$.
- **(h)** An honest output at its own position credits its address and no other.
- **(x)** A moved $ct$ of this key appears elsewhere. The trial on the hidden $ss'$ can only cause a halt. Decaps is also tried, on the locators that were payable at Post.
- **(o)** In every other case $ss'$ comes from the table or from Decaps, and the wallet's steps follow.

### The five events

Each of these loses the run, and is paid for once within $\Delta$. In the prices, which are terms of Theorem B's bound, $W_d$, $`W^{*}`$ and $W'$ are work factors for collisions of $H$. $N_c$ counts plans, parts, keys, addresses and rebuilds, and $\mathsf{sm}$ and $\mathsf{wcpr}$ are error terms of the KEM (Section 7).

| Event | Read | What happens | Paid by |
| --- | --- | --- | --- |
| **Stop** | in game 0 only, on true proofs | The tests pass, yet an honest prover, merger or block prover fails. Or two digests of $G$ collide, with one call or both untold. | $T/W_d$ and $T^22^{-251}$, of which the collision takes $T^22^{-257}$ |
| **Repeat** | from game 0 on | Two open 32-byte values that hops (1) or (4) make uniform, drawn honestly (not by $\mathcal{Z}$) for different symbols, agree. Or two plans of an account share an $iv$, or a posted part 0 had a plan's $iv$ before it was told. | $T^22^{-251}$ and $N_c^22^{-127}$ |
| **Seen** | from hop (2) on | Two $ct$ in the table agree, or a posted part has an untold one as its $ct$. | the terms in $\mathsf{sm}$ |
| **Fit** | after hop (2) | A trial (x) finds fitting zeros and a locator that was payable at Post. | $\mathsf{wcpr}$, and $N_c^22^{-152}$ within $N_c^22^{-127}$ |
| **Drop** | from game 0 to the hop that pays | A trial that hop (1) or (2) drops fits. Such trials feed no halt. | $`2T/W^{*}`$ and $T/W'$ |

A keeper's bad answer is no Stop, and just makes the Merge answer 0. After game 0 a failure is no stop either. What failed counts as told, with a fixed string in place of its bytes and of every proof above it.

### The theorem

**Theorem I (the last step for the logged design).** In either stage, on one branch:

- **(0)** In game 0, until a stop, the carriers' tests on bytes give the same answers as the tests of $\mathcal{F}$.
- **(L)** $\mathsf{L}$ and Ideal can be run on common randomness, with $\Xi$ uniform, so that they give equal views up to the first stop. $\mathcal{F}$ ends no run before that stop, and $\mathcal{F}$ and Sim take time $O(T\log T)$.

Sections I.3 to I.5 give the proof. Parts (a) and (c) of the sketch in I.7 carry the theorem across a schedule of branches as in Proposition I.7.

The sketch of Theorem B then ends in three steps. Real gives each output bit with at most the probability that game 0 gives that bit or stops. By (0), hop (0) changes nothing before a stop, and the other hops and the five events cost $\Delta$. A halt in the last game costs $\varepsilon$, and by (L) nothing else separates $\mathsf{L}$ from Ideal.

S8 sketches the bound $\varepsilon$ on a variant of the run, which draws proofs and tests Stale only at TELL, and so obeys the extractor's rule (Pg) on programming (Section 4). That run tells everything at its end, however it ends. So a Stale shows by then at the latest, and all halts can be charged there. Until a proof is told, the key of its first digest is independent of the view and serves only as a prefix of $H$, so the argument by shadow keys in S8 pays for this Stale.

## I.3 Values and simulator

The two worlds are joined by a map, *val*, from symbols to strings. The table defines it, and everything else is computed from these entries. A value with no mark of its own follows the key or plan behind it. "The call" is the real hash call, and "a key" is a value that now only indexes a random function.

| Value | If open | If closed | Cells are indexed by |
| --- | --- | --- | --- |
| $vk$ | $F(ask)$, on a cell (S1) | the same, computed with its key leaf for Meet and Collision | key |
| $kd$ | the call on the sorted leaves, $hv$ and $t$ | never read | account |
| $dk,ek$ | Gen | the same | KEM key |
| $lb,sa,fp$ | cells, and $fp$ by the call | no $sa$, and $fp$ is a cell | the address's symbols |
| $i,bl,nk$; $hv$; $\theta,k,s$ | cells | keys, but $i$ is a cell | the address's symbols; account; $(\pi,g)$, or $(\pi,J,tr)$ for $s$ |
| $ak$ | the call | planted | the address's symbols |
| $`H_{\mathrm{nk}}(nk,pid)`$ | the call | a cell | the address's symbols |
| part 0 | $iv$, $sr$ and the masked $w$ are cells | the same | $\pi$ |
| part $J$ | by the rule of S7, on drawn randomness. If half, $ct$ and the masked $lb$ are made so, and the masked value and memo text are a cell | the masked fields are cells, and $ct$ is made for a fresh key. Fillers are the same | $(\pi,J)$ |
| $rcm$ | the call if $ss$ is open, else a cell | a key | $(\pi,J)$, or handle |
| $ow$ | the call, but planted for a filler or under a closed $rcm$ | a key | $(\pi,J)$, or handle |
| $cm$ | the call | planted | $(\pi,J)$, or $(\pi,0,\mathrm{fee})$ for change |
| $y_f$ | the call | planted | $(o,f)$; for a dummy $(\pi,J,tr)$ and, if closed, $f$ |
| $B_g$ | the call | planted | $(\pi,g)$ |
| $rk$ | $\mathrm{Com}(vk;k)$ | a cell | $(\pi,g)$ |
| octets; the first stage's $\nu,tg,ce$ | by the build of $\rho$, on a random tape | simulated; cells | $\rho$ |
| approval proofs | throwaway ones by the build of $\pi$; those of honest keys simulated | simulated | $(\pi,g)$ |

Given $cm$, $rcm$ and the constants, names, $pk$ and $ek$ are computed without $G$.

Sim registers the constants first, and stores all that it is told. Then it acts as follows.

- **Queries.** It answers $G$ from $\mathcal{P}$ over $G_0$, and answers $G'$ unchanged.
- **TELL.** It computes val of all that is told, even what is cut or never shown, taking tables, $\beta$, paths and reads from a valid tip with the told roots. It sets the points of the simulated proofs, failed tries included. (A Job tells no octet, and sets none.) It registers strings, $rcm,ow,cm,\psi,m$, cores and stubs. Then it replays the new moves of $\mathcal{X}$. A Merge under $\mathcal{Z}$'s keeper is told when it is made, so Sim runs it then, and never asks the keeper twice.
- **ASK at Take, Merge or Unite.** It runs the carriers' code.
- **ASK at Post.** It runs V, recognizes case (a) by core and roots, and case (b) by $m$, $cap$ and $`l_{\mathrm{max}}`$. Away from the own positions of honest outputs and fillers, it runs trial (o) once for each KEM key of a payable address. It reports the passes on payable locators.
- **Devices.** For corrupt keys it runs the code of S7. It lazily draws its own randomness for the cells that $\mathsf{L}$ has for a corrupt account name, and uses $G_0$ under revealed seeds and $vr$.

## I.4 Invariant and lemmas

Run $\mathsf{L}$ and Ideal side by side. The claim is that, before the first stop, the following hold after each move.

- **I0.** The valid blocks, $\mathcal{P}$, the told bytes and the randomness of corrupt account names agree. Sim's table of ciphertexts is the part of $\mathsf{L}$'s that belongs to told open and half outputs.
- **I1.** Symbols, marks and flags (told, payable, replies given) agree.
- **I2.** On each valid tip the credits agree in position, tuple, memo text and plan, and $`nf_f(o)\in\mathcal{N}_f`$ exactly when $o$ is marked spent in epoch $f$.
- **I3.** Whatever $\mathsf{L}$ has told, $\mathcal{F}$ reads or Sim has registered is val of its symbol.
- **I4.** Each tuple has one $cm$, and distinct tuples have distinct $cm$.
- **I5.** Each plan has one list, and distinct plans have distinct lists.
- **I6.** Tickets agree in their bundles' *ids*, and in roots, kinds, sizes, the depth of each top, the symbols of merge proofs and a bit *taken*. A bundle's id is its release symbol or, if it was taken and does not map back, its core and stubs.

In game 0, moreover, each ticket stands for an object that passes Section 3's tests of proofs (V5, Check, $\varphi$, Open, Tie and V7) on its stored $x$. We leave out only V7's demand that each merge proof have a live content below it and a $q_1$ of its own.

The lemmas below are what the induction in I.5 needs. All of them are read before the first stop, so "by Meet" means "because Meet has not occurred". The first two say that bytes identify plans and notes as well as symbols do.

**Lemma 1 (lists).** In any of the games, let a bundle on a valid tip have the list, a $\psi$ or the $m$ of a plan $\pi$. Then $\pi$ is told, and the bundle is a bundle (a) or a true (b) of $\pi$. It has the parts and signed outputs of $\pi$, the nullifiers of $\pi$ at the real inputs, change of value $w-\mathrm{fee}\ge 0$, and inputs under $rt_l$.

*Proof.* Distinct plans differ in $a_0$: by Meet if either is closed, and by Repeat and Collision if both are open. By Collision, $\psi_g$ determines the list and $g$ and belongs to no mint, $m$ determines the list, and a root determines its note tree or epoch trees. So the bundle has the list of $\pi$ and of no other plan, and by Stray it is (a) or a true (b). The hashes that make up $m$ fix its parts and signed outputs. In case (a) the rest follows from the core, the tests of Release and the equal roots. In case (b) it is the definition of a true (b). ∎

**Lemma 2 (tuples).** In any of the games, all passes at one $cm$ have the same tuple. (By Drop, they all come from trials that the hops keep.) In $\mathsf{L}$, the $cm$ of a pass is val of its tuple, any tuple that $\mathcal{F}$ holds for that $cm$ is this one, and distinct tuples held by $\mathcal{F}$ have distinct $cm$.

*Proof.* Take two passes at one $cm$. If either has a closed $ow$, then $cm$ is a term, and Meet applies. Otherwise they agree in $ow,\psi,j,v$ by Collision, and then in the address by Meet. If both $rcm$ are open, they agree by Collision. A closed $rcm$ under an open $ow$ is a handle's, or that of an open plan's output at its own $(\psi,J,\text{part})$. In the first case $\psi$ is a mint's and both passes are on that handle. In the second, Lemma 1 leaves only one part there, which the address opens to one $rcm$.

In $\mathsf{L}$ a pass computes $cm$ from the cells of its tuple's symbols, planted if $ow$ is closed and by the call otherwise, which is val. A tuple that $\mathcal{F}$ holds for this $cm$ has it as val, by I3, so the comparison above gives it the same $(\psi,j)$. For change, an honest output, a mint or a report, the tuple is that of the pass at this position. A filler has no pass, which would be a Meet: on $cm$ if the filler's or the trial's $ow$ is closed, and otherwise on $ow$, by Collision. Held tuples differ in $cm$ by the same two cases: Meet, or Collision and Lemma 1. So far we have compared values. Since $\mathcal{F}$ compares $\psi$ and an open $rcm$ as strings, no symbol that appears later can turn a reported tuple into another. ∎

Next comes the common randomness. Where $\mathsf{L}$ draws a pad and adds a plaintext, Sim must draw the sum without knowing the plaintext. That is the same thing, provided that no pad is used twice.

**Lemma 3 (common randomness).** Run Ideal on the tables of $\mathsf{L}$, as follows. Each cell of Ideal is $\mathsf{L}$'s entry at the corresponding pair (key, input). For a masked field ($sr$, $w$, value and memo text, or $lb$) it is that entry plus the plaintext; the ciphertext $ce$, whose pad is read once, is a cell of $\mathsf{L}$ already. If the pair has been used before, the cell gets a fresh value. Then $\Xi$ is uniform, the parts of closed outputs and of fillers have the same distribution and the same indexing, and before the first stop no pair serves two symbols.

*Proof.* Where a key meets one input under a tag, as $bl$ meets $kd$, we name the entry by the key and the tag, so Ideal need not know that input. The pair and the plaintext are then fixed by Ideal's past, which has read only entries already used. So each new cell is uniform. In particular, the part of a closed output is uniform bytes around a ciphertext to a fresh key, indexed by $(\pi,J)$, and so is a filler's.

It remains to see that pairs do not recur. Hop (1) indexes by symbol. A triple $(ac,par,lb)$ or $(ac,par,iv')$ is one address or handle, since a repeat names the earlier one, and $(ac,par,iv)$ is one plan by Repeat. A random function is identified by its key's own pair, and takes these inputs:

| Key | Inputs |
| --- | --- |
| $\theta$, $bl$, $ke$, a hidden $dg$ | one |
| $nk$, $rcm$ | one, and one for each $cw$ |
| $s$, $mk$ | one for each $f$ |
| $ow$ | one, or for change one for each fee |
| $ok$ | $\psi_0\Vert iv$ (in the variant with wider values, $\psi_0$ and the last 16 bytes of $iv$), and $\eta$ |
| $sa$ | its string, the call in Blind's test, and one for each $ct$ |
| $ss$, a hidden $ss'$ | two at the output's own position; if $ss'$ and $dg$ are both hidden, $ss$ is the entry under $ss'$ |

For different symbols the $cw$ differ by Lemma 2, the $\psi$ by Lemma 1, and the $\eta$ and $ct$ by Repeat, Seen and Collision. A trial on a copied $ct$ reads $ss$ and $ss'$ at another $(\psi,J)$, on inputs that serve no symbol. ∎

The next two lemmas say that a wallet that scans bytes finds the notes, and the spends, that $\mathcal{F}$ has on its books.

**Lemma 4 (trials).** In $\mathsf{L}$, from its Post on, a valid block credits exactly these:

- the change and honest outputs of its bundles (a) and (b), as planned;
- mints on handles told before the Post;
- the passes of trial (o) for addresses that were payable at Post, including passes at outputs to $\mathcal{Z}$'s strings.

*Proof.* One observation does most of the work. Suppose that a trial on a part arrives at a closed $rcm$ that belongs to no plan. Then its $ow$ is closed, and a $cm$ that fitted would be a term. That would be a Stray outside case (a) and a Meet within it, so the trial fails. Now take each kind of trial.

(m) By Meet, a mint fits only one handle.

(h) This is Lemma 1.

(ch) On a bundle of $\pi$, under its account and $par$, the pads invert and $cm$ fits. Conversely, suppose that a part 0 opens to the $\eta$ of some plan of $(ac,par)$. It has that plan's $iv$ by Collision, and its $\psi_0$ by Guess and Repeat, so by Lemma 1 it lies in a bundle (a) or (b) of that plan. Any other $\eta$ gives a closed $rcm$ of no plan.

(x) The hidden $ss'$ gives a closed $rcm$ of no plan, and Decaps finds nothing by Fit.

(o) If $sa$ is open, the locator is told only by Show or by a told open output, and either makes the address payable. So by Early a pass needs an address that was payable at Post. If $sa$ is closed or $lb$ undrawn, then $ss$ is closed. So is $rcm$, and it belongs to no plan, because an honest output's $(\psi,J,\text{part})$ occurs only at its own position, where (h) applies.

A filler has no pass, as in Lemma 2. Finally, Sim runs trial (o) on the parts that $\mathsf{L}$ tries as (x) or (o). By I0 its table lacks only ciphertexts that are untold, made later or moved. By Seen no posted part has one of the first two sorts. On a moved one, Sim runs the Decaps of (x), which finds nothing. On all other parts the two make the same calls. ∎

**Lemma 5 (nullifiers).** Let $o$ be a note that was once credited. Then $nf_f(o)$ enters $`\mathcal{N}_f`$ exactly when a bundle (a) or (b) with input $o$ is mined in epoch $f$. On a tip that credits it, $o$ is live exactly when it has no spent mark.

*Proof.* The nullifier is the name of a term. By Stray, which is tested again at each move, no bundle (c) shows it. A bundle (b) is a true (b), by Lemma 1. It shows the nullifier only at an action with the input $o$, by Stray again, and does so there, since it does not depart from its plan. By Meet, no action of another symbol shows it in a bundle (a). A bundle with input $o$ is mined in an epoch from $e$ to $e+p$, and does insert it. By Stray $o$ has only one leaf, which lies under that bundle's root, so the note is then not live. Without such a bundle, no nullifier of $o$ is inserted. ∎

The last two lemmas say that Sim can make its bytes late, and from the leak alone.

**Lemma 6 (carriers).** In game 0, the carriers' tests on bytes give the same answers as the tests of $\mathcal{F}$, and replaying their moves later gives the same bytes. This gives Theorem I(0).

*Proof.* (a) *Ids agree exactly when cores and stubs do.* The symbol $\rho$ determines the release's bytes. The host's code is deterministic on $ck_0$ and $ck_1$, $cm$ fixes each input's opening (Lemma 2), the branch and $l$ fix $p$, and the roots fix the tables, by Collision. A device repeats its reply to a repeated request, and throwaway approval proofs are made on the build of $\pi$, whatever the bit *kept*. Conversely, by Stale, distinct releases differ in every octet's $d_1$. The challenges of taken stubs are all derived at Take, so by Stale again they belong to no untold release. A taken bundle is compared with told releases and other taken bundles on the bytes themselves.

(b) *Operations succeed.* Each ticket's object passes the tests stated after I6. A merge proof needs tops that pass Check and, for contents, $\varphi$, within V7's kinds, sizes and depth. A block proof needs items that pass their tests, on lists that fit. The invariant and the tests of the move give these, so a prover that fails is a Stop. The result passes the same tests, as in the proof of S6.1: a cut keeps a slot's kind, size, label and native value, so the records above it stand, and bundles read no cover. The two demands of V7 that we leave out concern the log as a whole, which no prover reads.

(c) *A silent Unite compares correctly.* Nothing in its histories is taken. By (a) and induction from the contents up, equal merge proofs have equal bytes, since provers are deterministic and cuts, joins and unions alter no record, body or sum. Conversely, take two merge proofs with equal $q_1$ or equal labels. A label hashes the proof's last link, and each link hashes its query and so the link before it. By Collision, and by Stop where a call is untold, equal labels therefore give equal $q_1$. That query holds the header $hd$, and so the label in each slot. A content's label fixes $g$ and the $d_1$ of its octet in the same way, and by (a) one release symbol. Now go from the contents up to the tops. At each level the slots are equal, and as the Unite is not loud, merge proofs with equal slots are equal. So both worlds find the same tops equal and the same things live twice.

(d) *All other tests agree.* Take, a loud Unite and a Merge under $\mathcal{Z}$'s keeper run the carriers' code on told bytes. In the other moves, repeats agree by (a). Kinds, sizes, depths, positions and worst-case lengths are numbers that tickets hold, and a Seal's lists are tested against the tickets' tops, slots and ids. Of a release, V1 and V2 read numbers of Lk, among them the lengths that fix the minimum fee, and the test on roots reads those in its symbol. V3 and the test for rivals read names, which $\mathcal{F}$ has as strings. A release to a carrier has no $tp$, so (Tr) passes it exactly when $vbal=0$, and reads nothing else of it. Of the taken bundles, both worlds have the bytes and their order, and (Tr) reads neither $G$ nor $G'$.

Nothing is programmed in game 0 and the carriers are deterministic, so the oracles answer a later replay as they would have at the time. ∎

**Lemma 7 (the leak suffices).** Sim can compute val of all that is told.

*Proof.* Go through the table of I.3. Closed cells depend only on the symbols of $\pi$, $\rho$ and the actions, on $J$ and $g$, and on the fee, lengths and KEMs, all of which Lk gives.

An open $rcm$ brings the note. With it come the symbol of $pk$, the marks and, under an open $bl$, the account, $t$ and the keys. A half output brings $par$, the KEM key and the locator, and an open output brings the string, the memo text and, under its open $rcm$, the note. An open nullifier brings $o$ and $f$. The $\psi$ and $rcm$ of $o$ are strings or have been registered, because the plan that made $o$, if there is one, is told (Lemma 1). The inputs of an open plan are all of this kind and have an open $bl$, which gives $kd$. The plan also brings $tr$, the builds, the seats, $w$, $cap$, $`l_{\mathrm{max}}`$ and the values. ∎

## I.5 Move by move

*Proof of Theorem I(L).* Suppose that I0–I6 hold, and that the next move causes no stop. We check that it gets the same answer in $\mathsf{L}$ and in Ideal, and that the invariant survives it.

- **Oracle queries** agree by I0.
- **Founding, naming and Addr.** The tests are public, since by Meet and Collision a policy's key leaves are distinct and none is padding. The marks are common, $lb$ and $iv'$ come from $\Xi$, and Blind is tested again.
- **Plan.** Of a string that $\mathcal{Z}$ gives, the tests read only the format, $par$ and $ek$. If they pass, then by Blind the string can be an honest address's only if that address is payable, and so registered. (Under an open $sa$, only Show or a told open output tells the locator.) The tests on the $cw$ agree by I4, an honest $ek$ comes from $\Xi$, and the orders are cells.
- **Release and Job.** Clause 1 is tested on the $cm$ that $\mathcal{F}$ keeps for each input, which has at most one leaf on the chain. Clause 2 agrees by I2, and the bytes and points by Lemmas 3 and 7. A prover that fails does so in both worlds, without appeal to Stale, and counts as told. A release to a carrier gets the id $\rho$, and its names are given by val.
- **Reply** needs only $m$, $k$ and $vk$, which Sim computes from what was told with the plan.
- **Merge, Cut, Join, Seal and a silent Unite** run the same test in both worlds, on data that agree by I3 and I6.
- **Publish.** The history $\mathcal{X}$ holds all that the replay reads. Both worlds run the same code on the same bytes and oracle, so even their failures agree.
- **Take, a Merge with a keeper and a loud Unite** agree for the same reason, the last two once their Publish is done. Taken bundles get their ids from the registered cores and stubs.
- **Post.** Both worlds run the same V. By Lemma 1, a bundle that Sim calls (b) is a true (b), and one that it calls (c) has no plan's list, since a true (b) keeps within $cap$ and $`l_{\mathrm{max}}`$. Each ground on which $\mathcal{F}$ ends the run is a Stray or contradicts Lemma 2. Credits and spent marks agree by Lemmas 4 and 5.
- **Scan** answers from I2, restricted to the listed $par$. Send records follow from the intent and the orders, each $fp$ has one string by Collision and Meet, and the same records are sure by Lemma 5.
- **Peek.** In a rebuild, $fp$ singles out the output's string, and the other tests then repeat the calls of Plan, through the table of hop (2). At a filler the rebuild fails, because the send record says that it is one. Random values and nullifiers are given by val, and stay the same if they are told later.
- **Show, View, Pak, Key, Handle, List and Tell** agree by Lemma 7.
- **Devices** on corrupt keys run the same code in both worlds. They read $G_0$ under revealed seeds, and otherwise the randomness of the corrupt account's name, which agree by I0. No honest account has such keys, so this reads no cell of theirs. Transparent parts are signed by $\mathcal{Z}$ itself.

A repeated move repeats val. The rules are a function of the tip and each anchor has one $hist$, so the argument is the same whichever branch is in force. The first stage has no merge proofs, and adds only $zid$, which comes from headers, and the encrypted witness.

For the running time, a top has fewer than $2^{14}$ merge proofs, Sim tries a part once for each KEM key, as the tests for stops already do within $T$, each move and release is told once, and the rest is looking up stored values. Here $T$ counts those merge proofs, and untold work too. ∎

The argument takes little from the ledger's safety proof. It uses the timing of Section 3 (epochs rise, and a bundle is mined in an epoch from $e$ to $e+p$), V12, the proof and assumptions of S6.1, completeness, and that a branch's name determines its rules. It never uses the extraction theorem, Theorem M, or steps (i)–(v) of Section 6.

The stated bound also has room for the stops. We count the birthday terms in units of $T^22^{-256}$, for a run that draws at most $2T$ random values.

- $\Delta$ allows 32 units, and we count fewer than 9. A query that contains a hidden key costs 2, and two equal hidden keys cost 2. These two events together cost 1.5 for the keys of hop (2), and under 0.5 for the 64-byte $dg$. Repeat costs 2, the collision in Stop 0.5, and failed nonces with the randomness of Drop under 0.5.
- $\varepsilon$ allows 2 units, and we count 1.5. Two equal $`s^{*}`$ or $fp$ cost 0.5, since each takes a call and so there are at most $T$. Collisions of $G$ cost 0.5, Blind on $sa$ 0.25, and the redraws of S8 under 0.25.

Each term in $N_c^2$ is a count of pairs, and is at most half used.

## I.6 Quantum readers

A chain is public for good, so its privacy has to last. A *later reader* is a quantum program that $\mathcal{Z}$ runs after its last classical move. Theorems S7.5 and S9.7(a) sketch privacy against it, for solo and shared accounts. The next lemma supplies their last step. It first removes the proofs that are never told, at a classical price, so that the hops that face the reader handle only told ones. [S7](../systems/logged-ledger-theorems-pruning.md#later-quantum-readers) estimates the sizes at which the terms of S7.5 give out.

**Lemma 8 (later readers; sketch).** Take one branch, or a schedule fixed before genesis as in Proposition I.7. Given their stated hops and the assumption that follows S7.5, Theorems S7.5 and S9.7(a) hold with the classical term that S7.5 states for proofs never told,

```math
8\,\mathsf{prf}+T^2(2^{-250}+2^{2-8d}).
```

Here $\mathsf{prf}$ is the advantage against $H$ as a keyed function, and $d$ is the length of a round digest in bytes.

*Proof sketch.* Let game $0^{\circ}$ be game 0 with three changes: it uses the tests of $\mathcal{F}$, runs no untold proof, and tests Stale only at TELL. After its last classical move, or at a stop, run the proofs and merges that were never told. Let E be the event that this meets Stop or Stale, with the told calls counted too. It is a classical event.

Run Real and $0^{\circ}$ on the same $G$, $G'$ and randomness, with nothing programmed. They leave the reader the same view, oracles and state, unless E occurs or $0^{\circ}$ stops (a told proof or merge that fails is a Stop). This is Lemma 6, which needs Stale only for the $d_1$ of group proofs. A Stop that comes first is that of game 0, and is paid in $\Delta$. One that follows an untold Stale falls under E.

To bound E, suppose that $\mathcal{Z}$ never queries $G$ under a hidden key, which costs $T^22^{-251}$. A release draws its randomness from a key $ck_1$, and distinct releases differ in $x$, build or $fr'$. So the $ck_1$ of a release that is never told is the value of $G$ at a point of its own, which nothing else reads. The keys of its first digests are then uniform and independent of the run, and the argument by shadow keys in S8 applies to the true provers.

From $0^{\circ}$ the hops of S7.5 lead to $\mathsf{L}$, with Stale tested only at TELL. Theorem I(L) and the bound $\varepsilon$ hold for that game, and by I0 its oracle is that of Ideal. The reader's own moves are among those of I.5. ∎

An attacker that is *quantum throughout* is harder. Parts (b) and (c) of S9.7 drop Stale, which step (a) of Lemma 6 needs. So they assume that every Release goes to $\mathcal{Z}$, as under the honest rules of S8, where wallets gossip their releases. Then everything that a carrier holds is taken, ids are bytes that are mapped back at each test, and every Unite is loud. Theorem I(0) needs only steps (b) and (d) of Lemma 6, with repeats found on the bytes themselves, and (L) holds for each value of the randomness, because the two worlds' oracles are the same function at every moment. This is a sketch, which rests on the sketched hops of S9.7. With silent releases the last step is an open problem.

## I.7 Across branches

Merging is turned on by an upgrade, so a chain that has it has crossed from one branch to another. Lemma S6.4 carries safety across branches, but does not carry Theorem B. The privacy argument reads $zid$ and clause 6 (the encrypted witness), both of which the switch drops, so hops (1)–(5) and $\varepsilon$ need a second look.

They survive for two reasons. A plan lives on one branch, and whatever outlives a branch is computed in the same way on both sides. Below, $h_0$ is a new branch's first block, and ty is the digest that names a proof type.

**Proposition I.7 (branches that keep the timing; sketch).** Fix before the run one schedule of branches by height, the switch included, with distinct names and one rule set each. Suppose the following.

- The schedule keeps timing, as in S6.4(a). So the starts rise, and each branch keeps the ends of epochs, the anchors' lag $\gamma$ and life $\Lambda$, the tree depth, the room in a block, the classes of leaves and the parameter sets of S10. Each also meets the assumptions of Theorem B, and its slots admit only its own types.
- Group and approval proofs are compiled as in Section 3, with its keyed first digests, widths of keys and salts, octets of depth 3 and caps on nonces. On *plain* challenges they are complete, and can be simulated in the prover's time, as in (Z1) of Section 2. Being plain is a test of the challenges alone, which at least half of them pass, and for approval proofs all.
- Merge proofs and block proofs are deterministic and complete, and meet the assumptions of S6.1. No rule uses the tag pl.
- Cores, intents and programs treat branches as in I.1. Case (a) compares the roots that the core's branch lists, and hosts take the lower limit on $R$ from the branch.

Then Theorem B in the model of I.1, its corollary and Corollary S8.1 hold on runs that cross branches, on any forks. So do S7.5 and S9.7(a), with the assumption and term of Lemma 8. No term is added to the bounds. The safety bound $\varepsilon_0$ is taken over all types in the schedule, and every term takes the least $d$.

*Proof sketch.* (a) *A plan lives on one branch.* Its symbol holds the branch, which $ck_0$ and $m$ read. The key $ck_1$, the randomness of approval proofs and all queries read ty, which holds the branch too. Release and Job test the next block's branch, carriers and V test V1, and Unite tests that types are equal. The branch and $l$, which are both in Lk, fix ty, $e$ and $p$. With $n$ and the lengths they also fix the least $R$ and the minimum fee.

As the timing is kept, an anchor has the same depth and index on all branches, and anchor $h_0$ is read by the new rules (S1). So $rt$ and $hist$ are those of the header, perhaps beside an unused $zid$, and the host's rehash passes. One intent on two branches is two plans, whose randomness comes from $G$ under the host's key at distinct inputs. A fork below $h_0$ is just another tip.

(b) *What crosses* is keys, addresses, handles, notes, transparent coins, epoch trees, mints in flight and old tickets. S6.4 keeps the choices made at genesis, clauses 1–5, the devices' calls and Scan, so these values are the same functions on both sides. No input listed in Lemma 3 names a branch or a type. In particular $y_f$ keeps its one symbol $(o,f)$, and Lk shows when it repeats.

(c) *The hops.* Hop (0) and the last step are Theorem I, read across branches. Its argument takes the rules from the move's tip or, in I6 and at a late TELL, from the release's branch. A ticket held past $h_0$ still passes its tests as stored, and can be united and published, but fails V1 in every other move.

In hop (1), step (a) shows that a release's symbol fixes ty, $x$, the tables and the witness, so a prover's tape meets only one of each. The tests still yield a witness, by the argument that notes cannot be frozen (Frz in Section 6), which S6.4 keeps. The dropped trials read only mints. Hop (2) reads only parts and trials. Hop (3) runs type by type, and since $q_1$ holds ty, the points of two types differ by Collision.

In hop (4), $ke$ and $\nu$ come from $ck_1$, and exist only in types with clause 6. After hop (3), $ke$ is read once, as a prefix, in the first layer of keys that hop (4) replaces, and the witness that it masks holds no other key of that layer. Where the clause is dropped, these cells are absent and nothing else reads them. The root $zid$ comes from a header, and is read only in $x$ and its digest $nx$. Hop (5) plants under pl as before. Each $\mathsf{prf}$ term is one game over all keys of a layer, and each count runs over all plans, parts and calls, whatever their branch.

(d) *The stops.* Meet, Collision, Guess, Early, Blind and the five events are such counts. For equal $vk$ we use Lemma 2 of the logged ledger's theorems, on keys that name no branch. Stale and Stop take the least $d$. If only half the challenges are plain, a nonce succeeds with probability $2^{-b_i-1}$. So a round runs out of its $2^{b_i+11}$ nonces with probability at most $e^{-1024}$, or $2^{-1477}$, against $2^{-2953}$ in S6. That is still tiny when summed over the $2^{1024}$ values that can fix the round's digests.

For Stray, Theorem M is stated over all types ever admitted, and steps (i)–(v) hold on a chain that crosses, by the safety proofs in S6.4 and S9.1(i). The argument reads only clauses 1–5 of a witness. A programmed group query holds the ty, $nx$ and $hist$ of a told release, so a group that uses it lies in a bundle of case (a), which V1 admits on that branch alone.

Lists, $\psi$ and the $B_g$ name no branch, so $\mathcal{Z}$ may try to show a lent plan's list past $h_0$, under another $m$. That is a Stray, and step (v) pays for it, because programmed approval queries hold ty, $m$ and $g$, and the Lemma 2 just cited reads no type. Finally, Lemma 8 uses only step (a), Lemma 6 and these hops. ∎

The proposition goes no further than S6.4(a). It leaves out branches that move the timing, depth, room or classes, and rules that add accounts or routes or read the *upgrade word*, a field reserved for a later change of signature scheme. (S6.4(b), with Theorem A-L of the list of assumptions, carries supply integrity across the first kind, on dates fixed in advance and under the rules, hypotheses and five further conditions stated with them. Privacy needs at least the further rules that S6 lists after it. One asks that an anchor below $h_0$ have the same index under the old rule and the new, so that its header fits the new statement, and [a toy](../../code/zero-knowledge/privacy-theorem-last-step/anchor_index.py) tests it.) It also leaves out rule sets devised during the run, dates that are moved or withdrawn, rival schedules that honest wallets both follow, attackers quantum throughout, and the hosts' rule of asking for no approval in a branch's last 20 blocks. Each further proof type needs its own mechanical check of the circuits (S2).

### Branches dated later

A real upgrade usually gets its date long after genesis. We can sketch this case too, the switch included, if the rule sets come from a finite family fixed in advance, each meets the conditions above, and they are announced under the rules of S6.4.

Add a told move **Branch**($h_0$, rule set), at which Sim registers the name and the types. It passes exactly when $h_0$ exceeds all announced starts, no block $h_0-1$ is valid yet, the name is new, and the schedule still keeps timing, which is a test of numbers. A refused block may be posted again, as a new Post.

Programs are fixed in advance, as functions of a list of branch records. The list is part of a program's name, and different names give different code. A move answers 0 if its program lists an unannounced branch or is used outside its lists, so wallets that miss an upgrade are not covered. The claim is that the proposition then holds with $\varepsilon_0$, $d$ and the caps taken over the family, and with S8.1 taking these moves as given.

*Proof sketch.* At a Branch, all valid blocks lie below $h_0-1$. All earlier tests were for blocks below $h_0$, whose rules read no later branch, except in header $h_0-1$. So I0–I6 survive, and the name and the answer agree by I0. The move tells only $\mathcal{Z}$'s own data, and Sim reads a program's code off its name. Step (a) needs only that names differ within a run.

Each hop runs $\mathcal{Z}$ once and argues move by move. A type is picked before its tapes, keys and salts are read, and earlier queries on it matter only through Stale or a collision of ty. Theorem M, the count for Stop and steps (i)–(v) go as in S6.4. ∎

## II.1 The flat design: the model

In the flat design's model $\mathcal{Z}$ plays every relay and block prover, so there are no carriers, and every release is told as soon as it is made. But the design has a difficulty of its own. An encrypted memo is not bound to its transaction. Whoever knows an output's owner field and value can copy the memo into a transaction of their own, beside a commitment that fits, and the payee's wallet will credit it. The ideal world has to allow these copies, and Sim has to spot them.

Plain section numbers and notation are now those of [the flat ledger's theorems](../systems/flat-ledger-theorems.md), whose [assumptions](../systems/flat-ledger-premises.md) we take, with the format of [the flat design](../systems/flat-design.md) and fixed timing. These things differ from Part I.

- An account $A$ has a fixed set of addresses $u$, each a pair $(pk,ek)$, and $u_0$ takes its change.
- A transaction is a *version* of a plan $\pi$, with an anchor and a fee. A plan has a single hash $B$, with name $a$, and a note's origin is $(a,j)$. Outputs have commitments $cm'$. A note's nullifier key $kx$ comes from $nk$, $rcm$ and the padded commitment $c$, and the nullifiers inserted in epoch $f$ form $F_f$.
- Output $j>0$ has an *entry* $E$, which encrypts $(v,rcm,\text{text})$ by a KEM and a symmetric cipher, the DEM. A *sample* is a fake entry, an encapsulation to a fresh key with a uniform DEM part.
- The change has only seven masked bytes, $`y=w\oplus[h^{\mathsf{pd}}(ok,a)]_7`$, where $h$ is the fixed hash. Its $rcm_0$ comes from $ok$ and the hash $\eta$ of entry 1's DEM part.
- The device signs $m$. The signature is encrypted as $ct$ under a key $k$, and each real input $i$ wraps $k$ as $wr_i$, under its $kx$ and $bl$ and a nonce $\nu$. The values $ct$, $wr_i$ and $\nu$, with $B$ and the $y_f$, are *ports*, which travel with the proof and stay off chain.

### Wallet and marks

An intent fixes $n$, the inputs' openings (a move names them by leaves on the tip), the outputs (address, $v$, text), $vbal$, the expiry, the transparent part, $w$, $cap$ and $`l_{\mathrm{max}}`$. The key $ck_0$ gives $\theta$, the $rcm$, the orders, the fillers (a uniform $ow$ and a sample) and the throwaway key that signs a *deposit*, a plan with no real input.

The moves are Post; Plan, Release, Job and Scan, on a posted valid tip; and Show (of an address other than $u_0$), View, Pak, Tell and List. The device and build named in a move must list the branch, and these lists and the schedule are constants.

Plan answers one bit. It tests that the inputs are credited to its account, live and distinct on the tip, that the intent is valid (item 16 of the assumptions), and that each $ek$ passes the test of Enc. Release and Job test $l$, the next block's branch, that the build lists the validator's type, the fee, that $m$ is unmined, and that the inputs are credited, under $rt_l$ and live. Job gives out the signed data and the witness, less $k$, paths and reads.

Each $rcm$, $nk$, $bl$, $dk$, account key and plan is open or closed from its first use, and an account's keys from the first move that names it. Moves show only open values. None shows $ok$, which is closed in every honest account.

- Randomness is open if it is drawn by $\mathcal{Z}$, for an address of $\mathcal{Z}$ (any string but an honest pair), or under an open $dk$.
- An open $bl$ needs an open $nk$ and account. An open plan has open $rcm$ and $bl$ on all its inputs. An $ow$ is open if its $rcm$ or plan is, and $kx$ is closed if $nk$ or $rcm$ is.
- Marks go by origin, so a copy keeps its mark. What Dec returns on an entry that no honest plan made for that key is open. A trial's $rcm$ is closed if its $\eta$ belongs to no plan of that account, and then so is its $ow$, whatever plan its $a$ names.

### The functionality and its leak

For each block, once and after its parent, Sim gives the validity, the fees and each version's case (in Section 5, its *kind*); only then does the block count as posted. A version is of case (a) if it has the statement of an earlier Release that passed its tests. It is (b) if it has the $m$ of a told open plan and is within $cap$ and $`l_{\mathrm{max}}`$, and (c) if it is foreign. $\mathcal{F}$ reads cases and reports only for blocks called valid along with their ancestors. It *refuses* a version (a) or (b), ending the run, unless on that chain the plan is unmined and its inputs are unspent.

Tip by tip, $\mathcal{F}$ marks those inputs spent and credits the plan's outputs to honest addresses. It credits any other output as Sim reports it, either to a *shown* address (one whose symbol is told) or on an open $ow$ at any value, with a text or the word "copied". Sim registers each address's string at first use. In a report it gives the symbol of any string that it drew for a symbol, and identifies an open $ow$ by plan and $j$. $\mathcal{F}$ fills in the rest, and credits no filler. A $cm$ keeps the tuple (address, $rcm,v,a,j$) of its first credit, while credits and texts go by block.

$\mathcal{F}$ answers from these books and the posted blocks, and draws the orders. At each move that passes its tests, but never at Post, Plan or Scan, it tells Sim the following.

- *Numbers,* for a release or Job: the branch, $n$, $vbal$, the expiry, the transparent part, the fee, $l$ and the roots.
- *Symbols:* (account, branch, build, intent, $fr$) for the plan, and (plan, $l$, roots, fee, build, $fr$) for the release. Input $i$ has, for $e\le f\le e+p$, the symbol $(o,f)$, or (plan, $i,f$) if it is a dummy. Show, View, Pak, Tell and List give their symbols, with marks.
- *Open values:* an address comes with its marks and, if $bl$ is open, its account. Tell, and any output with an open $rcm$ (change too), give the note, and its text exactly when the payee is $\mathcal{Z}$ or $dk$ is open. An input or a List gives the note and $f$ exactly when $nk$ and $rcm$ are open. An open plan gives the tip, the move's build, $u_0$, $w$, $cap$, $`l_{\mathrm{max}}`$ and the values by index.

### Stops

There are five halts. Before each answer they are tested on all valid posted chains, under all honest keys named so far. The tests take time $T$, and read the values computed under closed keys but never the keys. The terms are the $y_f$ of credited notes, in closed plans the $y_f$ of dummies and $B$, and each $cm$ under a closed $ow$, in trials too. Output 0 gets only the trial for change.

- **Stray.** A version not of case (a) shows a term or its name as an $nf$, $a$ or $cm'$, other than an open plan's inputs under that plan's $m$. Or such a version departs from its plan, or the plan lists an input that is not a leaf under the version's $rt_l$. (Departing is the event Dev of Section 4, read over credited notes and the nullifiers of epochs $e$ to $e+p$.) Or a $cm$, a plan's $m$ or the spend of a credited note repeats on a chain.
- **Meet.** A term or its name equals that of another symbol, or a $cm'$, $y_f$, $B$ or name shown for that symbol, even one due in this answer. (A trial whose inputs are those of no plan counts as a symbol of its own.) Or an open $ow$, of a filler or under a closed $rcm$, equals the open $ow$ of another output of a plan, or of a credit on an entry that no honest plan made for that address.
- **Collision.** Calls of the last game on distinct inputs and no closed key, other than those under pl, agree on their first $\omega$ bytes (the length of a commitment), or on 254 bits under the tags nm and tx of names and txids.
- **Stale.** In a new release of a closed plan, a first digest already stands in a query, or equals that of an earlier try.
- **Blind.** Dec credits an address in a block posted before the address was shown, on an entry that no honest plan made for it. Or an intent that passes Plan holds an unshown $pk$, which is tested again when an account is named.

The second arm of Meet reads no closed key, and neither copies nor changes of fee set it off. In $\mathsf{L}$ it is a repeated $`s^{*}`$, or a collision of a call under pl with one under pl or ow, and so falls within $\varepsilon$.

Two more stops are tested from game 0 on, after the halts, and also read only computed values. They are paid for once, in $\mathsf{L}$, out of $\Delta$.

- **New.** One DEM part, a sample's included, is drawn for two outputs of plans, or is that of an entry posted before its plan is told.
- **Repeat.** Two open $\theta$, two open $nk$, two $\nu$ or two values of $h^{\mathsf{nk}}$ at distinct indices agree. (Equal $h^{\mathsf{nk}}$ on two different open $nk$ is a Collision.) So before a stop no two addresses share a $pk$.

Repeats of other randomness are paid for in hop (1), and not tested later. Running out of nonces is no stop. Both worlds run the same loop on common cells, set the points of the failed tries and count the release as told, as in Lemma 7 of [the underlying ledger theorem](../systems/ledger-theorem-no-oracle.md).

### The hops and the theorem

These are the hops of Section 5.

- **(1)** The values of $G$ under hidden keys turn uniform, indexed by symbol. A note is named by its $cm$, since two openings would be a collision, for which hop (2) pays.
- **(2)** Entries between honest parties are read from a table, and beside an entry's own $cm$ other keys credit nothing. Under a closed $dk$ the entry is replaced by a sample, which other keys refuse.
- **(3)** The proofs of closed plans are simulated.
- **(4)** Random functions replace $h$ under closed keys. The last is the $k$ of a closed plan, provided that each real input has a closed $kx$ or $bl$. Otherwise the account is open or the signing key is a throwaway, and Sim, which drew that key, signs $m$.
- **(5)** Terms are planted as $`h^{\mathsf{pl}}(s^{*})`$ for a fresh $`s^{*}`$. So are $ak$ under a closed $bl$, and an open $ow$ of a filler or under a closed $rcm$.

**Theorem II (the last step for the flat design).** $\mathsf{L}$ and Ideal can be run on common randomness so that they give equal views up to the first stop, and $\mathcal{F}$ refuses only at a halt. Given the hops of Section 5 and its bounds on the halts, the stops cost no more than the $\Delta$ and $\varepsilon$ stated there.

Sim is the program of Section II.2. Section 5 lets $T$ cover the wallets' work and a trial of each entry under each honest key, and then Sim takes time $O(T\log T)$. It validates each block once, as the tests for halts do, and makes each release once, in the prover's time by (Z1). Its runs of Dec are among those trials, and Copy and Change each take a lookup and a few hash calls for an output.

## II.2 The flat design: the proof

In $\mathsf{L}$ the oracle $G$ is a random $G_0$, overlaid with points set at Release. Again val maps symbols to bytes (Lemma 14 goes through it). For an output $(a,j,E,cm)$ with $j>0$, a trial under the key of $u$ is of one of three kinds.

- **(t)** If $E$ is in the table of $u$, it takes $(v,rcm,\text{text})$ from there.
- **(s)** It refuses any other sample, and an entry in the table of another honest key beside that entry's own $cm$.
- **(d)** Otherwise it runs Dec.

At $j=0$, the trial for account $A$ takes $\eta$ from entry 1, and computes $`rcm_0=\mathrm{RF}_{ok}(\eta)`$ and $w'=y\oplus\mathrm{Pad}(A,a)$, where Pad is $`\mathrm{RF}_{ok}`$ under the tag pd.

Sim writes val at each leak, and answers $G$ with the overlay. At Post it validates the block, and recognizes case (a) by the statement and case (b) by $m$, $cap$ and $`l_{\mathrm{max}}`$. It then runs three tests on the outputs of versions (c) and, in versions (a) and (b), only on outputs to $\mathcal{Z}$'s addresses.

- **Copy.** Suppose that $E$ is the entry of a told output $(\pi,j_0)$, not to $\mathcal{Z}$, with an open $ow$. Then $v$ is known, from the values of an open plan or the note of an open $rcm$. If $cm$ fits, Sim reports $(\pi,j_0)$, $v$ and "copied".
- **Dec.** It runs trial (d) under each shown $u$. So it skips samples, the table of $u$, and entries between honest parties beside their own $cm$.
- **Change.** Suppose that $\eta$ is that of a told plan $\pi$ with an open $ow_0$. Then $u_0$ was told. Sim tests the range and $cm$ using $\mathrm{Pad}(u_0,a)$, and reports $(\pi,0)$ and $w'-\mathrm{fee}$.

Sim may not know the account, so it draws Pad lazily, indexed by $u_0$ and the string $a$. For an open plan it sets $y=w\oplus\mathrm{Pad}(u_0,a)$, and for a closed plan $y$ is a cell.

The *invariant* is that the two worlds have the same blocks, overlay, symbols, marks and flags (told, shown), and that told bytes are given by val. On each tip they have the same credits (leaf, tuple, text) and mined plans, and $nf_f(o)\in F_f$ exactly when $o$ is marked spent in epoch $f$. As in Part I, the invariant and the lemmas are read before the first stop.

**Lemma 9 (common randomness).** The cells are uniform, and no pair (key, input) serves two symbols.

*Proof.* If a mask is read only once, or again only to remove it, the masked value is already a cell of $\mathsf{L}$. This covers $ct$ under a $k$ that hop (4) replaces, $wr_i$ under a closed $kx$ or $bl$, and the $y$ of a closed plan. Each cell of Ideal takes $\mathsf{L}$'s value at its pair, or a fresh one if another symbol has used that pair; Pad's symbol is $(u_0,a)$. Three inputs may be unknown in Ideal: the account's key digest $kd$ under $bl$, $pk$ under a closed $rcm$, and the digest of a plan's fields under $\theta$. Each of these keys meets one input under that tag, so we name such an entry by the key and the tag. The pairs are then fixed by Ideal's past, so the cells are uniform. The keys take these inputs.

| Key | Inputs |
| --- | --- |
| $\theta$, $k$ | one |
| $bl$ | $kd$, and each $(\nu,i)$ |
| $nk$ | $pid$, and each $c$ |
| $rcm$ | $pk$, and each $c$ |
| $kx$ | each $(c,f)$ and $(\nu,i)$ |
| $s$ | one for each $f$ |
| $ow$ | each $(a,j,v)$ |
| $ok$ | each $\eta$ and $a$ |

Distinct tuples differ in $c$ by Lemma 11, told plans differ in $a$ by Lemma 10, each $\nu$ is new by Repeat, and each $\eta$ by New and Collision. All other values are read only by failing trials and by the tests for halts. ∎

**Lemma 10 (plans and twins).** On a valid tip, a plan's $m$ is unmined exactly when $\mathcal{F}$ has the plan as unmined.

*Proof.* Told plans differ in $a$: by Meet, or by Repeat and Collision if both are open. The bytes of an untold plan feed only the halts and the test of its own $m$, which passes by New and Collision.

Now let a valid version show the $a$ of $\pi$. If $\pi$ is closed, then by Stray it is a version (a) of $\pi$. If $\pi$ is open and the version has its $m$, then $\pi$ is told, and the case is (a) or (b), since a version beyond $cap$ or $`l_{\mathrm{max}}`$ departs from its plan. The version has the memo and outputs of $\pi$, which $m$ hashes, and by Stray its change, nullifiers and leaves.

Otherwise the version is a *twin*: it shares an open plan's $a$ but not its $m$, and is of case (c). Since we do not use soundness, every open plan may have twins, even on its own chain. A twin marks nothing spent. Its trial reads $\mathrm{Pad}(A,a)$, which is one value for $\pi$ and all its twins, whether or not $\pi$ is told. At a closed plan's $a$, Pad is read only on versions (a). ∎

**Lemma 11 (tuples).** On every tip, the wallet's opening of a leaf is val of $\mathcal{F}$'s tuple, and distinct tuples held by $\mathcal{F}$ have distinct $c$. So a copy with a new origin has a new $kx$.

*Proof.* A $cm$ is val of its tuple. Let two credits, on any tips, share a $cm$, and not be one output of one plan (for change, at one fee). If either $ow$ is closed, the $cm$ is a term, and Meet or Stray applies. Otherwise they agree in $ow,a,j,v$ by Collision. A planted $ow$ belongs to one output $(\pi,j_0)$, by Meet. One that comes from a real call has one $rcm$ and $pk$ by Collision, and so one $u$ by Repeat and Collision.

So the two tuples differ at most in notation, as a string against a symbol or as two symbols for one open $rcm$. This does no harm. Sim gives the symbol of whatever it drew, an $rcm$ or $a$ that was posted earlier stays an open string, and $\mathcal{F}$ keeps the first tuple. So $cm$, and with it $c$, determines the tuple. A copy with the original's origin and value is the same note, and any other has its own $c$, from which its $kx$ is derived. ∎

**Lemma 12 (trials).** From its Post on, a valid block credits in $\mathsf{L}$ exactly what $\mathcal{F}$ credits on its own and what Sim reports, less fillers, with the same $u$, $v$ and text.

*Proof.* (t) The entry's plan is told, by New. In a version (a) or (b) the entries are the plan's own, and the credit is $\mathcal{F}$'s. In a version (c), a closed $ow$ would make a fitting $cm$ a term, against Stray. An open $ow$ is the test Copy, which makes the same hash call, and $\mathcal{F}$ fills in $u$, $rcm$ and the text. A filler's sample is in no table, and $\mathcal{F}$ drops a report of it.

(s) Both worlds refuse, since Sim knows the told samples and entries.

(d) No honest plan made $E$ for $u$. If $u$ was not shown at Post, a credit would be a Blind. If it was, Sim holds $dk$ and $pk$ and makes the same calls, and $rcm$ is open.

*Change.* An $\eta$ of no plan of $A$ gives a closed $rcm_0$ and $ow_0$, even on a twin. So a fitting $cm$ would be a term, against Stray or, in case (a), Meet. Now take the $\eta$ of a plan $\pi$ of $A$, which is told, by New and Collision. On a version (a) or (b) of $\pi$ the pads invert and $w-\mathrm{fee}\ge 0$. No such version of another plan has this $\eta$. On a version (c), a fit under a closed $ow_0$ would be a Stray, and an open $ow_0$ is the test Change, on $\mathsf{L}$'s value of Pad.

An account that is named later finds no credit in the block, by Blind, Stray and Meet. ∎

So $\mathcal{F}$ allows copies of change too. A copier who knows $ow_0$ must also match the seven-byte pad, which succeeds with probability $2^{-56}$ per version, and at will on a twin.

**Lemma 13 (nullifiers).** On a tip that credits it, a note $o$ is live exactly when it has no spent mark.

*Proof.* Once $o$ is credited on any tip, all its $y_f$ are terms, and the halts are tested again at each move. By Stray a version (c) shows none of their names, since by Lemma 10 it has no plan's $m$. A version (b) shows them only if $o$ is one of its inputs and, as it does not depart, it then shows those for epochs $e$ to $e+p$ at that input. By Meet a version (a) shows only the names of its own symbols. So $nf_f(o)$ enters $F_f$ only through a version with input $o$. Such a version does insert it, and after the leaf of $o$, which lies under the version's root and does not repeat. ∎

**Lemma 14 (the leak suffices).** Sim can compute val of all that is told.

*Proof.* Take a closed plan $\pi$. Its $a$, $y$, $\nu$ and the randomness of its simulated proofs depend only on symbols. So do its nullifiers (an open one comes with its note and $f$) and each $cm'$ under a closed $ow$ (for change, one for each fee). An entry under a closed $dk$ and a filler's are both samples. An open $rcm$ brings the note, and so $u$, its marks, $A$ if $bl$ is open, and the text if $dk$ is open or the address is $\mathcal{Z}$'s. The randomness of Enc is a cell of $(\pi,j)$, since its seed is in no witness, and $rcm_0$ is a cell of $\pi$.

Each $wr_i$ is a cell unless $kx$ and $bl$ are both open. If they are for some input, then $A$ is told, and Sim draws $k$, signs $m$ and computes $ct$. Otherwise $ct$ is a cell. A dummy's first $s$ always serves: by Stray and Meet only a version of $\pi$ inserts its nullifiers, and then $m$ is mined.

For an open plan, Sim draws $k$ and computes $ct$. The inputs give $A$, and a deposit uses the cells of a throwaway key. The tip gives the dummies' tries, the paths and the reads. The build, $w$, $cap$, $`l_{\mathrm{max}}`$, the values and $u_0$ are told, and $ck_1$ is indexed by the symbol and $x$.

At Show, View, Pak, Tell and List, each value is a cell of its symbol or is computed from told open values. ∎

*Proof of Theorem II.* Each move keeps the invariant and gets the same answer in both worlds.

- **Queries to $G$.** Releases are told when they are made, and outside Stale hop (3) can set their points.
- **Plan** reads credits, liveness and leaves. By Blind, a pair that $\mathcal{Z}$ gives is honest only if it is shown, and so registered.
- **Release and Job** also read the lists, whether $m$ is mined (Lemma 10) and the order of leaves. Their bytes agree by Lemma 14.
- **Post** runs the same validator. On a valid block Lemma 10 applies, and $\mathcal{F}$ would refuse only a repeat, which is a Stray.
- **Scan** agrees by Lemmas 11 to 13, and the other moves by Lemma 14.

It remains to count the stops. The terms in $\mathsf{prf}$ and $`W^{*}`$ are as in Section 5, and Blind is linear in $T$. There are three terms in $T^2$.

- $\Delta$ allows 16 units of $T^22^{-256}$, and we use fewer than 7. A query that contains a hidden key costs 1, and two equal keys 0.5. A repeat among at most $2T$ random values costs 2, the stop Repeat 2, New 0.5 (drawn and posted DEM parts number at most $T$ together), and the 64-byte values under 1.
- $\varepsilon$ allows 2 such units, and we use 0.5, for two equal $`s^{*}`$: each takes a call, so there are at most $T$. In $\mathsf{L}$, Meet compares only outputs of $h$, so any other Meet is a collision between two calls of the run, those under pl included. Section 5 pays for it through Theorem C, within the term $\varepsilon_0$ of $\varepsilon$.
- Stale is allowed 4 units of $T^22^{-\vert d_1\vert}$, for first digests of $\vert d_1\vert$ bits, and uses $2(1+0.5)=3$. A digest may meet an earlier query or an earlier try, and the argument by shadow keys doubles the sum. ∎

Theorem II is about one format, with classical attackers and fixed timing. Privacy across upgrades that change the timing is open. Lemma P3 of [the quantum privacy reductions](../quantum-proofs/quantum-ledger-privacy.md) carries this step to environments that make classical moves and query the oracles in superposition, leaving out Stale unless all queries before the last release are classical. Theorem B1 there uses it for later quantum readers.

[The flat ledger's supplement](../systems/flat-ledger-theorems-details.md) describes three variants that this proof does not cover: a device that proves (its S5, where Lemma S5.1 adapts the proof and Theorem B′ completes it), ML-DSA as signer (S6) and light wallets (S9). Privacy is at most sketched for the formats with [shorter proofs](../short-proofs/shorter-proofs-priced.md), [plain hash calls](../short-proofs/plain-hash-calls.md) and [the memos of the quantum reductions](../quantum-proofs/quantum-ledger-reductions-memos.md). The ledger with [channel memos](../systems/flat-ledger-memos.md) takes this step on its own page.

## Appendix. Toy models, related work and names

**Toy models.** We ran the two worlds side by side on sequences of moves, in toys with ideal hashes and no real proofs. With all rules in place, no run shows a difference that a stop (or, for Lemma 8, the event E) does not account for. Removing a stop or a rule usually makes differences appear, though some removals go unnoticed ([reasons for the symbolic toys](../../code/systems/logged-design/game-model/deletions_kept.txt)). Each toy follows only part of its model.

| Toy | What it tests | What it leaves out |
| --- | --- | --- |
| [Logged, symbolic](../../code/systems/logged-design/game-model/privacy.py) | The invariant, and Real against Ideal, also across upgrades and the switch | The hops, some clauses of the model, programs' lists of branches, and checks of simulated proofs, which count as passing |
| [Logged, on bytes](../../code/zero-knowledge/privacy-theorem-last-step) | The carriers, Theorem I(0) and the event E, with digests so short that stops are common | Wallets, the chain and block proofs |
| [Flat, symbolic](../../code/systems/logged-design/game-model/flat_privacy.py) | Real against Ideal | The hops, every stop but Stray and Blind, accounts named late, and failed nonces |
| [Flat, on common tables](../../code/zero-knowledge/privacy-theorem-last-step) | $\mathsf{L}$ against Ideal, in three programs | Proofs, Stale, $\nu$ and the hops. Two programs also omit Lemma 14, and one of those has no spends |

**Related work.** [Ben-Sasson et al.](https://eprint.iacr.org/2014/349) define the privacy of Zerocash by a game, ledger indistinguishability. Closer to the models here, [Garman, Green and Miers](https://eprint.iacr.org/2016/061) define its security by an ideal functionality and a simulator (Definition 2.1), and sketch a proof for a slightly changed Zerocash, from proofs that stay sound beside simulated ones. [Kerber, Kiayias and Kohlweiss](https://eprint.iacr.org/2020/543) treat private smart contracts by ideal functionalities, and prove a Zerocash-like payment contract secure in the framework of universal composability. Theorem B, by contrast, is for a ledger on its own, whose oracles Sim answers and programs, and comes with no composition theorem. [Engelmann, Kerber, Kohlweiss and Volkhov](https://eprint.iacr.org/2022/1002) analyze Zswap, whose transactions can be merged while staying anonymous.

**Names.** Part I follows the logged ledger's theorems, whose letters and rule numbers differ in places from those of [the design's own page](../systems/logged-design.md).

| Part I | The design's page |
| --- | --- |
| $m$, $wid$, $cap$, $l$, $\beta$, $cw$, $`\mathcal{N}_f`$ | txid, wtxid, $\mathsf{feemax}$, $\ell$, $b$, $c$, $T_f$ |
| $k$, $bl$, $ss$, $ss'$, $dg$, $iv$, $iv'$ | $\alpha$, $\beta$, $\kappa$, $\kappa'$, $\gamma$, $r$, a handle's $r$ |
| size, content, $bid$, clauses | weight, a group with its approval proof, firmware id, conditions |
| V1–2, V3–4, V5, V6, V7–8, V9, V10, V11, V12 | rules 1, 2, 3, 4, 5–6, 7, 8, 9, 10 |
