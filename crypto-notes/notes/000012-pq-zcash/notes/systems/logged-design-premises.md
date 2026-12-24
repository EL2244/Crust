# What the logged ledger's theorems assume, and how much of them Lean checks

The [logged design](logged-design.md) is a shielded ledger that keeps a few digests of every proof on chain. Validators derive the challenges from those digests, so no circuit calls a random oracle. In its *first stage* a block proof covers wallets' proofs directly, and in its *second stage* anyone may merge them first. This page continues [the design's theorems](logged-ledger-theorems.md), which we call the main page. It lists what those theorems take for granted, and states what Lean proves of them.

A ledger's safety rests on its cryptography, and also on rules so small that a specification easily leaves them unsaid. Suppose that three people found a shared account. Each one's signing device writes its own key into the list of members, at the position it is given, and shows a digest of the result. If the positions differ and the digests agree, all three keys seem to be in the list. But give the devices positions 4, 5 and 6 of a list of three, and let a write past the end do nothing, as it does in Lean. Then the digests agree, whoever's keys the list holds. So a device must refuse such a position.

That is line 40 of the 43 conventions and assumptions in Part 1. Others exclude readings that would allow inflation, a double spend or frozen notes.

For classical attackers and ideal oracles, Lean derives the main page's bounds on supply integrity (that no value is created) from hypotheses about the circuits and about certain procedures for finding hash collisions. The probability stays below 1/2 up to $T=2^{120}$ in the first stage and $2^{111}$ in the second (Part 2). To read them as bounds for the design takes five further conditions, for example that each run takes time $T$. At both figures a toy instance with an oracle whose challenges are exactly uniform satisfies every hypothesis and mines a payment.

Lean also proves, with no cryptographic hypothesis, that a validator which discards old nullifiers and roots reaches the same verdicts as one that keeps them and undoes blocks no deeper. This stays true across upgrades that change the length of epochs, under the rules of Part 3.

We use the main page's notation, its numbered Sections, its clauses 1–6 of the proved relation, its rules V1–V12 for the validator V, and its Theorems M, A and B. Its other supplements hold S1–S5 ([soundness](logged-ledger-theorems-soundness.md)), S6–S8 ([pruning, upgrades and wallets](logged-ledger-theorems-pruning.md)) and S9–S11 ([the two stages](logged-ledger-theorems-stages.md)).

## The ledger in brief

A transaction is a *bundle* of $n$ *actions*, each with an input note and an output note. The actions pair off into a *ring* of $C$ *groups*, and group $g$ publishes a *descriptor* $a_g$ that commits to its share of the payment. Proofs read only the bundle's *core*, which leaves out memos and signatures. A bundle may also have a part $tp$ that makes or takes *coins* in the transparent pool, moving the value $vbal$ there. A *mint* is a note paid to a miner, without a proof.

Time is divided into *epochs* of $E$ blocks. A note has a different nullifier in each, which appears on chain as a 32-byte *name*. V inserts epoch $f$'s names into a set $`\mathcal{N}_f`$. When the epoch closes it sorts them into a Merkle tree, the *epoch tree*, and keeps one layer of it, $rec_f$. A bundle cites an *anchor* $l$: the state after $l$ blocks, with note tree root $rt_l$. An anchor has a *life* of $\Lambda$ blocks, and its *index* $e$ is the epoch as it stood a *lag* of $\gamma$ blocks earlier. The bundle shows its inputs' names for epoch $e$, and for $e+1$ too if it could be mined that late, in which case the bit $p$ is 1. A *branch* is the set of rules in force between two upgrades.

A *plan* is a payment laid out for approval, and a *device* holds the user's seed. When the user approves a plan, the device makes an *approval proof* on its txid $m$, and the security games log an *entry*. An untrusted *host* makes a *group proof* for each group. These two are the *leaf proofs*. An account's *policy*, with digest $kd$, asks for $t$ of $N$ keys, each in a *seat*. A seat is *held* if its key's seed stays secret. A spending key $ask$ has the public key $vk=F(ask)$, and both leaf proofs open one commitment to it, $`rk=\mathrm{Com}(vk;k)=P(k)\oplus M\,vk`$. Here $F$ and $P$ are built from AES, the secret $k$ blinds, and a random public matrix $M$ makes the commitment bind.

Circuits compute a fixed hash $H$. Challenges come from two random oracles, $G'$ for block proofs and $G$ for the others, and $G$ also derives keys. Each proof has a *type*, which fixes its circuit, a *stub*, the digests that stay on chain, and a much larger *body*. Up to eight groups, an *octet*, share a stub. From the stub V derives the proof's *record*, its statement and challenges, against which the algorithm Check verifies the body. A *merge proof* shows that the proofs in its *slots* pass Check, and a proof in no slot is a *top*. A merged group leaves a short *head* outside, which opens its first digest $d_1$. The head holds the group's *ports*, off-chain values that the test Tie matches with the bundle. An *object* is what passes between those who merge: tops, with the bundles and heads beneath them. A *block proof* covers a list of *items* (unmerged groups, heads and top merge proofs), and its *reader* is the extractor that recovers them from the oracle queries.

Theorem M extracts witnesses by rewinding. Theorem A then bounds six events, in a run of total work $T$. Value is created (Sup), a note is spent twice (Dbl), a mined payment departs from what was approved (Dev), an owner cannot find an output (Lost), a note is stolen (Thf), or an approved payment of unspent notes cannot be completed (Frz). The attacker ends by outputting the openings of notes and the policies against which these events are judged, and we call those *named*. A seat is *opened* if the policy gives the key behind its leaf. For a given spend, a seat is *dirty* if it is not held or its key approved that spend, and theft is a spend with fewer than $t$ dirty seats. Theorem B, on privacy, is a sketch.

## Part 1. Conventions and assumptions

This list applies to the design, the main page, S1–S11, Part I of [the last step of the privacy proof](../zero-knowledge/privacy-theorem-last-step.md) and [the bounds for many approvals](approval-count-bounds.md). Where one of them is silent or words a point differently, the list decides. That it leaves nothing out is not proved.

A line applies to every result unless its title names a narrower scope. There, *privacy* means Theorem B with S7.5, S8 and S9.7. The *results on secret keys* are those, together with A(b)–(d), S6.2, Thf in S6.3–4, S6.7(b), S7 and S9.6(b).

### The machine and its counts

**1. Work.** The machine model is that of Section 2, except in S7.5 and S9.3–7, which define their own. The number $T\ge 4$ bounds all the work of each run. That includes honest work, refused calls, and work of which the privacy simulator is never told. It also includes the readers, whoever sets the dates of branches, the work charged in Section 6, trial decryptions, and $2^{14}$ merge proofs for each top.

**2. What is fixed first.** The hash $H$, AES, the rules and all programs are fixed before the oracles are drawn, except for the dates, the digests and the matrix $M$ that they contain. Only one $pid$, the digest of all choices made at genesis, is ever tried. In an oracle's answer, the grinding bits, the link to the next round and the challenge are disjoint bytes.

**3. Counts.** The number $U\le 2^{128}$ bounds the keys on which devices are called, whether or not the user approves. In Theorem A it may instead count the keys named in advance, and in A(d) it is 16. In Theorem B it also bounds the pairs of an account and a wallet format $par$. The counts $`N^{*}\le 2^{46}`$, $N_g$ and $N_c$ range over all forks that are read, and $`N^{*}`$ includes approval proofs.

**4. Ranges.** Numbers of rounds, widths of digests, V10's caps, the price and the work factors are positive. So are the heights that date coins (S1), which count block 0 as 1. A block proof's list is nonempty, and empty sums and maxima are 0. We have $\gamma+\Lambda\le E$ and $1\le\Lambda\le 2^{15}$. A group type's capacity is $`K<1{,}023`$, epochs have $`f<2^{10}`$, digests have $d\le 64$ bytes, leaf proofs have $b_i\le 21$ grinding bits, and policies have $1\le t\le 16$. The constants in bundles, mints, clauses and V1–V12 are those of Section 3, unless S6.4 changes them.

### Encodings and proofs

**5. Encodings.** Every field has exactly its width, every object has one injective encoding, and parsers refuse all others. The data that a game names are those to which the block parses. A core's bytes fix the branch, $l$, $p$ and the number $R$ of approval proofs. A core shows exactly $C$ descriptors and $n$ actions, each with $p+1$ names, for the $p$ that V computes.

**6. Domain separation.** Tags, numbers and roles keep all uses apart. In particular, they separate an epoch tree's leaves from its inner nodes, and group types from approval types. No rule or wallet format uses the tag pl, which is reserved for the proof in S8. All 48 bytes of a public key $vk$ are hashed, and all are multiplied by $M$.

**7. Arithmetic.** Numbers in blocks (coinbases included), requests and witnesses are unsigned, except for $vbal$. Otherwise an input of 10 would balance outputs of 15 and $-5$. Ranges and sums hold in the integers, except for the running sum $\sigma$. Paths have exactly their stated length, and their bits name the position. A group that takes a seat changes that seat's bit of $acc$ and no other. A letter has one value in all clauses (line 42).

**8. Names** (all but Theorem M). Names are sorted and compared as integers. "Between" means $`a<nf<b`$, where $a$ stands just before $b$, and epoch trees are filled up with $2^{256}-1$. The *off* action, which completes the last group when $n$ is odd, meets the clauses and Tie on values that V fills in. It is never inserted, appended or counted.

**9. Correct circuits.** We assume the following of every type. Programs test them on the prototype's circuits: the first on [the tables of the leaf proofs](../../code/systems/logged-ledger-theorems-soundness/tables), the second on [the slots](../../code/systems/logged-ledger-theorems-soundness/slots), and the third on [sampled items](../../code/systems/logged-design/chain/seal).

- Within V1's formats and ranges, and on statements for which V's rule allows that type, the constraints hold if and only if the clauses do.
- For each type of merge proof and the kinds of proof that it admits, condition (Al) of S2 holds, Check can be expressed in its gates, and one layout serves all the kinds.
- A block proof's constraints are equivalent to its items' tests, and its public words are functions of what it hashes first. These are (EQ) and (Bind) of S4.

The lemmas used in S2–4 then give the properties (K), (S) and (N) that Theorem M needs, and (Se) for all block proofs at once. Lemma S2.2 reduces the first assumption to a mechanical check. Given (Al), Lemma S2.4 puts Check in a form that the gates can express. Lemma S4.2 reduces (EQ) and (Bind) for heads, full items and tops to a mechanical check.

**10. Hypotheses of the lemmas used.** Theorem M and S2–4 stay within the ranges of the lemmas that they use. The formats bound every degree. Equations or records that are summed together get weights that are independent polynomials over the field of their values. Those with values in bits or in the subfield $\mathbb{B}$ are joined under a basis of $\mathbb{K}$ over that field. Mask rows are kept, the last challenge names at least one column, and $T$ covers computing one slot's $w_c$, $l_j$ and $\nu_j$.

The challenges of different rounds are independent. Replays from a fork point are independent of each other and of the run, given the whole answers to all queries before the fork point's own. For Read, which replays along lines to recover a merge proof's witness, this holds line by line, given the line too. All figures take the parameter sets of S10, the sizes of V7 and $d=60$.

**11. Completeness and simulation** (results on secret keys; S6). Leaf proofs are compiled as in Section 3. Group proofs are complete, and have the simulation property (Z1), on *plain* challenges. Being plain is a test on the challenges alone, which at least half of them pass. Approval proofs are as in Section 5. The samplers of (Z1), for both kinds of leaf proof, keep to their prover's time on every input. Merge proofs and block proofs are deterministic, and complete except with probability $2^{-369}$ per round.

### The chain and its upgrades

S6.3 lets a *new validator* check the chain's history with proofs other than those in its blocks. Several lines make room for it.

**12. Chains.** A chain is a list of blocks that V1–V12 accept, starting from the empty state at genesis. Each block has one coinbase and names its height and parent. In S6.3 alone, the chain is one that the new validator's own tests accept, with V6 taken over all its cores. The attacker picks the chain, in place of proof of work and fork choice. Every validator, old or new, queries all digests itself, tests the ranges of mints, always appends mints 100 blocks after they are listed, and fixes $rec_f$ after the last block of epoch $f$.

**13. Items.** The items are those on the lists of the block's block proofs, or in S6.3 of any block proofs taken. They are built from V's own records, with one stub for each octet or approval proof. V refuses lists that fit no shape of S4. An object without a block proof counts only once its heads and bodies have been tested. The heads of a block or object, and the bodies of its items and tops, are those that the reader returns or the object gives. The body of a record in a slot is its *slice* of the merge proof's witness (Section 4).

**14. Pruning** (A, S6, S7, S9). A pruned V keeps its current state and the $\delta$ states before it, with their headers and transparent state. It never undoes the chain to a length below its greatest adopted length less $\delta$, and may discard states below that length. V11's subsidy reads only the height, the branch, the shielded balance $pool$ and the transparent state, and its fees read only the block. A stricter V, which reads no more but adds any tests, on coinbases too, keeps all results except Frz, S6.1(d), S6.2, S6.5–6 and S7.1(c).

**15. The transparent pool** (all but Theorem M and S6.7). Along a chain, the transparent rules (Tr) never make or take a coin's id twice, and no id is 0. They take only unspent coins, at their values, and pay out exactly $vbal$ more than they take. They read no nullifier, no stub and nothing of a block's merge proofs or block proofs, and in Theorem B they query neither $G$ nor $G'$.

Their verdict on a bundle or coinbase reads only that bundle or coinbase, the height, the branch and their own state. Only coinbases and bundles with a $tp$ enter that state, in their own order and with their heights. Positions within a block are not read. An empty coinbase passes, and a bundle without $tp$ passes if and only if $vbal=0$. Only coins and the identifier $wid$ depend on transparent signatures.

**16. Rule sets.** The rule sets form an explicit finite family. Each gives step 0 of S4 at most $2^{13}$ programs, or other strings, of any one sort. Branches meet S6.4(a) and line 43, so they keep $E$, $\gamma$, $\Lambda$, the note tree's depth and classes of leaves, the shape of epoch trees, and the room in a block. Where any of these but the shape of epoch trees changes, only S6.4(b) and Theorem A-L apply. V7's sizes never change.

**17. Types across branches.** Types that are equal up to the branch's name agree in everything else, including the types that they admit. Merge proofs and block proofs admit only their own branch's types. Bounds take the worst type, the worst block proof and the least $d$ in the family. For a chain wholly in the first stage, together with the next block where Frz or S6 builds one, they range over less: the family's first-stage sets, all its approval types and, for S6.3, all block proofs that a new validator may take.

**18. Dates.** Branches start at increasing heights $h_0$, the same on all forks. Within a run, a branch's name means one rule set, for V and for all firmware. Theorems M and A, Lemma 3 of S6, S6.1–3, S9.1 (for Theorem A) and S9.2 allow a date to be announced during the run, if this happens before any validator has ever adopted a block $h_0-1$ and the date is never moved. An announcement voids the validators' tests of blocks from $h_0-1$ on, and chains are read under the run's final dates.

All other results take dates that are fixed in advance. S9.6 also allows a chain that stays on the first branch, with Frz's block. Section I.7 of [the privacy proof's last step](../zero-knowledge/privacy-theorem-last-step.md) has a separate sketch of Theorem B with later dates.

### Corruption

**19. Seeds** (results on secret keys). Seeds serve only this ledger, and are independent and uniform. Clones of a device share one. Seeds, and keys of no stated size, have exactly 32 bytes. An unrevealed seed is read only by devices, which are functions of the seed and the request. They read it only through $G$, always with a role and the name of one key or account. No fault occurs, and nothing leaks through a clock or a log.

**20. The attacker** (A, S6, S7.1, S9.6). The attacker plays every party but the devices and V, holds every viewing root $vr$, and calls devices and gives approvals freely. In S7.1 it does so within line 28. In S6.7(b) it gets up to $2^{64}$ signatures per key, clones included, although no device counts them. In A(a) it knows all seeds. In A(b) and A(c) the unrevealed seeds are fixed in advance.

**21. Victims chosen adaptively** (A(d)). Every named policy, including a named entry's own, is either solo or a roster with increasing leaves and the $t\le N$ of its account name. That name's $t$, $N$ and $N$ seeds are fixed before its first call. The only keys that count as held are those of these seeds, called on that name and with upgrade word 0; for a solo policy, it is its own key. (The upgrade word is a field reserved for a later change of signature scheme.) In Frz and its data, the held keys stand for $\mathcal{K}$.

**22. Corrupt accounts** (privacy). Corruption is static, and so are the marks that say which secrets are disclosed. The pairing of device and host, members' lines, stores and requests, with their lengths and times, reach only honest, validating hosts and members. Otherwise the account is corrupt. Members share no seed, and the environment $\mathcal{Z}$ signs $tp$. Carriers, the functionality $\mathcal{F}$, the leak and the stops are those of Part I of [the privacy proof's last step](../zero-knowledge/privacy-theorem-last-step.md).

### Devices and people

A device's call Approve approves a payment. Addr shows an address *string* with its fingerprint $fp$, or a *handle* to which mints are paid. A shared account has an *account name* and a *roster*, with one *line* for each member, and each member keeps the roster in a *store*. Confirm shows its digest $Wd$ for the members to compare.

**23. What a device does** (results on secret keys). Condition (Bd) holds: the firmware id $bid$ names one deterministic program. The spending key $ask$ is read only by $F$, by the keys of the prover's tapes, and by that program's prover as its witness. Devices serve only the calls of Section 3, S6 and S7. They return or show only what these name, as the stated functions of their inputs, and sign in the signature scheme's deterministic mode. In Theorem B's game alone they also give out S6's signing keys, through Peek. Each build of the host is one conforming program. Any other program or wallet format has another $bid$, build or $par$.

**24. What a device refuses** (all but Theorem M). A call refuses another $pid$, a solo account outside the five of S7 (for handles, any but the fifth), and a wallet format or branch that is not on its list of released or announced ones. It refuses data that it cannot show. It also refuses whatever fails S7's tests, read with line 40 and, for S6's transparent pool, with rule C4's demand for an expiry.

Apart from tests of format, any further refusal reads only the name of the call, the lengths, and the fields to be shown other than $m$. So does the test of what can be shown. For S6.2, S7.1(c) and Theorem B, devices refuse nothing else, and can show all data that are in format, account names included, except perhaps a $tp$ or a payee's memo text. In Theorem B that is one of Approve's tests, and neither it, nor the tests of format, nor the test of the KEM key $ek$ queries $G$ or $G'$.

**25. Approve** (all but Theorem M). Approve itself computes the type ty, $M$, $m$, $vk$ and the key commitment $rk$. It also computes a true *send record*, the payer's own memo of an output, for every output, whether paid or a filler. It logs its entry when the user approves. Then it proves, if there is a real input or coins are spent by S6's ring route, and signs $tp$, for the shown account only (for Theorem B see line 22). No other call proves or signs.

**26. Screens** (S7; line 27). Screens are true. Approve shows S7's fields, output by output, as they are hashed. The last height shown is $`l_{\max}+\Lambda-1`$ or an earlier expiry, and for signed coins it is the expiry. Addr shows the string and $fp$, or the handle, with the solo account or with the account name, $t$ and $N$. For coins it shows the account, diversifier $dv$ and address word $aw$. Confirm shows the account name, $t$, $N$, the seat and $Wd$.

**27. What safety does not cover** (A, S6.7, S7). The events judge logs and never intent: theft is a spend with too few approvals. So no event occurs when a user approves a wrong payee, a fee of up to $cap\le w$ (at worst, all the change), a distant last height, a route that is unused or not admitted, or a debt already paid. Nor does one occur when a string is altered after Addr shows it. Fillers are not shown, so a host can add a note of value zero with its own text.

Devices see no chain, so heights, credits and balances are the host's word. A string names $pid$ through $par$, but a handle does not, and a handle made for another $pid$ burns its mint. Users must compare whole screens, including $v$, $dv$ and $aw$ for each coin paid. Lost, Frz and S6.2 speak of notes. For lost or frozen coins, S6 has only a conjecture.

**28. Founding a shared account** (S7.1). The $`t'<t`$ members whose seeds are revealed are fixed in advance. The rest are *honest*, and keep these rules. Account names are never reused. Stores are add-only and closed to hosts. A member answers "equal" only if all intended members' screens show the intended account name, $t$ and $N$, one $Wd$, and distinct seats, which rules out a shared seed. Payers pay strings under a logged $m$, or mint to handles, and read both from honest members' screens that show that account name. (A revealed member's true screen can show those of a false roster.)

**29. Fresh randomness** (S7.2–4). Where the host's random bytes $fr,fr'$ are called fresh or uniform, they are also independent, read only through $G$ and never seen. A hidden $hk$ is likewise never seen. A *release*, a proved bundle handed out, is the host's own or that of a copy of it. Held keys log one $m$ for each ring, whoever asks, and a plan counts as mined if its $m$ is.

### Hosts and events

**30. Honest hosts** (privacy; S7.2–4). Honest hosts run S7 with the branch's constants. Fixed lists say which branches, types and wallet formats a build or a carrier serves. Send records are never blank, wallets are those of S7, and deposits do not take the ring route.

**31. Wallet formats** (results on secret keys). A format has S7's layout, or the widths given in [the bounds for many approvals](approval-count-bounds.md), and fixed lengths. Its Gen and Encaps are seeded. Decaps is total, and so is Encaps on a tested $ek$. The KEM's failure rate $\mathsf{cor}$, and Theorem B's other KEM terms, are those of the worst released format. Scan reads whole blocks under every released $par$ (in Theorem B, those that the build lists), and for a shared account uses the roster of the call.

**32. What events read** (all but Theorem M). All events but Frz read mined bundles, actions, outputs and mints, and every $`\mathcal{N}_f`$, pruned or not. Lost skips fillers. A policy's pads stand from seat $N$ on. A name is "not yet inserted" if it passes V3.

**33. Showing a name** (all but Theorem M). An action *shows a name* of a note $o$ if some $nf^i$ equals some $nf_f(o)$. A bundle *shows* an $a_g$ only as a descriptor. Dev binds only bundles with a logged $m$. In these, an entry's input must show $`nf_{e+i}`$ for $i\le p$, while the names of dummy inputs are free.

### Conventions of particular results

**34. Tips** (privacy). A *tip* is a posted block that ends a chain as in line 12, or for $\mathcal{F}$ one reported to do so. The functionality, the stop Stray and the trials read no other block. Scans, credits and terms are those of honest accounts. Credits and spent marks are kept for each tip.

**35. Operations** (S6.1, S6.5–6). The operations take passing objects at one tip, with their memos and signatures. They fill one merge proof's slots at a time, and list V8's pairs anew. In S6.5(b) and (c), two bundles are *rivals* if they show one name, or both take or both make one id. There (Tr) passes together whatever it passes apart, coinbases included, if no two are rivals.

**36. Supply** (A(a)). Sup is read against $pool$. The claim about coins plus $pool$ takes S6's transparent pool, with its rules C1–C7. Only bundles' $tp$ and the coinbase make coins. Every id taken is a coin and is then gone. Both take effect within the block itself, and other coins keep their values. V11's fees are those of the block's bundles (S6's bare payments are not covered), and the height and branch fix the subsidy.

**37. Moves** (privacy). Moves are classical, and first test the formats and ranges of their arguments, and that lists fit. Slots, depths, positions and lists are arguments. Slots take tops. A batch of merge proofs has one depth and, in each round, distinct positions. A list names only the object's tops, with unmerged groups in full, and the heads of groups in its live slots.

For the stops, bytes hold a value only if it stands in its own field. A trial's $ow$ and $cm$ count, on either side of Meet, only once its zeros, $i$ and range fit. Guess reads memo parts 0 on tips, where the zeros fit. At Addr and in Theorem B's corollary, a *draw* is a locator or a handle's $iv$, and never a key's index or an order. A repeated draw is identified with the first only within one account and $par$.

**38. Retries** (S7.4). Here $q$ is a retry of an earlier plan $p$. Hosts and their copies keep S7's Rule. They show the rows of past payments before $q$ is approved, and prove $q$ on views whose $`rt_{l_0}`$ is the one scanned. Each doubt has its own $`h^{*}`$, which bounds every anchor $l$ sent, proved or planned so far, on any host and any fork. The plan $p$ is near, or else was made on $q$'s host and is proved nowhere after the doubt. Its account and $par$ are scanned. Declaring doubts and heeding the rows is up to the user.

**39. Sweeps** (S6.2, S7.1(c)). A *sweep*, which gathers a restored wallet's notes into one, takes distinct notes and $t$ distinct seeds. It uses S7's $R$ and seating, and the next block's branch. The claims about it hold unless Dev or a collision occurs.

**40. Members' calls** (all but Theorem M). The call Pair takes an account name alone, shows it and, on approval, gives out the member's line. Members' other calls refuse any seat from $N$ on, where $N$ is the number of lines and seats count from 0. Addr needs the receipt $\tau$ for the account name and $Wd$ that this very call computes. The ring route is for solo accounts only. On it, $kd$ is the device's own $kd^{\circ}$, which it rebuilds, and $\sigma=0$ at $g=0$ instead of at $g=C-1$.

**41. Points and positions.** In S2–4 the points of one interpolation are distinct, as are cells, sites and the positions of one vector. Strata are disjoint. Unused positions in the vectors of S4's step 2 are 0. Vectors of challenges are as long as their indices require, and challenges have their stated distributions. Where S1–S4 or Section 3 leave a length, range, order or position unsaid, Appendix A of [the design](logged-design.md) defines it, as far as it goes. For example, a merge proof's position in its batch is below $2^{\text{depth}}$.

**42. One opening** (all but Theorem M). An input's $cm$, $cw$, $y^i$, $v$ and reads of epoch trees all come from one opening. The digest $D_g$ takes the same $ow_0$ (at $g=0$), $w$, $cap$, $`l_{\max}`$ and $kd$ as clauses 1, 3 and 5.

**43. Proof types** (A, privacy, S6, S7, S9). The group, approval, merge and block proofs are those of S2–4, in either stage. They take S10's parameter sets and grinding bits, S1's capacities $K$, S4's 105 shapes and $d=60$. Other types are not covered, among them S10's variations and the [shorter device replies](../signing/shorter-device-replies.md). The pages on [the masked merge tree](../zero-knowledge/masked-merge-tree.md), [lifting anchors](../sets/anchor-lifting.md) and [hiding](../zero-knowledge/logged-design-hiding-proofs.md) read this list with types of their own. Theorem M and S2–5 stay general, for proofs compiled as in Section 3.

### The prototype against the list

The design's [prototype](logged-design.md) (Appendix B there) has a reference device, emulated firmware and two validators. The reference device shows the account name, $t$ and $N$, and at founding the seat. It refuses seats from $N$ on and blank send records. Screens protect only those who read them: each theft described in that appendix is refused by a scripted user who does, and is mined otherwise. The prototype departs from these lines.

- **Line 2.** The validators take the group proofs' tables, with their copy of $M$, on the digest in the branch's record. With a zero matrix, $rk$ would not depend on the key, so an approval proof would show nothing about who made it, and the bound on theft would not apply.
- **Line 4.** Both validators burn the minimum price for a coinbase's coins as well as for its mints past the first.
- **Line 9.** The tests above are separate programs, and both validators take the group proofs' tables as correct. The first rebuilds the block proof's programs and the approval proof's table and compares them, and the second tests digests and ranges.
- **Line 18.** All dates are fixed at genesis, and all branches share one timing. Separately, two nodes of [the extended Lean validator](validator-further-theorems.md) can share a branch's name but disagree on the next upgrade.
- **Lines 24 and 25.** The reference device refuses the blind $k=0$ (the design's $\alpha$), which no rule asks it to. The emulated firmware covers Approve alone, and signs three requests that the reference device refuses: one with a blank send record, one with another seat's pad, and one with $k=0$.
- **Line 26.** The firmware's one screen, for Approve, shows $t$, $N$, the seat and a digest of the account name.
- **Lines 28 and 38.** The tests hand rosters to devices directly, and the host keeps S7's Rule in part.

Both validators accept any small cap on the room in a block, and a toy chain with too little room [halts for good](../../code/systems/logged-design-premises/room_halt.py).

## Part 2. Theorem A in Lean

### How to assume that collisions are hard to find

The hash $H$ is a fixed function that compresses, so it has collisions, and a theorem that assumed otherwise would say nothing. Following [Rogaway](https://eprint.iacr.org/2006/281), the main page instead builds explicit programs, the *finders*, which rerun a successful attacker and output a collision. It assumes that these particular programs rarely succeed. Lean does the same: it defines the finders, and takes bounds on their success as hypotheses.

But a definition in Lean need not be a program. It can say "choose any head that opens $d_1$ and passes Tie". Some of a head's Merkle siblings are free, so many heads open the same digest, although nobody knows two of them. If the prover draws those siblings at random, the chosen head will almost always differ from the prover's. The finder would compare the two, and "find" a collision in a payment that nobody attacked. The hypothesis would be false and the theorem vacuous.

So it matters what the finders are allowed to read, and whether the hypotheses are known to hold anywhere.

### The implication

Fix maps $H,F,P$, an identifier $pid$, an undo depth $\delta$, and one verifier for block proofs. For each branch fix types from S10's sets, with $d=60$. The attacker and the honest parties together are one classical program, and the oracles $G,G'$ are ideal and lazily sampled. The program makes at most $T$ queries, including those of the validator below. Its queries hold at most $T$ *pointers*, fields that are read as earlier answers, counting repeats. It outputs a list of moves, each a block with its items or an undo, together with requests, openings of notes and policies.

The validator V° tests less than V does. It runs V1's tests of ranges, shapes, memo digests $\mu$ and type, then V2–V7 and V9, V10's limits on room, heights and epochs, and the ranges of mints. Any further test is modeled by a bit that comes with the move. V° is pruned as in Lemma 3 of S6 and line 14.

The transparent pool enters through a condition on runs. A run *counts* if, on V°'s final chain, no transparent input repeats or has id 0, every bundle with $`vbal<0`$ has a transparent input, and all data are in format, with $t\le 16$. For the pool of S6, Theorem C-L gives the clauses on repeats and on $`vbal<0`$, unless the calls that give txids collide on 255 bits. The log keeps the requests that pass Approve's tests of ranges, of $kd$ and of the sums round the ring. Throughout this part Dev is Lean's, which is slightly wider than the main page's: it also counts other memos, another expiry or another $tp$ under a logged $m$.

There are five hypotheses.

1. *Circuits.* A group's constraints, at the type that V° picks, imply clauses 1–5 with values in range. The approval proofs' tables compute $F$ and $P$. Leaf proofs fit the gates of merge proofs and meet (Al). Merge proofs use the weights that Lean lists for them, at size $j=31$ or $35$, which is room for $64j$ hash calls. The hash $H$ is a sponge whose permutation the gates compute.
2. *Block proofs.* Block proofs follow S4, with (EQ) in one direction: a table that meets the constraints gives items that pass. Their reader is sound round by round, with error $2^{-133}$. In (b), and on the schedules of (c), it is Lean's own reader, which returns the one table that the first tree names. Bodies, heads and witnesses are parsed from what is committed.
3. *Formats.* Lines 2 and 5–8 hold, and challenges are uniform on the sets from which the proofs draw them. In (a), at one timing, an answer may also be refused by a test that reads only the answer, the type and the round, so long as no challenge comes more often than grinding and a uniform draw would give it. The bounds on queries and pointers, (4) and (5) are then read of the program that the proof sketch builds on an oracle without such refusals.
4. *Size.* We have $`N^{*}\le 2^{46}`$, counting slots, groups, approval proofs and items over all moves whose block proofs are accepted, in every run and rerun. A move counts whether or not V° adopts its block, and whether or not the block is undone later. In (a), at one timing, this can be dropped for the level 1/2 at $T\le 2^{111}$. The extractor works on at most eight slots or groups for each query, and $8T$ in place of $2^{46}$ keeps the bound below 1/2 (`both_unsized`).
5. *Collisions.* Take Theorem M's finders, with every approval proof selected and decoded, and with that theorem's free parameters $e,\alpha_0,\nu_j$ chosen for each figure below. Each finder succeeds with probability at most $T/W$ times its mean number of runs, where $W$ is the work factor for the width of its collision. The event (Sc), a collision on 255 bits among the hash calls made in the clear (those of V°, Tie, the logged requests and the openings), has probability at most $T2^{-127}$.

Hypothesis (4) limits the attacker, who picks the moves. We argue that it can be met at no loss if, on every branch, V°'s further test includes S1's caps on a block and refuses items and nodes that V6 does not ask for. The program has already made V°'s queries, so let it output only the blocks of V°'s final chain. By part (c) below V° accepts them again, and the events read no other block. A block then [counts](../../code/systems/logged-design-premises/sizes.py) at most 58,496. Since V10 allows bundles only below height $2^{25}$, a chain counts less than $2^{40.9}$. On a schedule with a deeper note tree, the same count gives (4) up to height $2^{30}$. Hypothesis (5) and the gaps in part (b) are then about this program.

For a collision on $n$ bytes we take $W=0.7071\cdot 2^{4n}$, the birthday cost divided by $\sqrt{2}$ as in Section 2, and we write $W_d$ and $`W^{*}`$ for the values at 60 and 62 bytes. The *full* reading uses each width's own value, except that it takes $W=2^{255}$ at 64 bytes, where the security claim of [Bertoni et al.](https://eprint.iacr.org/2023/342) for our $H$, TurboSHAKE256, puts the cost at $2^{255.5}$. The *capped* reading assumes less: it prices every wider collision like one on the 60-byte digests, at a birthday cost of $2^{240}$.

The finders' work grows as the square of the attacker's. So at the figures for $1/2$ below, (5) is taken close to the cost of a collision, on Section 2's machine with free memory. The capped reading has $W=2^{239.5}$. At S10's parameters, extracting witnesses [takes](../../code/systems/logged-ledger-theorems-stages/bits/reruns.py) up to about $2^{15.6}\,T^2$ on average, or $2^{237.8}$ at $T=2^{111.1}$. Filling the octets' columns takes about $2^{238.4}$ at $T=2^{120.2}$.

**Theorem A-L (Theorem A as an implication).** Assume hypotheses (1)–(5).

(a) The probability that a run counts and Sup, Dbl or Dev occurs is at most $1/2$, or at most $2^{-20}$, if $\log_2T$ is at most the figure in this table. The last row does not need (4), and takes the two finders of Lemma S9.2 in (5).

| Types admitted | Capped, $1/2$ | Capped, $2^{-20}$ | Full, $1/2$ | Full, $2^{-20}$ |
| --- | --- | --- | --- | --- |
| With merge proofs | 111.1 | 101.4 | 116.3 | 104.9 |
| No merge proofs | 112.7 | 103.2 | 118.9 | 104.9 |
| No merge proofs, and one stub for each octet | 120.2 | 106.8 | 123.9 | 106.8 |

(b) Let the nine elements of the Hankel matrix $M$, and $`U<2^{118}`$ keys $ask_i$, be uniform and independent. The keys are never revealed, and their $vk_i$ are public. The program may ask for approvals. Each logs a passing request and returns an approval proof on its $m$ and $\mathrm{Com}(vk_i;k)$, made with fresh true randomness, and each round of that proof counts twice in $T$. Let all approval types share one layout and one circuit, and let (4) and (5) hold in the game where approval proofs are simulated. Then the probability that a run counts and Thf occurs is at most the bound from the first two rows of (a), plus

```math
\Delta_1+\Delta_2+2\Delta_3+T^2(2^{-479}+2^{-256})+U2^{-119}.
```

Here $\Delta_1$, $\Delta_2$ and $\Delta_3$ are the gaps between games when the hashes of salted columns, the $vk_i$ and the first digests are replaced by uniform values. The bound is a mean over the elements of $M$, and (5) is needed only in that mean. The design reads those elements from $G''(pid)$, at the one $pid$ of line 2.

Freezing reduces to theft. On a run that counts, let Frz's hypothesis and guard hold. Let the entry's inputs be distinct and named, let its policy be named, and let its $t$ seats step as in clause 5. Then the search for dummies ends (with no cap on tries), the wallet's own witness of every group meets the relation, Tie holds, and the bundle passes V1–V4 beside other bundles' names. The only exceptions are that Thf occurs, that a dummy's seed $s$ repeats, or that two calls made in the clear collide. The last two stay as a term, which the main page bounds.

(c) The verdicts of V°, and the statements that it builds, are those of an unpruned validator that undoes no deeper. This needs none of (1)–(5). The whole theorem, except the table's last row, also holds on schedules that meet B1–B8 of Part 3.

*Proof sketch.* The statement is our reading of several Lean theorems together, all listed in [the main page's index](../../lean/systems/logged-ledger-theorems/Join/Statements.lean). The rows of (a) are `both_tied`, `sealed_tied` and `stage1_tied`. The tied forms price each collision at the width that its finder compares. `both_parsed`, `both_spec`, `drawn_named` and `stage1_spec` are the cases with Lean's own reader. The forms `spec_mean`, `both_mean` and `stage1_mean` average over the ledger's constants. Part (b) is `both_raid` and `raid_bytes` for approvals under one type, `both_theft` and `branch_theft` for several, and `raid_stuck` (by way of `Fm.frz`) for freezing. Part (c) is `pruning` and `pruning_trail`, and under B1–B8 it is `branch_pruned`, `branch_trail`, `branch_spec`, `branch_theft` and `branch_stuck`.

The bounds named `both_` (with `both_branch`, in this page's folder) and `drawn_named` start from the merge proofs' weights, as (1) does. The others start from a hypothesis `Built`, which Lean derives from those weights (`Both.built_of`).

All these bounds take an *exact* oracle, whose answer to a round passes with probability $2^{-b}$ and then gives an exactly uniform challenge. No oracle that answers in bytes is exact, since some challenges avoid a subfield or an axis, and the sizes of those sets do not divide a power of two (`Spec.size_dvd`, `exact_not_bits`). A merge proof refuses an answer whose $\theta$ is barred, which is one passing answer in $2^{64}$, far too many to neglect at $T=2^{111}$. A group proof in the prototype takes the first of four words that is not barred, and refuses if all are. Neither draw gives a challenge more often than a uniform one (`first_le`). So let each answer carry spare challenges, independent of its bytes, which stand in where the bytes are refused, with the probabilities that make the oracle exact. A program against the oracle in bytes becomes one against the exact oracle that ignores the spares and, through the further test, drops each block that would pass only with them. The two runs break the ledger with the same probability (`refused_same`). This gives (a) at the same figures for the oracle in bytes (`both_refused`, `sealed_refused`, `stage1_refused`, `unsized_refused`), for block proofs that read no spare (`Blind`). Under that premise the equation applies to the other forms of (a) at one timing too, which Lean states for the exact oracle only. Refusals that depend on earlier challenges, as at a root of the group proof's modulus, are part of the further test. ∎

A good deal of the proof systems is inside these theorems. The error of the block proof's reader (Theorem S4.3) is bounded there by `kappa_in_game`, given hypothesis (2). For the item types defined in Lean, `seal_reader` needs no (EQ), which `seal_heads`, `seal_lows`, `seal_full` and `seal_tops` prove as in Lemma S4.2. The tables by which a merge proof checks its slots (Lemma S2.4) are verified, in both directions, in `lists_tabled` and `mixed_tabled`. These cover $j=31$ and $35$, the sizes that S2 gives to the three capacities of line 43. [A program](../../code/systems/logged-ledger-theorems-soundness/slots) finds the same cells and test monomials in the prototype's merge proofs. That the group proof fits the gates is part of (1).

For theft, Lean leaves the three gaps as symbols, where the main page bounds them by advantages against a PRF and AES: $\mathsf{prf}$ for each of $\Delta_1$ and $\Delta_3$, and $U\,\mathsf{prp}$ for $\Delta_2$, one hop for each key. The design's device also derives its keys and its prover's randomness from the seed, and repeats its reply to a repeated request. Passing from that device to the game of (b) is hop 1 in the proof of Theorem A, which Lean does not have. It needs (Bd), and adds one more $\mathsf{prf}$ and $T^22^{-255}$. The latter is $2^{-17.2}$ at $T=2^{118.9}$, the largest figure that (b) takes from the table, and $2^{-26.6}$ at the $2^{114.2}$ of Theorem T-L below.

Building the oracles from BLAKE2b, as in S5, costs [up to two bits](../../code/systems/logged-ledger-theorems-stages/bits/table.py), the gap between the ideal and the bridged rows of Section 9.

### Five conditions

To read Theorem A-L as a bound for the design takes five further conditions, which lie outside Lean. For theft it also takes hop 1, as above.

- **Decoders read fixed cells.** A decoder that ignored its input would bring back the free choice of head. The theorems above hold for any decoders that meet their hypotheses (for `drawn_named` and the bounds named `both_`, slices are parsed from the word), and `sealed_read`, `stage1_read` and `both_read` in [ReadBounds.lean](../../lean/systems/logged-design-premises/Checks/ReadBounds.lean) specialize them. There the block proof's reader spells each item from the cells of its own hash calls, under item types that may differ as those of S4 do (four or six names in a head, 0 to 8 steps in a top's climbs). Each witness bit is a fixed form of degree at most 4 in the decoded rows, slices are parsed from the word, and defaults are blank. The positions of cells and the forms are the circuits', and we take them from S2 to S4. The entries and siblings of the reads of epoch trees, which are most of the witness's bits, have no fixed place but the inputs of calls, one round behind the rows. An entry has degree 3 in them, and a sibling, the sum of both halves of its node's block and the output of the call before, has degree 4. `read_forms` in [ReadForms.lean](../../lean/systems/logged-design-premises/Checks/ReadForms.lean) gives forms of degree at most 4 for both, on a leaf and 19 nodes under the real permutation. Every other field is affine in the rows.
- **A choice takes the first.** Where several of the items read would fit, Lean chooses one. A program would take the first.
- **The reader and the simulator can be run.** The tied bounds hold for any reader as in (2). We take the program of [the flat block proof](../short-proofs/flat-block-proof.md), which decodes level by level and gives up on a bad challenge, and for which Theorem S4.3 proves (2). Lean proves (2) for another reader, which returns the one table that the first tree names. The other bounds use that reader. It is a function of the logged queries, not a program, and for a block proof of more than one level a program is sure to find its table only when no challenge is bad. For theft, the simulator of approval proofs is a distribution in Lean, and S3 samples it.
- **Runs take time $T$.** Lean counts queries and runs, and no call of $H$. We read $T$ as the main page does: the total work of all parties, with the calls of V°, of Tie and of Approve on each logged request, and with $2^{12}$ calls for each opening that the program outputs. The bound on (Sc) needs this. An opening can be written down with no call at all, yet (Sc) compares its names for all $2^{10}$ epochs (`opening_calls`), and Lean lets the program write the log, where a request has up to $2^{11}$ names. For a random function, $n$ calls collide on 255 bits with probability about $n^22^{-256}$. If $T$ covers all the calls, this is below $T2^{-127}$. Otherwise [the bound fails](../../code/systems/logged-design-premises/sizes.py) for a program that only writes openings, fewer than $T$ of them: $2^{110.1}$ at $T=2^{111.1}$, or $2^{114.6}$ at $T=2^{120.2}$. Half as many requests would do.
- **The real circuits and parsers meet the hypotheses.** This is line 9. The instances below are toys. For theft, for freezing and on schedules, Lean has the exact oracle alone, and we argue the step to bytes as above. Approval proofs refuse no answer, so the spare challenges leave the device's runs unchanged.

Two toys mine a payment. `paid_120` meets every hypothesis of `stage1_tied` at $T=2^{120}$, and `paid_111` every hypothesis of `both_tied` at $T=2^{111}$. Except with probability $2^{-8}$, each mines a mint and then a payment that spends it. So the hypotheses behind both figures are consistent with a ledger on which someone pays. In `paid_111` the program runs the device's prover itself for the approval proof, one merge proof, with one slot and of size $j=31$, carries it with the group, and the block shows only the head and the top. Read returns the merge proof's word or 0, and no finder wins on either. In both toys the group's header carries its witness in the clear, the block proof tests each item by one public word and its reader returns the honest data, the hashes are toy functions, the log of approvals is empty, and all parties are honest, at one timing. In the setting of `paid_120`, a program that makes no query brings about Sup on every table, so there (5) fails (`broke_120`, `Case.Broke.not_hyp`). The program in the proof knows one collision, a second opening of the minted note at 1,000 in place of 100, and so shows more than the pool holds (`fake_cm`, `fake_sup`).

Two more toys mine such payments with the decoders fixed. `paid_read_120` and `paid_read_111` meet the hypotheses of `stage1_read` and `both_read`, and mine except with probability $2^{-8}$ and $2^{-7}$. Their block proofs have one level, their rows compute the items' hash calls, and the reader spells each item from those cells. One toy sponge, with a linear permutation, hashes for the ledger and for all proofs, the forms that give the group's witness are constants, and the program mines only once the reader returns its own data. The toy of `paid_111` also meets the hypotheses of `both_unsized` (`unsized_111`) and, at one value of the constants, of `both_mean` (`mean_met`).

Each of these toys runs on the exact oracle. On an oracle of uniform bits, whose challenges fall short of uniform by as little as one likes, idle parties meet the hypotheses of the forms with refusals (`refused_met`, and `leaves_met` for the rows without merge proofs), and block proofs close even so (`Types.bits`). No toy mines a payment on such an oracle. In the other instances of Theorem A-L the parties are idle and V° accepts no bundle: the index's `all_met`, `seal_met` and `named_met`, `read_met` and, for (b), `raid_case` have statements of fee 0, and the toys for the bounds on schedules have no group type (`theft_case`, `supply_case`) or statements of fee 0 (`branch_met`).

### What the finders read

Two restrictions keep free choices out of hypothesis (5).

(i) In the first two rows of (a), and in (b), a group's head is one that was read from a block proof, or a fixed default if none fits.

(ii) A collision on columns counts only at a group that is present in its octet, and at a position that was opened. A collision on witnesses counts only if the event being bounded occurs and each decoder has $v$ columns, all but $e$ of them *clean*: they agree with some one choice of the prover's table of columns, and each is opened by a transcript that is accepted on that table. (Here $v$ and $e$ are those of Section 4.) So absent groups, short lists of columns and the first stage's decoder, which is itself a choice and not a program, give a finder nothing for free.

The next theorem traces each collision that a finder counts back to the runs. Here and in the rest of Part 2, timing stays as it was at genesis. Call a body *obtained* in a run if it was read from a block proof, simulated by the game, or sliced from a word that Read recovered from a merge proof.

**Theorem D-L (what finders read).** When a rewinding finder wins on digests or columns, the collision is among the strings of two obtained bodies, one from the run and one from a replay. Every selected head was read from a block proof, or is one fixed default.

Every witness that counts is decoded from the opened columns of obtained bodies. For a group type that meets `Built`, at least $\bar{k}$ of those columns agree. Any solver of the decoding equations then gives the same witness, provided that it returns the quotient of some solution, and 0 if there is none.

The ports in (Sc), and the strings searched in Theorem T-L, come from such heads and bodies, from a default, or from the openings written for approvals.

*Proof.* The claims on collisions and heads are `dev_reads`, `col_reads`, `wide_reads` and `Game.head_reads` in [HeldReads.lean](../../lean/systems/logged-design-premises/Premises/HeldReads.lean). For the finders of the first stage they are `Flat.dev_reads`, `Flat.col_reads` and `Flat.part_reads` there, with `Game.Stage1.out_reads` and `Game.low_reads` in [Outs.lean](../../lean/systems/logged-design-premises/Premises/Outs.lean). The count of columns is `Seven.sure` in [Canon.lean](../../lean/systems/logged-design-premises/Premises/Canon.lean). The claim on solvers is `Kit.Built.dec_any` (and `decA_any` in `Witness`, for the first stage), and those on ports and strings are `Game.names_reads`, `Game.names1_reads`, `Game.split_reads` and `World.held_reads`, all in [Joined.lean](../../lean/systems/logged-design-premises/Premises/Joined.lean). In these statements "read from a block proof" means shown in a block that is marked as accepted. The remaining steps unfold definitions, and we check them by reading: that such blocks hold the reader's outputs, and what the finder on ports and Read's decoder take as input. ∎

The bounds do not use this theorem, which describes their hypothesis. It excludes a free choice only under the first of the five conditions, since the maps from committed data to heads and bodies are the decoders. A small game, `toy_free`, shows restriction (i) at work. Its prover draws one key bit that the truncated digest forgets, so every first digest has two heads. The game mines a spend of two groups, one under a merge proof and one directly, and still meets (5). Without (i), the head under the other key would be admitted, and it collides with the head that was read (`unseen_head`). This game has toy sizes and no block proof, and its merge proof's header shows the key.

### Theft in the first stage

Theorem A-L decodes every approval proof, which costs bits. To rule out theft it is enough that an approval proof's witness exists. Using this, Lean reaches the main page's capped figures for the first stage, up to the same three gaps.

**Theorem T-L (theft in the first stage).** Take Theorem A-L(b) with no merge proofs, approvals requested under one type, and $U\le 2^{50}$. Let V°'s further test refuse a block unless each record comes with all groups of its octet, on the same stub. Drop (4), and replace Theorem M's finders by three, bounded as in (5). Two are those of Lemma S9.2, here rewinding octets and new approval proofs. An approval proof is charged $`1{,}025\,T/W^{*}`$ for its columns, and its witness is not read. The third searches one run for a collision under first digests, and is bounded by $T/W_d$.

Then, in the capped reading, the probability that a run counts and Thf occurs exceeds $\Delta_1+\Delta_2+2\Delta_3$ by at most $1/2$ if $\log_2T\le 114.2$, and by at most $2^{-20}$ if $\log_2T\le 104.5$.

*Proof sketch.* This is our reading of `thief_bytes`, under the same five conditions. It follows the proof of Lemma S9.2. The main page reaches the same figures another way, by case (S) of Theorem M. ∎

The hypotheses hold together at $T=2^{114}$ in two toys that mine a payment, with the three gaps at 0. In `spent_114` the parties ask the device for one approval, and V° accepts the spend of the named note under it, except with probability $2^{-8}$. In `paid_114` they spend their own note under an approval proof of their own, which the finders rewind, and drop the device's answer. The toys' limits are those of `paid_120`, with one request in the log, and their hash gives all keys one policy digest. The event itself can occur: the payment of `paid_120`, once its note and policy are named, is a theft (`theft_occurs`).

Both theorems on theft fix the victims in advance. Theorem A(d) passes to victims chosen adaptively by guessing the account, and which of its seeds stay secret. It takes the bound of A(b) at $U=16$, and multiplies every term but the one for (Sc) by a bound on the number of guesses, summed over the solo keys and account names that are called. Among $2^{30}$ solo keys this leaves 94 bits at $1/2$ and 75 at $2^{-20}$, in either stage (Section 9, S10). Lean checks only the number of guesses within one account name. A theft from a 2-of-3 account, for example, leaves at least two members who neither lost their seeds nor approved, and there are three pairs to guess from.

**Lemma G-L (the count in A(d)).** Let all named policies have the $t\le N$ of one account name, with $N$ seeds for its $N$ seats, and let no seed's key open two seats. Let a seat whose upgrade word is not 0 be named as unopened. Then Thf against the seeds that are unrevealed at the end implies Thf against $N-t+1$ of them, which form one of $\binom{N}{t-1}$ sets.

*Proof.* In Lean, as `View.guess` and `guesses`. ∎

### Accounts, coins and wallets

The remaining theorems are the deterministic steps of results about using the ledger. They have no probabilities. Collisions among the hash calls that a statement lists, forgeries, Thf and Dev are excluded by hypothesis where needed.

The first returns to the example that opened this page. If devices refuse seats past the end, then comparing digests and seats does put every honest member in the roster.

**Theorem F-L (founding; S7.1(a) and (b)).** Of $N$ members, let $t'$ not be honest. Suppose the following.

- Each call of Confirm or Addr parses its bytes $X$ as a roster, writes its own line at a seat below the number of lines, and tests that the leaves increase.
- An honest member approves a Confirm on the intended account name only if it shows the intended $t$ and $N$, and every honest member has made a Confirm from its own store, with the same $Wd$ and at distinct seats.
- Each honest Addr follows its member's approval of the same account name and $Wd$.
- No values $Wd$, $kd$ or $hv$ of these calls collide.

(a) A roster that an honest member approves under the intended account name has the intended $t$ and $N$, and has each honest line at a seat of its own. The honest leaves differ. Its $X$ lies in every honest store and, if two members are honest, parses to the roster. An honest Addr under that account name has such a roster.

(b) Let $kd$ be the digest of such a roster, and let the honest keys be held. Let the roster's own policy be named, with the honest seats opened and the others not. Its digest is $kd$. Unless Thf occurs, an action that shows a name of a named note $o$ on $kd$ has entries on its $m$ and $cw(o)$ by $t-t'$ honest members. Suppose also that $`t'<t`$, that Dev does not occur, and that the calls of $o$ and of the entries' inputs do not collide. Let the entries of held keys pass Approve's tests and put their change on their own $kd$, under the values that the device derives. Then the bundle's change is the note on $kd$ that an honest member's entry on $m$ built.

Unless Dev occurs, an output that a logged request builds on $kd$ is, once mined under the request's $m$, a note on $kd$ of the logged value, less the fee in the case of change.

*Proof.* In Lean, (a) is `Fnd.RunPress.founded`, `Fnd.RunPress.shown` and `Fnd.RunPress.apart`, and (b) is `Fnd.Places.kd`, `Fnd.moves`, `Fnd.change` and `View.paid`. ∎

Part (b) has to say which policy and which note it means. Since $H$ compresses, a policy with fewer than $t$ seats may share the digest of a roster, and under such a policy every spend counts as theft. In a toy hash this makes the first claim true, for some policy on $kd$, of a roster with no honest line (`some_policy`). For the policy that opens none of that roster's seats it is false (`own_policy`).

Sup concerns only the shielded pool. The next theorem adds the transparent coins, so that the whole supply is accounted for.

**Theorem C-L (coins).** Let bundles take unspent coins at their values (a coinbase's from the next block on), remove them from the set, and pay out $vbal$ more than they take. Let only bundles and coinbases make coins, let all this take effect within the block, and let other coins keep their values. Let V11 hold with the block's own fees. Then coins plus $pool$ rise by at most the subsidy in each block. On a chain whose blocks all meet these conditions, from the empty state on, coins plus $pool$ are at most the subsidies so far. So are the coins, the mints in flight and any distinct live notes for which Sup does not occur, taken together.

Start from the empty state, under S6's rules C1 and C5–C7, with positive dating heights (line 4). Let each bundle take the ids that its $tp$ names, and let distinct ids parse to distinct triples of txid, index and date. Such a chain meets the conditions of the first paragraph. Suppose that the calls which give the bundles' txids do not collide on 255 bits. Then no id is made or taken twice, and every bundle with $`vbal<0`$ has a transparent input. This is S6.7(a) for the two clauses of (Tr) that the proof of Theorem A-L reads.

Assume C2–C4, let each accepted proof's witness be given, on ports that pass Tie, and exclude forged approvals and collisions among the calls of V, Tie, the witnesses, the owner's words and its policy. If a coin on an owner's word $aw$ is taken, then the owner's key signed, or $t$ seats of the owner's policy each are not held or have an entry on $m$. This is the step behind S6.7(b).

*Proof.* In Lean, the three paragraphs are `block_le`, `Led.issued` and `View.backed`; `Pool.led` and `Pool.tr`, by way of `TxidRuns.once`; and `owned`. ∎

A wallet finds its notes by *trials*: it decrypts each memo and recomputes the note's commitment. A trial repeats the calls that the payer's device made, so it passes if what was mined is what was approved.

**Theorem L-L (Lost and A(c)).** Let the oracle's roles and the KEM be any functions. Let masks undo themselves and fields parse back, and let all wallet formats hold the value and memo text at one position. Take a bundle with the $m$ of a logged, passing request, and suppose that Dev does not occur.

If Decaps is correct, the owner's trial passes on an output built from its address string, with the logged value and text. If the change and memo part 0 are built on the owner's keys as in S7, the trial passes on the change, with value $w-\mathrm{fee}$ and the logged send records. It also passes on a mint to its handle. Barring collisions among their calls, two passing trials of one kind at one output give the same note and text, under any accounts and formats.

*Proof.* In Lean, as `Wal.finds`, `Wal.finds0` and `Wal.findsM`, and `Wal.one`, `Wal.one0` and `Wal.oneM`. The steps are those for Lost and (c) in the proof of Theorem A, and the claim on mints unfolds the definition of a handle. In the last claim, the calls are those of the two openings and those by which the two trials derive $rcm$. ∎

The next theorem takes valid chains of Section 3, with witnesses given for all groups, on ports that pass Tie. It excludes collisions among the calls of these witnesses, of V and Tie, of the requests and policies that it names, and of the note trees on which $q$ is proved. Hosts and clocks enter only as conditions on rows and anchors.

Suppose that a user has lost track of a plan $p$, and wants to retry the payment as $q$ without paying twice. If $`h^{*}`$ bounds the anchors used so far, a default plan can cite no anchor above $`h^{*}+2{,}048`$, and an anchor lives for 4,096 blocks. By height $`h^{*}+6{,}144`$, then, such a plan is either mined or dead. The wallet scans the chain up to there, and shows its own payments as *rows*.

**Theorem O-L (paying once; S7.3 and S7.4).** Let $\Lambda\le 4{,}096$ and $`l_0\ge h^{*}+6{,}144`$. Let the rows show every change whose trial passes below $l_0$, on the scanned chain and accounts. Let every release of $q$ cite an anchor $l\ge l_0$ on a tree that has that chain's $`rt_{l_0}`$. Assume the conclusion of Lemma S7.2 for $q$: its descriptors appear only with the core and roots of one of its releases. Let $p$ be a passing request whose change and memo part 0 are built on a scanned account's keys as in S7, and let one of these hold.

- (i) It has $`l_{\max}\le h^{*}+2{,}048`$, fewer than $t$ seats of its policy are not held, no approval is forged, and all entries of held keys for its ring have its own $m$.
- (ii) It has $`l_{\max}\le h^{*}+2{,}048`$, and S7.2's conclusion holds for it.
- (iii) None of its releases cites an $`l>h^{*}`$, and S7.2's conclusion holds for it.

If one chain shows the descriptors of both plans, then $p$'s $tp$ and send records were shown in the rows.

*Proof.* In Lean, as `once` with `wait_suffices`. The steps are those of the proofs of S7.3 (`carried`, `Guarded.is`, `credited`) and S7.4. ∎

**Theorem R-L (restoring; S6.2).** Take a valid chain that meets (Tr) and Tie, with a log of passing requests, on which Dev does not occur. Take notes as in S6.2: distinct, named, live, leaves under a root $rt_l$ that the next block may cite, with no collision among their calls, and on one named policy with fewer than $t$ seats not held. Take S6.2's ranges, fee and cap, S7's $R=\max(t,\min(C,2))$ with the branch's number for the 2, and $t$ distinct opened seats. Let the devices rebuild the notes and list the next block's branch. Suppose that a proof type, room in the block and an epoch remain, and that V1 refuses nothing beyond its stated tests.

Then the sweep passes the modeled tests of S7 at each seat, and one of the seats is held. If the block has no other bundle and no new mint, it meets Lean's forms of Frz's hypothesis (the notes are leaves under $rt_l$, and fewer than $t$ seats are dirty) and of its guard (V1, V2, room and epoch). If the change and memo part 0 are built on the policy's keys as in S7, then the owner's trial passes on the sweep's bundle, with the sum of the notes less the fee.

*Proof.* In Lean, as `sweep` and `sweep_back`. ∎

The other parts of Frz's hypothesis and guard, on entries, replies, the block's proofs, the caps, V8, V11 and V12, are treated in the proof of S6.2.

Each of these theorems, and Lemma G-L, has a toy instance of its hypotheses, which [the folder's README](../../lean/systems/logged-design-premises/README.md) lists. Many use a hash that compresses. Those of G-L, F-L and R-L include a 2-of-3 account, and those of O-L include a fork and a chain at the design's timing. The folder also has broken variants, which show that these hypotheses are needed:

- G-L fails if one seed opens two seats, or with $N-t+2$ seeds.
- F-L(a) fails if members do not compare $Wd$, or if two of them may share a seat.
- Ids repeat without their date, without C6's test within the block, or at dating height 0.
- O-L fails with a wait of 6,143 blocks. Case (i) fails if a held key also approves the same ring with a blank memo part 0.

### Where the proofs are

The proofs of this part use only Lean's three standard axioms. Those of Theorem A-L are in [the main page's folder](../../lean/systems/logged-ledger-theorems), and the rest in [this page's](../../lean/systems/logged-design-premises). The other results of the main page and S1–S11 are proved or sketched on those pages, which name the steps that Lean checks.

A separate development starts from a validator written in Lean, for another byte format: see [its supply reduction](lean-supply-reduction.md), [its safety theorem](lean-validator-trust.md) and [its further theorems](validator-further-theorems.md).

## Part 3. Upgrades that change timing

Two tests share the job of stopping a double spend. For epochs before its anchor's index $e$, a bundle proves against the epoch trees that its inputs' names are absent. From epoch $e$ on, V looks the names up itself. An upgrade that changes the epochs, the lag or the life must leave no gap between the two, and must not make V need something that it has pruned.

For Theorem A-L the following rules are enough. Lemma S6.4(b) takes them too, and in Lean they are `Rules` and `Sched`.

- **B1 (schedule).** One schedule, fixed before the run and the same for all forks, gives each height $h$ a branch $br(h)$. Each branch $b$ has a lag $\gamma_b$, a life $\Lambda_b>0$, a depth $D_b\le 32$ for the note tree's upper levels (S6.4 takes 31), and a calendar $`\mathrm{ep}_b`$ from heights to epochs that never decreases. No branch rewrites the past: $`\mathrm{ep}_{br(h)}(u)=\mathrm{ep}(u)`$ for all $u\le h$.
- **B2 (epochs are long enough).** Let $c_f$ be the first height of epoch $f$ or later. We require $c_0=0$, and $`c_{f+1}\ge c_f+\gamma+\Lambda`$ for every $f$, with the $\gamma$ and $\Lambda$ of $`br(c_{f+1})`$.
- **B3 (the tree grows before it is full).** $D$ never falls. It rises at $h_0$ only if $h_0\le 2^D$, for the $D$ before the rise.
- **B4(a) (anchors).** A bundle of branch $b$ on anchor $l$ in block $h$ needs $b=br(h)$, $`h<2^{D_b}`$, $`\mathrm{ep}(h)<1{,}023`$ and $`l\le h<l+\Lambda_b`$. It has $e=\mathrm{ep}(\max(l-\gamma_b,0))$, and $p=1$ if and only if $`e<\mathrm{ep}_b(l+\Lambda_b-1)`$.
- **B4(b) (seams).** A *seam* is a height $h_0$ whose $\gamma$, $\Lambda$ or $D$ differs from that of $h_0-1$. For every seam $h_0\le h$, the bundle needs $e\ge\mathrm{ep}(h_0-1)$. It also needs $l\ge h_0$, unless $D$ stayed the same at $h_0$ and $`h_0<l+\Lambda`$ for the $\Lambda$ of $br(h_0-1)$.
- **B5 (closing an epoch).** After block $h$, V fixes $`rec_{\mathrm{ep}(h)}`$ if and only if $`\mathrm{ep}(h)<\mathrm{ep}(h+1)`$, and computes $`rt_{h+1}`$ at the depth of $br(h+1)$. An undo to length $h$ drops $rec_f$ for $f\ge\mathrm{ep}(h)$.
- **B6 (what V keeps).** Let $L$ be V's greatest adopted length, and take $\gamma$ and $\Lambda$ from $br(L)$. V keeps $`\mathcal{N}_f`$ while $`L+1<c_{f+1}+\gamma+\Lambda+\delta`$, and $rt_l$ while $`L<l+\Lambda+\delta`$. It drops neither while $`h_0\le L<h_0+\delta`$ for a seam $h_0$. It keeps every $rec_f$, keeps mints for $100+\delta$ blocks, and follows line 14.
- **B7 (leaves).** The mints due and the outputs, fewer than $2^{15}$ together, fill a block's positions in the note tree first. Every other position holds a value that is fixed by the position and by the block's signed data and change, and is never a note's leaf $\mathrm{wd}(cm,\beta)$.
- **B8 (what stays).** No branch changes the mints' delay of 100 blocks, the 15 levels of the tree for each block, the height 19 of $rec_f$, the hash calls, clauses 1–5 (with paths of length $D_b+15$), Tie, the test $\varphi$ that a group and its approval proof share $rk$, S10's sets, V7's sizes or $d=60$. Mints are listed only below height $2^{32}$.

Rule B5 says that the *next* block's branch decides whether an epoch has ended. To see why, let the old calendar end epoch 0 after block 2, and let a branch that starts at height 3 extend it through block 8. A validator that followed the block it had just accepted would fix $rec_0$ for good after block 2. The names inserted in blocks 3 to 8 would belong to epoch 0 and be missing from its tree, so their notes could later be spent again. In [a simulation](../../code/systems/logged-design-premises/epoch_close.py) ([programs](../../code/systems/logged-design-premises/README.md)) of 3,000 random toy schedules, that mistake leaves room for a double spend in 565, and B5 in none.

The design's other results need at least the further rules that S6 lists. One concerns the first stage, whose headers hold a digest $zid$ that chains over the epochs before the anchor's index, and a longer lag can make that index fall. A pruned validator may then need a link of the chain that it has dropped, and stall, as [another simulation](../../code/systems/logged-design-premises/dropped_links.py) shows. S6 therefore asks it to keep every link, which takes 41 kB for 1,023 links of 40 bytes.

## Appendix. Clause by clause

This table sets the main page and S1–S11 beside the Lean behind Theorem A-L. We made the comparison by reading. "Wider" means that Lean tests less or concludes more, so that its theorem covers the text's.

| In the text | In Lean | Comparison |
| --- | --- | --- |
| Oracles, hash calls, $D_g,B_g,\psi,\mu,m,id$, widths, the off action, digests | `Call`, `enc_inj`, `Wit.Rng`, `Fmt` | The same |
| Clauses 1–5, Tie, $\varphi$, the approval proof's relation | `Par.Rel`, `Par.Tie`, `Reads.phi`, `Par.Appr` | The same up to signs |
| V2–V4, note tree, epoch trees, mints, Lemma 3's bounds, the balance $pool$ | `Par.Valid`, `Par.stmt`, `Par.keep`, `pool_nonneg`, `pruning_drops` | The same |
| Sup, Dbl, Dev, Thf | `View.Sup`, `View.Dbl`, `View.Dev`, `View.Thf`, `events_occur` | Wider: memos count, and any upgrade word and digest of the viewing root are allowed |
| V1, V5–V7, V10, Lemma 1 | `Mined.Ok`, `Covers`, `Spec.V7`, `Pi` | Wider: fewer tests, and Lemma 1 has the larger $\Psi_c=\alpha_0\min(\pi_c-1,32\pi_c/33)$ |
| (Tr), chain, log, approvals, Approve's tests, Lemma 2 | `Par.Tr`, `Par.trail`, `Req.Ok`, `Frame.Setup`, `link_count` | Wider |
| V9, (Se), (N), correct circuits, (Z1), stale tries, the charges of Theorem M and S9.2; 111 and 120 bits | `kappa_in_game`, `Rig.Both`, `LoggedLedger.Reads`, `LoggedLedger.charge`, `srows`, `crows` | The same, up to the finders' choices and restrictions (i) and (ii), with tables at $j=31$ and $35$ |
| S6.4(b) | `Rules`, `cites`, `KeepS`, `pb` | Wider for epoch lengths, anchors, what is kept and $p$. The same for B3 and $\Lambda>0$ |
| Order of names, lengths of paths, the tag of an epoch tree's leaves, the whole of $vk$ | `Par.key`, `Read.Gap`, `Call`, `linked_real` | Explicit in Lean; lines 6–8 here |
| Items lie on block proofs, types are kept apart, challenges are disjoint bytes | `Seals.V9`, `Told.apart`, `Spec`, `Loose` | Explicit in Lean; lines 13, 6 and 2 here |
| The bound on undoing, and its data | `St.step`, `St.undo` | Explicit in Lean; line 14 here |
| Named policies have $t\le 16$; pads | `View.Rng`, `File.lf` | Lines 4 and 32 here. No effect, since other calls differ by number or tag |
| $`N^{*}`$, and Theorem M's terms $4.25$ and $`2N^{*}T/W_d`$ | `Use.Hyp`, `LoggedLedger.flat`, `srows_sealed` | Lean counts what the extractor needs under every move that passes V7 and V9, on the final chain or not (`Out.sealed`, `Run.Needed`), and has $12.5$ and $`(1+N^{*}\bar{w})T/W_d`$. The capped figures stay |
| 116.4 and 124.0 bits in the full reading; S10's errors at $j=36$, which covers both of S2's sizes | `srows`, `crows` | Lean has 116.3 and 123.9. At $j=36$ its 111.1 would be 111.0 |
| Strict work, finders as programs | `Use.Hyp`, `Mean` | Lean assumes (5) |
| Case (S), no approval proof selected for A(a), the least $d$ | `ApprOK`, `Widths` | Lean's Theorem M decodes approval proofs, so in the first stage it gives 112.7 bits where the text's gives 117.2 for supply and 114.2 for theft. The 120.2 is S9.2's, in both. It has one $d$ |
| $`4\,\mathsf{prf}+U\mathsf{prp}`$, for six events | `raid_bytes` | Three gaps left as symbols, for Thf alone |
| Frz, A(c), S6.1, S6.2, S9.1 | `Job.Frz`, `own_witness`, `spend_logged`, `as_logged`, `op_join`, `restore` | Lean concludes less |
| Clause 6, $zid$, V8, V12, caps, the coinbase, (Tr)'s signatures, Key, Addr | None | No event in Theorem A-L reads them |
