# A privacy game for pruned shielded ledgers

In Zerocash, [Ben-Sasson et al.](https://eprint.iacr.org/2014/349) define privacy by a game. An attacker scripts two histories of payments, and must tell which ledger came from which.

In a ledger like [Tachyon](../../01-tachyon.md), much more happens off the chain. Validators *prune* old *nullifiers*, the values that mark notes as spent. To allow this, a note has a different nullifier in each *epoch*, a fixed run of blocks, and a wallet may ask a *sync service* to help prove that none of the old ones has appeared. A payment may be uploaded, dropped and proved again in a later epoch, and its proof may be merged with others before it is mined. What should privacy mean when the attacker sees all of this?

This page gives one game in which the attacker is miner, sync service, payer and payee at once. It is our reading of [the four privacy notions](../../goals.md#r13) in Tachyon's documentation: ledgers are indistinguishable, notes stay private when delivered on chain, they stay private when delivered out of band, and spends cannot be linked even by someone who knows the key to which the note was paid.

We then play two of our own designs in it, with ideal hashes and proofs, so that any leak belongs to the protocol. Neither passes, and most of the leaks have the same shape: **a wallet refuses to pay, for a reason that depends on a secret.** We measure a design by the *clauses* that must be added to the game, each forbidding the attacker one kind of play. With encrypted memos on chain, a simplified wallet needs four in one design and seven in the other. Under those clauses, for single-signer accounts, and with the game's clock shifted by the time that an epoch takes to settle, it is private in ideal models, even against an attacker who records everything and turns quantum afterward. We do not know whether any scheme that stops theft and the creation of value can give the service that the game asks for and pass with no added clause.

## The game in words

There is one chain, one set of honest wallets and a hidden bit $b$. The attacker gives the wallets instructions in pairs, such as "Alice pays Bob 5" on side 0 and "Carol pays Dave 3" on side 1. Only side $b$ of each pair is run, and the attacker must guess $b$. Appendix A has the exact definition.

The attacker sees each payment's *upload*, which is what the wallet sends to the network, and may mine it, merge it or drop it. It may have the payment proved again at another height or fee, which gives a new *version*. It receives the wallets' sync requests and answers them as it likes. It can be paid, and it can make notes of its own and hand them to honest wallets.

It may also order moves that it does not see, for one side at a time, and later have the results merged or mined honestly. This lets the two sides have different pasts. On one side, for example, a wallet may have synced a note already, and on the other not.

### What the two sides must share

Some pairs are easy to tell apart, and the game has to rule them out. The delicate case is a note that is used twice. The game is written for a ledger in which a spend in epoch $e$ shows the note's nullifiers for $e$ and $e+1$, so that it can still be mined after the epoch turns.

Suppose that both sides spend the note $h$ in epoch 5, and the attacker drops the upload. In epoch 6 it asks for a payment from $h$ on side 0, and from another note on side 1. The nullifier for epoch 6 repeats on side 0 alone, and the attacker wins. That repetition is how a double spend would be caught, so the game forbids this pair. But it allows the same pair in epoch 7, when the spend shows nullifiers for epochs 7 and 8. A ledger whose nullifiers never change would lose there.

In all, the game has six clauses of its own.

| Clause | What it requires | How the attacker would otherwise win |
|-|-|-|
| P | Public fields agree, such as the fee and the total number of inputs and outputs | Read the field |
| W1 | Inputs are spendable | Only one side can be proved |
| W2 | Values are in range | Only one side can be proved |
| J1 | Outputs that the attacker opens agree in address and value | Open the note |
| J2 | Where spends or sync requests cover a common epoch, a note repeats on both sides or on neither | Look for a repeated nullifier |
| J3 | Once a payment has been shown in two epochs, its *split* into inputs and outputs agrees | Count the values that changed, since nullifiers change and note commitments do not |

Everything else may differ: the payer, the honest payees and their amounts, the split, and each input's age, owner and maker. In particular, a note that the attacker made may be paired with one that it has never seen, which Zerocash's game does not allow (Appendix B).

### Failures count

The attacker can work out for itself whether a pair breaks a clause, so it learns nothing when the game refuses one. A wallet's failure is different. The game shows it on purpose, and if it depends on $b$ the scheme loses.

A wallet that always failed would be perfectly private, so the game also asks for service. Everything that a wallet sends must pass through the game (S1), a funded payment must be minable and reach its payee (S2), and well-formed requests must be answered (S3). Each exception to S2 or S3 is counted as a *loss*, and so is each added clause.

The attacker is a *later reader*. It plays classically and may turn quantum after its last move, as in the "future quantum" model that [Bindel, Herath, McKague and Stebila](https://eprint.iacr.org/2017/460) give for signatures. This is our reading of the goal that [privacy holds retroactively](../../goals.md#r19). No move may use quantum work. If wallets stay in use and the attacker plays on with what its quantum computer has found, even their earlier payments need the game for quantum play, which is [open](#can-any-scheme-pass). The *later-reader setting* is the game with this attacker, every move allowed, and the parameters of our recursive design, such as epochs of 4,096 blocks.

## Where two designs leak

[The recursive design](../systems/recursive-design.md) checks sums and signatures inside hash-based proofs that anyone can merge. [The logged design](../systems/logged-design.md) keeps the digests of its proofs on chain, and we take its first stage, which has no merging. In both, a *device* holds the seed and approves a *plan*, a payment laid out for the user's consent. The plan becomes a *bundle* of *actions*, which spend and create notes. It is proved against an *anchor*, the state of the chain at some height.

We play each design in two ways. With memos *in band*, its own encrypted memo delivers the note. With *opaque* memos, the memo is just a public string and notes are delivered out of band.

To separate a design's leaks from those of its wallet's defaults, we use a *plain wallet*, a model that puts privacy before convenience, together with an equally plain miner. An approval normally has a *date* and a *fee cap*, a last height and a largest fee up to which the payment may be proved again. The plain wallet's approvals never lapse, and allow all the change to go as fee. It also pads where needed, never resends unasked and hires no prover.

Such a wallet is hardly practical. It keeps all its plans, and in the logged design its proofs too, against the goal that [wallet state is only a cache](../../goals.md#r39). It also reads the whole chain at each call, which after a decade at ten payments per second holds [7 TB](../../code/zero-knowledge/privacy-game-proofs/sizes.py) with memos in the recursive design, or 5 TB at its relay cap of 500 payments per block. In the logged design, where it may trust a node instead, padding brings a payment to 4.8 kB and the chain to 15 TB.

Even this wallet loses, in the nine ways below. We name each after the clause that forbids it. Each can be played even by an attacker who sees no upload or sync request, and neither sends nor receives notes. A loss is *marked* if it arises only when payments handed to an honest miner or merger differ in anchor, time of proving, order or version. Marked losses lie outside the four notions.

**In both designs:**

- **One owner.** Spend notes of two wallets on one side, and of one wallet on the other. The consensus rules and the device accept a single owner, so the first side fails. In the logged design, and in the recursive design with memos in band, that owner must also be the payer. (For the recursive design, this wider clause is called *Own inputs*.) We know no cheap fix.
- **Shared keys** (in band only). Ask for two addresses of one wallet, or of two. An address carries one of its wallet's eight KEM keys, so in the first case the key repeats one time in eight. Again we know no cheap fix.

**In the recursive design:**

- **Ground.** Pair a spend with a bundle that has no input at all. The consensus rules derive the nonces of new notes from an input, so they refuse the second. Accepting such bundles should fix this, though wallets would then have to test for repeated nonces themselves. The leak affects only worthless or unfunded plans.
- **Age.** Spend four notes that are 40 years old, or four young ones. The wallet proves each note unspent in every epoch of its life, and for the old notes its proof runs out of room. Chaining the proofs that cache this work should remove the limit, as sketched in Section II.3 of [the companion page](privacy-game-proofs.md).

**In the logged design:**

- **Floor.** Offer a low fee, with no change or with much. The device refuses a plan whose fee and change together fall below the minimum fee. Dropping that test is a fix.
- **Same anchor** (marked). Have the two sides proved unseen, a block apart, and then mined. The block shows the anchor. The fix would be a way to move a proof to a newer anchor, which this design lacks.
- **Year 40** (marked). The design's fixed circuits cover about 40 years of history. An unseen payment succeeds just before they run out, and fails just after. New circuits might fix this.
- **Long window.** The design's epochs last 28 days, eight times as long as the game's. Drop a payment, and 8,192 blocks later spend the same note or another. Within one long epoch, a nullifier repeats in the first case. Short epochs might fix this, but the circuits would then run out in year 5.
- **Text** (in band only). If there is a memo text that the device's screen cannot show, pair it with one that it can. We found no fix.

In one respect the logged design does better than the game asks. Every action has room for an input, which may be a dummy. By a rule that the plain wallet adds to the specification, a dummy's nullifiers change from epoch to epoch just as a note's do. So proving a payment again does not reveal its split, and that wallet does not need clause J3. The recursive design does need it, and so does [the prime design](../systems/prime-design.md), which keeps Tachyon's layout on the recursive design's proofs. Our goals allow this, since they list what two versions of one transaction reveal among [the things that still show](../../goals.md#r14).

The list leaves out losses of service. Neither design uses a sync service by default, the logged design's first stage does not merge, and each design refuses, or cannot mine, at least six kinds of plan.

## What is proved

In an ideal model, the plain wallet has no other leak in this game. For single-signer accounts and undated plans without a fee cap, [the companion page](privacy-game-proofs.md) proves that under the added clauses a later reader cannot tell the sides apart.

| Design | Memos | Added clauses | Count | Theorem there |
|-|-|-|-:|-|
| Recursive | Opaque | One owner, Ground, Age | 3 | R |
| Recursive | In band | Own inputs, Ground, Age, Shared keys | 4 | W |
| Logged | Opaque | One owner, Floor, Same anchor, Year 40, Long window | 5 | R1 |
| Logged | In band | Those five, Shared keys, Text | 7 | R3 |

**The model.** Hashes are random oracles, and proofs and the KEM are ideal. The logged design also needs AES, which blinds an account's public key, to be pseudorandom. Both designs let an epoch settle for about 500 blocks, and the theorems shift the game's heights to match. Without that shift the recursive design loses in one more way, and we have no theorem.

An ideal proof comes from a trusted box that checks the witness and reveals nothing about it, and we use both properties. No proof system is known to realize the box for statements that call the oracle. Indeed, [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show that the random-oracle model has no succinct arguments for general statements of that kind. The companion page's Theorems R′ (recursive) and R2 (logged) keep the box but make the statements' hash a fixed function. They cover opaque memos and classical attackers, and we expect them to extend to later readers. They assume that the hash resists collisions and that our keyed uses of it are PRFs. Theorem R′ also assumes preimage resistance, and Theorem R2 keeps one oracle that no circuit calls.

We only sketch how standard security notions could replace the ideal KEM (Sections II.5 and III.5 there), and for the recursive design only against classical attackers. The ideal KEM behaves well on every key that passes its key test, whereas those notions speak only of honestly generated keys. So if a KEM's test passes keys that its key generation cannot output, the sketch for the recursive design takes a fifth clause, which keeps the attacker from using them.

**The devices.** Only the recursive design's in-band theorem keeps every test that the specified device makes. The other three switch off between one and three tests. In particular, the specified devices check memos, and so refuse opaque ones. The logged design's in-band theorem assumes a screen that can show every value, fee cap and address fingerprint. The logged design's device also requires that coins from the *transparent pool*, Zcash's public coins, lie on the payer's key. With that rule on, we expect that it must either refuse the game's deposits or take an eighth clause.

**Other designs.** The logged design's second stage, which adds a public log of merges, needs no further clause when merge proofs are ideal too, once *Same anchor* covers merges as well as blocks. The game does not test what the shape of a merge tree reveals, however. For [the flat design](../systems/flat-design.md), which has no recursion, the companion page sketches a proof under six clauses with opaque memos. Appendix C counts the prime design's clauses.

**Real proofs.** In this game we have no theorem for the recursive design on real proofs. For the logged design, Part V of the companion page has a sketch against classical attackers, for an altered scheme and under two further assumptions.

**Lean.** [The Lean development](../../lean/zero-knowledge/privacy-game-proofs) has a theorem named `counted` for each row ([1](../../lean/zero-knowledge/privacy-game-proofs/opaque/Counted/RecursiveCounters.lean), [2](../../lean/zero-knowledge/privacy-game-proofs/in-band/InBandCounted/RecursiveCounters.lean), [3](../../lean/zero-knowledge/privacy-game-proofs/opaque/Counted/LoggedCounters.lean), [4](../../lean/zero-knowledge/privacy-game-proofs/in-band/InBandCounted/LoggedCounters.lean)). It proves that the row's clauses suffice against classical attackers, for a simplified model of the design. Take $2^{32}$ wallets, $2^{64}$ oracle queries and $2^{30}$ moves, each of size at most $2^{12}$. The advantage is then at most $2^{-100}$ in the recursive model and $2^{-93}$ in the logged one ([`figure`](../../lean/zero-knowledge/privacy-game-proofs/opaque/Counted/Figures.lean), and [the same in band](../../lean/zero-knowledge/privacy-game-proofs/in-band/InBandCounted/Figures.lean)). These figures belong to the models, where every hash has 256 bits and collisions among the attacker's own queries cost nothing. The written bounds pay for such collisions and for repeats among the designs' 120- and 128-bit values. At the same sizes, on Lean's counts of calls and with at most one new address for each move, [they give](../../code/zero-knowledge/privacy-game-proofs/bounds.py) between $2^{-73}$ and $2^{-60}$ against a classical attacker, not counting the term for AES. A later reader with $2^{64}$ quantum queries adds about $2^{-62.5}$ for the recursive design and $2^{-53}$ for the logged one.

Even at one move per payment, $2^{30}$ moves are under three years of the logged design's full blocks, with 910 payments each. At $2^{34}$ moves, or 45 years, the written bounds give $2^{-60}$ to $2^{-52}$, again without the term for AES, and a later reader adds $2^{-55}$ and $2^{-45}$. With that term left out, the classical bounds reach $1/2$ when the work of all parties nears $2^{127}$ in the recursive design and $2^{125}$ in the logged one. Lean's counts charge each query about $2^{24}$ calls, as if it had full size, so on them this takes $2^{103}$ and $2^{101}$ queries.

In the other direction, Lean proves that with opaque memos neither model passes the game as it stands. An attacker has advantage 1 against the logged model without *Floor* ([`floor_needed`](../../lean/zero-knowledge/privacy-game-proofs/opaque/Counted/SureWins.lean)), and nearly 1 against a small instance of the recursive model without *Ground* ([`ground_needed`](../../lean/zero-knowledge/privacy-game-proofs/opaque/Counted/GroundNeeded.lean)). In band, the logged model is beaten the same way without *Floor* or, for a screen that refuses some text, without *Text* ([`text_needed`](../../lean/zero-knowledge/privacy-game-proofs/in-band/InBandCounted/SureWins.lean)). For each added clause in the table, Lean also runs [a play](../../lean/zero-knowledge/privacy-game-proofs/README.md) on a toy hash that wins once the clause is deleted.

The models leave things out. The recursive model simplifies the wallet's test on new notes, and in band it bars payments to the address 0. The logged model has no proof relation, takes blinded keys and encryption pads as fresh random values, and widens one clause. In both, wallets never use a sync answer, and a memo in band is one ideally encrypted word, so the designs' memo formats lie outside Lean. Part IV of the companion page has the details.

## What a practical wallet adds

The designs' cost figures rest on their *specified* wallets, which have the conveniences that a user would expect. We have no theorem for these, and each has many defaults that lose the game by themselves. The companion page lists fourteen for the recursive design (Section II.6) and eight for the logged one (III.3). They fall into a few kinds.

**Size shows the split.** In both designs, the smallest bundle that holds a payment depends on its split. A logged action has room for one input and one output, change included, and a recursive group of four actions carries the memo of only one payee. So the logged design tells three inputs from two inputs and a payee, and the recursive design tells one input and two payees from the reverse. This breaks note privacy as the game reads it. With memos in band, padding [costs](../../code/zero-knowledge/privacy-game-proofs/sizes.py) 2.1 kB on chain per group of four actions in the recursive design. In the logged design it adds 2.0 kB to an ordinary payment, before its share of the block proof, and doubles its upload.

**Safeguards read hidden state.** A wallet may refuse because the change does not cover its fee cap, an approval is too old, a note is locked by a pending payment, an earlier payment is too recent, or there are too many inputs. Each refusal is a leak. Yet without such checks the change can be burned as fee, and a retry may *pay twice*, settling one debt with two valid payments. Both wallets also anchor behind the newest block, which S2 does not allow.

**Each design has leaks of its own.** In the recursive design, the expiry height names the anchor, a gift of dust marks the payer who sweeps it up, and change comes as two notes. Its optional sync service learns from the requests roughly how many notes a wallet holds and how old they are, and its miners keep the order of arrival (marked). In the logged design, a wallet that does not keep its proofs makes new ones, and the digests on chain show which was mined (marked).

**Traffic speaks.** Three habits lose this game whatever the design. Resending its pending payment unasked shows that a wallet is the payer. Resuming a read of the chain in the clear shows where the wallet left off. Hiring a prover shows that a payment is being made, even one that the attacker ordered unseen.

## What the game does not see

A pass would still leave much uncovered.

- **The life of a wallet.** There are no forks or restores, so a wallet that reuses its randomness across them can pass. Payees are never offline or wiped, and keys are never lent or later corrupted. The views of co-payers and quorums are absent, as are upgrades.
- **A wallet's own choices.** The attacker picks inputs, fees, anchors and sync requests, so a leak in how a real wallet would pick them goes unseen, unless it blocks a plan.
- **The network.** The game has no timing or network identity. It has no note discovery, and no payment protocol beyond memos in band. A fetch that shows no secret is unseen, as is the number of such fetches, and a merger may refuse both sides.
- **Public coins and supply.** The transparent pool's data are the attacker's, and the game says nothing about whether value is conserved.

## Can any scheme pass?

A ledger that never checks a spend passes easily, since its uploads need hold only the fee, the memo and a random tag for each payment. But anyone could mint or double spend on it. So we ask for a scheme in which [no value is created](../../goals.md#r1), [no note is spent twice](../../goals.md#r2) and [only approved spends are accepted](../../goals.md#r3). We do not know whether any such scheme can give the service of S2 and S3 and pass in the later-reader setting.

The nearest result is Theorem 2 of [the passage from ideal to real proofs](ideal-real-privacy-lifting.md), with its Appendix B. It needs neither an added clause nor the ideal box, and covers a plain wallet with opaque memos on [the builder variant](../systems/prime-consensus-rules.md) of the prime design, in modes other than that design's default. But it supposes that wallets read the whole chain unseen, and that users approve any plan, undated and even with several owners. Three kinds of plan are still refused, and the attacker is classical, with later quantum work only sketched.

That theorem assumes collision resistance, unforgeable signatures, PRFs, live wallets and services, and a proof system that is complete, hiding and extractable. We have not shown that any prover meets these assumptions together. Unless the circuits are changed to help it, the theorem's simulator searches for hash collisions. So the 256-bit PRFs must withstand the classical hash calls of that search, $2^{151}$ to $2^{186}$ for $2^{30}$ uploads (Section 5 there), where a generic search for a key takes $2^{256}$.

A second open problem is the game for attackers that are quantum during play. Theorem B2 of [the quantum reductions for ledger privacy](../quantum-proofs/quantum-ledger-privacy.md) sketches such a result for variants of the flat design, in a different game.

## Appendix A. The game

The lines are numbered so that proofs can cite them. A *verdict* on a scheme says whether it passes, at which level and under which added clauses.

### 1. Schemes

1. We call the game P-IND, for ledger indistinguishability on a pruned ledger.
2. The chain $L$ is a list of final blocks, and the *tip* is the number of the last.
3. A *height* $t$ is a block number below $2^{32}-E$, and its epoch is $\mathrm{ep}(t)=\lfloor t/E\rfloor$.
4. The later-reader setting takes its values from the [recursive](../systems/recursive-design.md) and [prime](../systems/prime-design-rules.md) designs: the limit on $n$ in line 23, $E=4096$, and a largest amount $`v_{\max}=\mathrm{MAX}=2.1\cdot10^{15}`$, which lies between $2^{40}$ and $2^{51}$. A verdict at other values names them. Another $E$ or a smaller $`v_{\max}`$ is a loss.
5. A scheme is a tuple of efficient algorithms, all of which read $L$ and the public parameters $\mathrm{pp}$. Numbers are integers.
6. Wallet algorithms are randomized, read and update a wallet's secret state, and may return the single symbol *fail*.
7. Setup returns $\mathrm{pp}$ and block 0. New returns a wallet $w$. $\mathrm{Addr}(w)$ returns an address. $\mathrm{Wake}(w)$ returns what $w$ sends unasked when online.
8. $\mathrm{Pay}(w,\text{plan})$ returns an upload and the openings of its new notes. A plan lists notes to spend, outputs (address and value) and public data. These are the balance $v$ that leaves the shielded pool, the fee $f$, a height $r$ of $L$, and two strings, *info* and *memo*.
9. The *rest*, which is the inputs less the outputs, $v$ and $f$, goes to an address of $w$ that Pay names.
10. $\mathrm{Redo}(w,u,r,f)$ returns the same as Pay, for a plan $u$ that is already approved. As in Zerocash, both also hold the wallets that own the inputs.
11. $\mathrm{Take}(w,a,x)$ returns a value and a birth height, if $w$ accepts the string $x$ as a note on $L$ paid to its address $a$.
12. $\mathrm{Ask}(w,\text{name},S)$ returns a request to a sync service, for an interval $S$ of epochs and either a note of $w$ or a decoy name.
13. $\mathrm{Hear}(w,\text{session},y)$ returns the reaction to a string $y$ sent into a Pay, Redo, Ask or Wake, and a bit that says whether $y$ was accepted.
14. The remaining algorithms use no key. $\mathrm{Serve}(\text{request})$ returns an answer. $\mathrm{Build}(\text{kind},\text{uploads})$ returns a merged upload or a block.
15. Two tests are deterministic. $\mathrm{Valid}(B)$ says whether the block $B$ extends $L$, and nodes may compute it from pruned state. $\mathrm{Has}(B,\text{upload})$ says whether $B$ contains that payment.
16. **S1.** Everything that an honest wallet sends to anyone, in the design whose costs are quoted, is output by these algorithms.
17. Pay and Redo may output requests, and finish when Hear gets the answers.
18. A fetch of $L$, or of evidence that anyone can compute from $L$, is unseen if it shows no secret, meaning that no attacker of the verdict's class (lines 49 and 50) can tell what all such fetches send, taken together and beside its view of the game, from as many messages computed from $\mathrm{pp}$ and $L$ alone. The verdict lists each fetch and what it shows.
19. **S2.** This line and the next two hold with all but negligible probability against every efficient attacker, whether or not wallets are woken. (We cannot ask for certainty, since an attacker who guesses a wallet's secrets can spend its notes first.) The attacker can name in advance an info that funds $v$, which is empty if $v\ge0$.
20. Consider a funded Pay within the bounds of S3, made at the tip on notes that are in no other upload. Unless the tip is the last height, it builds to a block that passes Valid and Has and carries the memo.
21. A first Take of a sealed note (line 33), then or later, gives the note's value and height. Hear accepts Serve's answer on closed epochs of an unspent note.
22. **S3.** Each Addr, Ask, Pay or Redo that the game admits is answered, again with all but negligible probability. The answer may be filler only where no answer would be of use.
23. For Pay and Redo this applies when the plan has $1\le n\le4095$ inputs and outputs, its addresses come from Addr, $\vert v\vert$ and the values are in range, $u$ has not landed (line 46), and $\mathrm{ep}(r)\ge\mathrm{ep}(\text{tip})-1$.
24. Each exception is a loss, as is each clause added in order to pass or to meet S2. So is a Redo, Ask or merging that is absent, and then not played, or that is all filler. Such a service is *not offered*, and the scheme gets no pass on it.

### 2. The game

25. The challenger $C$ draws a bit $b$, and gives the attacker $A$ both $\mathrm{pp}$ and the randomness of Setup.
26. There is one chain and one set of wallets. Of each pair of instructions, only side $b$ is run.
27. $C$ keeps two *books*, $K_0$ and $K_1$. Each holds its side's queries and the owner of each honest address. For each note it holds, under a handle, the owner, value, birth height and whether it is spent.
28. A query is refused if it is not one of those below or breaks a clause. If it is refused, or $A$ is shown *fail* at once, it is not booked or counted.
29. Names are of disjoint kinds. A Pay's name $u$, a Give's name $g$, handles and sessions are new on their side.
30. A wallet is made, unseen, when side $b$ first names it.
31. $C$ hands a wallet every string that it has taken, spent or not, under fresh labels. It never tells the wallet what is open, sealed, seen or given. A Pay or Ask that names a note for which no string was taken returns *fail*.
32. **Addr**$`(w_0,w_1)`$ gives $A$ the address $a=\mathrm{Addr}(w_b)$. In $K_d$, this address is honest and owned by $w_d$. **Wake**$`(w_0,w_1)`$ gives $A$ the output of $\mathrm{Wake}(w_b)$.
33. **Pay**$`(u;P_0,P_1)`$. Each $P_d$ has a payer $w_d$, public data, and *slots* $1,\dots,n$ in any order. A slot is an input $\mathrm{in}(h)$, a *sealed* output of a value to an address that is honest in $K_d$, or an *open* output of a value to any string.
34. $A$ gets the upload for $P_b$, the requests that the wallet made, and the openings of the open slots, sorted by address and value, with ties broken at random.
35. Open notes reach honest payees only through Give.
36. **Redo**$`(u;r,f)`$, where each $P_d$ is booked, gives $A$ the same. Each Pay or Redo is a *version* of $u$. Output that comes later, in Hear, is handled alike.
37. **Ask**$`(S;x_0,x_1)`$. Each $x_d$ is a note in $K_d$, spent or not, which its owner asks about, or a pair of a wallet and a decoy name.
38. $A$ gets the request for $x_b$. Here $S$ is any nonempty interval of epochs, past or future, and older or younger than either note.
39. **Unseen.** Any of the above may be ordered for one side $d$ alone. It is booked in $K_d$, and run if $d=b$. $C$ keeps the results, and itself runs Serve and Hear on such an Ask or Wake.
40. $A$ gets the list of requests that an unseen Pay or Redo made, and otherwise an empty list. An unseen address is known by a handle, to which outputs may be sealed.
41. **Build**$`(\text{kind};X_0,X_1)`$. Each $X_d$ lists strings and *names* versions, seen or not, that are booked in $K_d$. $A$ gets the Build of $X_b$, or *fail* if a version has no upload.
42. Unless it gets *fail*, $A$ also gets the openings of those versions' open slots, by $u$ and sorted as in Pay. The kind *none* gives the openings alone, and does not run the scheme's Build.
43. **Hear**$`(\text{session},y)`$, for a seen session, gives $A$ the wallet's reaction and bit. $A$ may send any string at any time, any number of times, or never.
44. **Give**$`(g;a,x)`$, for a seen honest address $a$, gives $A$ the result of $\mathrm{Take}(w,a,x)$, where $w$ owns $a$ in $K_b$. The string $x$ may be well formed or not, and new or repeated.
45. Unless the result is *fail*, both books enter a note $g$ with that value and birth height, owned by the owner of $a$.
46. **Block**$`(B)`$, for any string $B$, gives $A$ the bit $\mathrm{Valid}(B)$. If it is 1, then $B$ joins $L$. In order of $u$, each $u$ that has not yet landed now *lands* if $\mathrm{Has}(B,x)=1$ for an upload $x$ of $u$ whose form is shown (line 52).
47. $A$ is told $u$, and the fee $f$ of the first such $x$ made.
48. Each $K_d$ marks the inputs of $u$ spent. It enters, as born now, the rest at fee $f$ as note $(u,0)$ of $w_d$, and each sealed slot $j$ of $P_d$ as note $(u,j)$. Unseen, $C$ has the wallets Take these notes from $x$.
49. Finally $A$ outputs $b'$. The scheme *passes* if $\vert2\Pr[b'=b]-1\vert$ is negligible for every later reader, that is, every efficient $A$ that may be quantum after its last query.
50. A verdict for another class of attackers names it. For a smaller class, it is no pass in the later-reader setting.

### 3. Clauses

51. Each clause comes with a play that it bars.
52. The *form* of a version is $(u,\mathrm{ep}(r),f)$. A form is *shown* once a seen version has it, or a Build of a kind other than *none* names it.
53. **P.** A seen query has the same type, session, $r$, $f$ and $S$ on both sides. $X_0$ and $X_1$ hold the same multiset of strings and the same multiset of forms (for kind *none*, of names $u$).
54. Each $u$ that is seen or named in a Build has both a $P_0$ and a $P_1$, with the same $n$, $v$, info and memo.
55. All these fields are published, and the barred play is to read one.
56. **W1.** In a Pay or Redo, $0\le r\le\text{tip}$, and in $K_d$ the inputs are distinct, unspent and born by height $r$.
57. **W2.** In a Pay or Redo, in $K_d$, the sealed values lie in $`[0,v_{\max}]`$, both $f$ and the rest are at least 0, and their sum is at most $`v_{\max}`$.
58. W1 and W2 bar pairs in which one side can be proved and the other cannot.
59. **J.** With each seen Pay, Redo or Ask and each Build, $A$ gives afresh a bijection between the slots of $P_0$ and those of $P_1$, for every $u$ seen or named so far.
60. A slot then has two sides, and J1 to J3 must hold with the new query counted.
61. **J1.** A slot that is open on one side is open on the other, with the same address and value.
62. The barred play is to read the opening.
63. **J2.** A *showing* is a slot of a shown form $(u,e,f)$, with the *window* $\lbrace e,e+1\rbrace$, or a seen Ask, with the window $S$.
64. On each side a showing names its note or its decoy (the pair of line 37). An output slot names only itself.
65. Two showings whose windows meet name the same thing on side 0 if and only if they do on side 1.
66. The barred play is to drop an upload, pay in the next epoch with the same note or another, and see whether a value repeats.
67. **J3.** If two shown forms of $u$ differ in $e$, then each slot of $u$ is an input on both sides or on neither.
68. The barred play is to count the slots whose values change.
69. Nothing else is matched. The payer, the sealed payees and values, the rest, the split of $n$ and the order of slots are free.
70. So are an input's owner, age, position and maker, which addresses share a wallet, and everything unseen. An old note may be paired with a young one, whether or not it was asked about.
71. We do not take from Zerocash its condition (iv) of joint consistency, or its answers to Receive queries (Appendix B).

### 4. No hidden bit

72. Both books change only by $A$'s queries and by what $A$ is shown: failures, landings and the results of Give.
73. So $A$ can compute each of the challenger's refusals.
74. By J2, shown forms that share a note on one side only lie two or more epochs apart. If a version cannot be mined after its window, W1 then leaves no conflict that arises on one side alone.
75. Valid uses no key.
76. The other bits (failure, landing, Take in a Give, and Hear) are the scheme's, and are shown on purpose. If one depends on $b$, the scheme loses.

### 5. Levels

77. A *level* says which of three switches are on: U for uploads, D for delegation and N for notes. The later-reader setting is UDN. At every level, $A$ sees $L$, and orders, delays and drops at will.
78. With U off, Pay and Redo are only unseen, no upload is shown, Build has only the kinds block and *none*, and each $B$ comes from Build. With D off, Ask is only unseen, and $C$ serves every request unseen.
79. With N off, there is no open slot and no Give. Lower levels only take moves and view from $A$, so a pass holds at the levels below.
80. A further switch M puts memos in band, and is on for designs whose costs are quoted that way. Addresses then carry a transmission key, and each output has a text of fixed length, which J1 matches.
81. The memo becomes $1^k$, where $k$ is at least each side's number of output slots. This bars pairs in which one side has no room.
82. Pay fills $k$ memo cells, and the opening of a sealed note is only the position of its cell.

### 6. The three further notions as special cases

83. Apart from the marked losses of line 92, the game as a whole is ledger indistinguishability, and the other notions are particular plays in it.
84. **Note privacy**, with U, D and N off. The sides of one payment differ in payer, inputs, payees, values and split. $A$ holds every address and reads the block, memo included.
85. **Out-of-band delivery**, with N on. $A$ makes a note, lands it and Gives it as $g$.
86. It then pairs $\mathrm{in}(g)$ with $\mathrm{in}(h)$, where $h$ is a note of any owner, maker and value. The difference goes to the rest.
87. **Spend unlinkability.** For the commitment and the payment key, $A$ pairs $\mathrm{in}(h)$ with $\mathrm{in}(h')$.
88. Across epochs, with U on, both sides spend $h$ in epoch $e$ and $A$ drops the upload. In epoch $e+2$ it pairs $\mathrm{in}(h)$ with $\mathrm{in}(h')$.
89. For delegation, with D on, $A$ pairs an Ask about $h$ with one about a decoy, or about a note of another owner or age. After $\mathrm{Ask}(S;h,h)$, it pairs $h$ with $h'$ in an Ask or a payment whose window misses $S$.

### 7. Losses, and what is not modeled

90. A verdict lists its losses.
91. These are the losses of lines 4 and 24, and the marked ones.
92. A *marked* loss lies outside the four notions. The scheme loses only because the sides of a Build differ in $r$, in time of proving, in order, or in which seen version they name.
93. Marked losses are listed apart.
94. Forks are not modeled. Wallets act on final blocks, and an orphaned block is a set of dropped uploads.
95. Nor are timing, network identity, a wallet's choice of plans and requests, note discovery, viewing or proving keys, later corruption, restores, upgrades or the views of co-payers. As in Zerocash, $A$ is never a co-payer.
96. Nor is the transparent pool, whose data sit in info and are $A$'s.

## Appendix B. Sources, limits and symbolic runs

**Zerocash.** The game is a variant of Zerocash's ledger indistinguishability. It runs on one chain instead of two, and leaves out two things.

The first is Zerocash's condition (iv), under which an input that the attacker made must be paired with another that it made, of the same value. [Kosba et al.](https://eprint.iacr.org/2015/675) point out that a scheme could meet such a definition and still tell a payer when its note is spent. Out-of-band delivery asks for just that to be hidden (lines 85–86), so we leave an input's maker free. The second is the answer to a Receive query, which lists the notes that an address has been paid. [Zhang et al.](https://eprint.iacr.org/2017/684) remove that query, because it gives away the side whenever the payees differ, and we do the same.

We have no reduction to Zerocash's game, and [our proofs](privacy-game-proofs.md) work directly in the variant.

**Zswap.** [Engelmann, Kerber, Kohlweiss and Volkhov](https://eprint.iacr.org/2022/1002) define privacy for transactions that can be merged. Clause J1 corresponds to their condition $B_5$, and J2 plays the part of their condition $B_4$, narrowed to windows that meet. Their game has one challenge on a shared history. It builds both sides, requires that neither fail, and matches the numbers of inputs and of outputs separately ($B_2$). So it does not ask that the split be hidden, and it does not count a failure on one side, which is how six of our nine leaks win (*One owner*, *Ground*, *Age*, *Floor*, *Year 40* and *Text*).

**Limits of the definition.**

- If two versions of one payment, with different fees, both pass Has, then "the first such $x$ made" (line 47) reads an order that may be unseen.
- S1 and S3 do not cover Build, and an unseen upload cannot be released late.
- S2 needs funding without a cap.

**The game's own clauses are needed.** In Lean we split them into 28 parts, or 30 with memos in band. For each part, `Run.needed` ([opaque](../../lean/zero-knowledge/privacy-game-proofs/prime-opaque/Game/CappedToyHashRuns.lean), [in band](../../lean/zero-knowledge/privacy-game-proofs/prime-in-band/InBand/PrimeRuns.lean)) checks a play that wins once that part is deleted, against [a model of the prime design](../systems/prime-lean-checks.md) with a toy hash. The part that matches $n$ is deleted together with the bijection.

**Symbolic runs.** [A symbolic model](../../code/zero-knowledge/privacy-game) of the game and of simplified plain wallets searches for leaks beyond those listed. Hashes, proofs and ciphertexts are formal terms, and the attacker wins if some test of equality holds in one side's view and not in the other's. Sizes are toy ones, with at most three slots, and the terms have no algebra or byte lengths. So a win is a distinguisher of the model, while no win is only weak evidence, and no check of the proofs.

Each added clause has a scripted play that wins when the clause is deleted. With the clauses in force, we tried every sequence of moves from several menus, to a small depth, and then longer random runs. None won. (Two menus on the logged design skipped some branches, at a cap on size.) The runs on the recursive design take *One owner*, *Own inputs* and *Ground* in a form that allows the attacker more: a plan may break them, provided that what is shown fails on both sides. The runs on the flat design allow it less. That model proves afresh each time, where the plain wallet keeps its proofs, so a seventh clause makes both sides name the same seen version.

To see whether the search can find anything, we also planted faults, such as a nullifier that ignores the epoch. Many of these searches begin with a menu that we chose for the fault. The table [adds up](../../code/zero-knowledge/privacy-game/tally.py) these runs.

| Scheme | Sequences | Random runs | Faults planted | Faults caught |
|-|-:|-:|-:|-:|
| Recursive, with either kind of memo | 221,000 | 2,500 | 36 | 29 |
| Logged, with either kind of memo; its second stage; flat | 334,000 | 1,000 | 30 | 27 |

A fault may be planted in several variants of a scheme, with one search in each, and it counts as caught if any of them wins. Four of those caught in the second row were each missed in one variant. Ten faults escaped every search. One reveals which actions are padding; [a scripted play](../../code/zero-knowledge/privacy-game/aimed.py) exploits it only if the two sides may differ in $n$, something clause P forbids. Seven drop one secret from a computation that has others, and leak when those are dropped with it. The remaining two leak in [a model with a stronger attacker](../../code/systems/logged-design/privacy-model), one that borrows witnesses and tests whether two addresses share an owner, which *Shared keys* concedes here.

## Appendix C. Counting clauses alike for three designs

The number of added clauses depends on what the wallet is asked to do, so the table compares designs under the same conditions, with plain wallets and ideal proofs. Heights are shifted for all three: by the time in which an epoch settles, or for the prime design by the lag between the tip and a wallet's anchor. Without its shift, the prime design's counts take one more clause, and the commitment to its change must hash the epoch.

| Conditions | Prime | Recursive | Logged |
|-|-:|-:|-:|
| 1. Opaque memos, undated plans, no fee cap | **1** | **3** | **5** |
| 2. Opaque memos, dated plans, a capped fee | **3** | 5 | 7 |
| 3. As row 2, also counting the prime design's two refusals of service | 5 | 5 | 7 |
| 4. Memos in band, shared keys, undated plans, no fee cap | **2** | **4** | **7** |

For the counts in bold, Lean proves that the clauses suffice, on simplified models and against classical attackers (`counted`; see Part IV of [the proofs](privacy-game-proofs.md) and [the Lean checks for the prime design](../systems/prime-lean-checks.md)). In row 4 it uses an altered game, whose memo cells are single ideal words. The prime design's counts in rows 1 and 4 are the special cases in which its device signs only whole payments, all transparent inputs are the attacker's, and its clauses on dates and fees forbid nothing (`PrimeOpaque.X_plain`, `PrimeInBand.X_plain`). For the other two designs, rows 2 and 3 add one clause for the date and one for the cap, and we have not proved that these suffice. Each has a symbolic play that wins when the clause is deleted. Those plays run on models with the specified wallets' dates and caps, and the one for the recursive design's cap has memos in band.

The prime design's one clause in row 1 is *One owner*. Row 2 adds one because a payment can be proved again only up to a hidden last epoch, and one for its default fee cap. If the user approves all the change as fee, the cap needs no clause, but the untrusted computer that drives the device can then burn the change (Appendix C of [the prime design](../systems/prime-design.md)). Row 3 counts its refusal of fully shielded payments with no fee, and of payments made at 9 of every 4,096 tips.

Like for like, the prime design's only gain over the recursive design is *Age*. The other clause between them, *Ground*, concerns plans with no input at all, which the prime design never mines either.

The counts also depend on how plays are grouped: the logged design's *One owner* covers two causes (Section III.3 of [the proofs](privacy-game-proofs.md)). And a play that wins once a clause is deleted shows only that the clause cannot go whole. Section II.3 there weakens the recursive design's *One owner* and *Ground*.

The specified devices of all three designs check memos by default, so rows 1 to 3 say nothing about them. For the prime design, six clauses suffice against classical attackers, with shifted heights and ideal encryption, in a simplified Lean model of how its checked memos are built, which leaves out padding and the device's tests ([`PrimeChecked.counted`](../../lean/zero-knowledge/privacy-game-proofs/prime-in-band/InBand/CheckedQueryCount.lean)). For each of the six, a play on a toy hash wins once that clause is deleted ([`needed`](../../lean/zero-knowledge/privacy-game-proofs/prime-in-band/InBand/CheckedToyHashRuns.lean)). The count does not cover the specified wallet, which has further reasons to refuse a request, and each of them can leak.

Finally, the game gives all transparent coins to the attacker. Letting honest wallets spend their own should add one clause to each design. [The prime design's transparent pool](../systems/prime-transparent-spec.md) defines that clause, *Funder*. In a simplified model, with opaque memos and a device that signs only whole payments, Lean proves that against classical attackers *Funder* suffices beside the other clauses and that the attacker wins without it ([`funder_counted` and `funder_needed`](../../lean/zero-knowledge/privacy-game-proofs/prime-opaque/Game/CappedAtSize.lean)). For the logged and recursive designs the count is a conjecture.
