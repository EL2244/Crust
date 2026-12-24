# Table VRFs: what a black-box hash can do

*The VRFs here prove an output by showing a secret committed in advance. A key commits to a finite list of secrets, its table, and so can be used for only finitely many inputs. The [Merkle table](#1-the-chain-tree) puts one secret for each numbered input under a Merkle root. The [chain tree](#1-the-chain-tree) puts hash chains there instead, and their values are used in order. The [spend-on-win lottery](#3-the-spend-on-win-lottery) elects leaders, and reveals one value of a hash chain for each win. For arbitrary inputs, see the VRFs [from ciphers](../d-symmetric/README.md) and [from module-LWE](../d-lattice/README.md).*

The code in [rust/](rust/README.md) implements the Merkle table, the chain tree and the spend-on-win lottery. Its README reports the timings of that code and states which of its parts run in constant time. The times marked † on this page come from [the C prototype](c/README.md). A citation such as 2022/993 is an ePrint number.

## Summary

The practical VRFs that use a hash only as a black box commit to a table of secrets and open them. Each secret serves a numbered *slot*, which may be paired with any message. Keys and proofs are made of *nodes*, each a secret or a hash, and their sizes follow one law. With P nodes in the public key, k nodes in a proof and T hashes for a stateless verifier, a key has at most

> **P·2^(k−1) slots in any order, or P·T·2^(k−1) slots used in order.**

This law is *proved* ([Theorem 2](#2-the-whole-trade-off)) for every graph of hashes in which each slot opens fixed nodes and no node is split or XORed. The published *indexed VRF* (iVRF, 2022/993) uses the slot as its index and a Merkle root over hash chains as its key. Within that class it already has a structure with the fewest nodes in a proof for its key size and its verifier's work, both for slots in any order and, when its chains are longer than its Merkle path, for slots in order. Our improvements on it therefore come from asking for less. Most importantly, a lottery can spend one secret per *win* rather than per slot.

The comparison below sets each design beside the need that it serves. A *chain* is a chain tree that has a single hash chain, and so no Merkle path. A chain tree that deals consecutive slots out to its 1,024 chains in turn lets a slot be opened up to 1,023 slots late ([section 2](#2-the-whole-trade-off)). The draws of a lottery hash a *beacon*, a public random value that comes after the key is registered, and the proof of a win is a *ticket*. The spend-on-win lottery cuts the slots into *windows*, runs of slots that each have their own stretch of a chain. Its verifier replays the draws of a ticket's window and so needs that window's beacons, which are at most the last 4,096 in the row with a beacon in each slot. An owner *forks* a slot if it gets two different values accepted for it. The comparison names five further designs.

- The [*audited table*](#the-audited-table) is a Merkle table with 128-bit nodes. A trusted party, the *registrar*, reads all the leaves of the owner's table, then draws a salt and builds the tree under it.
- The [*self-salting chain*](#the-self-salting-chain) is a chain of 136-bit values in which each value salts the one after it.
- [*Clocked keys*](#6-signatures-and-stock-verifiers) are one-time signing keys, each dated by a hash chain, its *clock*. In every slot the owner *ticks* each unspent clock: it hashes the clock one step forward and erases the old value.
- The [*one-input VRF*](#5-several-messages-in-a-slot) proves a slot's output on one message only, with a Winternitz signature that is unique.
- The [*secret walk*](#5-several-messages-in-a-slot) has no slots. An input selects one secret from each of several Merkle tables in turn, and each index depends on the secrets met so far.

Among the alternatives, X-VRF (2021/302) takes an XMSS signature as its proof, and iVRF with Falcon is the variant of iVRF that hashes a Falcon key into each leaf and so also signs. The chain trees of 320 B and 658 B have chains of 2,048 values, and the alternative of 16 B is a plain chain sent in halves ([section 4](#the-self-salting-chain)).

| Need, at 2^20 slots | Design | Proof | Alternative on the same terms | Key generation | Verify |
|---|---|---|---|---|---|
| Any order | Merkle table | 656 B | iVRF, 672 B | 89 ms† | 0.0096 ms† |
| The same, trusting a registrar who reads 32 MiB | Audited table | **336 B** | 672 B | 150 ms | 0.008 ms |
| In order, or up to 1,023 slots late | Chain tree | 352 B | iVRF has this structure | 19 ms† | 0.20 ms† |
| In order; the verifier sees every proof | Chain | 32 B | folklore | 360 ms | 0.001 ms |
| The same with no slot skipped, but the owner can fork one slot with 2^68 hashes | Self-salting chain | **17 B** | 32 B; 16 B if checks can wait a slot | 360 ms | 0.001 ms |
| Lottery at up to 1 in 1,000, one beacon | Spend-on-win | **32 B** | chain tree, 320 B | 0.29 ms† | 0.53 ms† |
| The same, with a forward-secure signature | With clocked keys | **514 B** | chain tree with these keys, 658 B (iVRF with Falcon, 2,235 B) | 1.5 s | 1.3 ms |
| Lottery with a beacon in each slot; the verifier holds the last 4,096 | Spend-on-win | **128 B** | chain tree, 352 B | 0.25 ms† | 0.21 ms† |
| Outputs on a slot's other messages stay secret | One-input VRF | **1,168 B** | X-VRF, on shorter chains (section 5) | 160 s | 0.2 ms |
| No slots: any inputs, 2^10 proofs | Secret walk | 9,184 B | the [Ascon VRF](../d-symmetric/README.md), 3,464 B, which is not black-box | 2.1 s | 0.051 ms |

Public keys are 32 to 64 B long. The proof column is *measured* with [ref.py](ref.py), the Python reference code, and the other sizes of this page's designs are *computed* by [calc.py](calc.py), whose output is [tables.md](tables.md). iVRF's sizes are *quoted* from its paper, with two nodes added to go from 2^18 slots to 2^20, and with Falcon's key and signature (897 B and 666 B) added for the variant that signs. tables.md also lists prover costs, further sizes, and sizes for NIST categories 3 and 5, which match AES-192 and AES-256 (category 1 matches AES-128). Those two categories scale the nodes to 384 and 512 bits; our code does not run those sizes, and our proofs do not restate them.

All times assume SHA-256 with vector instructions. Times marked † are *measured* with the C prototype in c/; the others are *estimated* from [unit costs](../../model/timings.md), with their sum multiplied by 2 as a margin, so the two kinds should not be compared. They are taken at the slowest slot, except in two rows. For the chain, the time is that of the next slot; every skipped slot adds one hash, and a gap of 1,000 slots therefore comes to 0.34 ms. For the one-input VRF, it is that of the mean search for a counter whose digest has digits with the required sum (section 5), which has 748 trials. The longest search allowed, of 2^17 trials, comes to 4.9 ms.

Each row of the comparison is *proved* in [proofs.md](proofs.md), in the QROM except for the secret walk's pseudorandomness and the self-salting chain's bound on *bias*, which is the owner's power to steer its outputs towards wanted values. That bound also covers only messages that name the account and a beacon that follows registration. iVRF's own security proof needs no random oracle.

**The catch.** Key generation is linear in the number of openings. To within a factor of about 512, that is unavoidable when uniqueness rests on collisions and honest proofs never fail ([Theorem 8](#7-renewing-a-key)). In all rows but the last two, an opening reveals its slot's output on every message. Three designs have further conditions.

- *The lottery* is smaller only for a verifier that does not store earlier tickets, since one that stores them gets 32 B from the chain. Its windows, and any increase in the winning rate, must be fixed before the beacons, which must be authentic; otherwise an owner can steer its wins. Its bound on bias assumes that each beacon is hard to guess from all earlier tickets, so it does not apply to beacons hashed from nothing but tickets.
- *Clocked keys* require the owner to tick its other clocks before it releases a signature, and its count of spent keys must never roll back; otherwise signatures can be forged (section 6).
- *The self-salting chain* is not safe for committees whose seats are won by VRF outputs, because its owner can double its seats in one slot it picks.

Where a quantum bound depends on 128- or 136-bit values, it gives no guarantee past about 2^62 hashes in total. The chain, the chain tree and the lotteries without a signature use only 256-bit secrets and nodes, and with up to 2^40 keys the terms of their quantum bounds for collisions and for guesses remain below 1 up to about 2^83 hashes (proofs.md, sections 1 and 3).

**Compared with ECVRF (80 B) and BLS (48 B).** In a group, a single check of the key covers every input, whereas a table has to commit to each input. A table retains uniqueness for any key, unbiasability, short keys and the unique proofs of BLS, and adds forward security at little cost. For lotteries, a table can be smaller than either. It gives up unlimited arbitrary inputs, and its proof is no longer a signature. It also gives up blinding, publicly derived keys, aggregation and cheap distributed key generation.

**From a standard signature.** Every single-tree LMS signature that uses 256-bit hashes already contains an indexed VRF (section 6).

## 1. The chain tree

H has 256 bits, a separate label for each use, and prefix-free inputs. There are 2^h chains of length L, and *position* (c, j) is step j of chain c, for j from 1 to L.

- **Key.** Derive x(c, L) from a 32-byte seed, and set x(c, j−1) = H(x(c, j)). The public key pk is the Merkle root of the *heads* x(c, 0). A seed must serve only one key, or the public head of a short chain would be a secret of a longer one.
- **Output** on message m: y = H(pk, c, j, x(c, j), m).
- **Proof:** x(c, j) and the h siblings of its head.
- **Verify.** Check that c < 2^h, that 1 ≤ j ≤ L and that there are h siblings. Hash j steps, climb to the root, compare, and compute y. The key does not bind h, L or the map from slots to positions. The protocol must fix them, since an owner who could choose them would have two outputs for a slot.

h = 0 gives the *chain*, and L = 1 the *Merkle table*. The table's secrets need only 16 bytes, if each is hashed with c and a 16-byte salt from pk. That is its whole gain on iVRF in proof size.

**Theorem 1.** Let the attacker make q queries, counting here and below those that verify what it presents.

- Two different proofs for one position give a collision of H. <sup>[Lean](../../lean/Vrf/Hash/ChainTree/Statement.lean)</sup>
- With at most 2^128 honest secrets, the scheme is within q/2^128 of the following ideal, or 2q/2^64 for quantum queries, unless honest values or salts coincide. Outputs are a random function of position and message. An opening hands the attacker that function, **and the power to prove it**, for all messages at that position and at the earlier ones of its chain. All else stays random, even given any number of outputs without proofs. <sup>[Lean](../../lean/Vrf/Hash/Secrecy/Statement.lean)</sup>
- Let a random function contain some wanted outputs with probability ε. An owner can show them with probability at most qε, or 10q²ε for quantum queries, apart from collisions. If messages contain a beacon that follows registration, the bound is ε, apart from collisions and a guess of the beacon. For quantum queries these terms add to its square root. <sup>[Lean](../../lean/Vrf/Hash/Bias/Statement/Schemes.lean)</sup>

So an indexed VRF is exactly a VRF on the slot number, followed by a public hash.

Coincidences add V²/2^257 for V honest values, under 2^−132 at 2^40 keys of 2^20 slots, and n²/2^129 for the salts of n tables. The last term is 2^−49 at 2^40 tables, and drops out if only runs with distinct honest salts count, as on a ledger that refuses a repeated salt.

**A malicious table** is harmless only because pk enters the output hash. If it did not, an owner who knows the messages would grind each leaf separately and win every lottery (shown in Lean for a table of four leaves). <sup>[Lean](../../lean/Vrf/Hash/Bias/Witness/Claims.lean)</sup> Even with pk in the hash, a known message lets the owner try one key after another, as with any VRF. In the Merkle table each attempt changes one leaf and costs h + 2 hashes. At h = 20, about 22,000 hashes on average therefore win one chosen slot at 1 in 1,000. An owner that gives up half of its slots needs 2,000 hashes, since the top sibling may be any string and each attempt then costs two hashes. <sup>[Lean](../../lean/Vrf/Hash/ChainTree/Witness/Tries.lean)</sup>

**Accounts must also be kept apart.** An *account* is an identity on a ledger that holds stake and registers a key. Accounts whose outputs are equal are elected together. As a result, if an account's chance of a seat is proportional to its stake, 20% of the stake split into 200 accounts fills a quorum of 200 in a committee with a mean of 300 seats 30% of the time (tables.md). Registering one key in many accounts has this effect. The account must therefore be part of the input, or duplicate keys must be banned. A ban suffices only with pk in the output hash, since distinct keys can share their secrets. Giunta and Stewart (2024/435) describe this class of attack.

## 2. The whole trade-off

A *hash graph* is any key in which each node is a secret or a hash of other nodes, and each slot's proof is a fixed set of nodes. This covers trees of any arity, skip lists, and secrets derived from other secrets. The user chooses a partial order, which says which slots an opening may expose. Its *width* W is the largest number of slots of which none may expose another.

**Theorem 2.** <sup>[Lean](../../lean/Vrf/Hash/Graph/Statement.lean)</sup> A hash graph with N slots has **P·2^(k−1) ≥ max(W, N/T)**, unless k proofs and kT hashes, beside those of the output itself, predict an unexposed output with certainty. With the same exception, a prover with S fixed stored nodes, the public ones included, and U hashes for each proof has N ≤ S·(U + T).

Each slot must reveal a new node, and its other k − 1 nodes must cut the other slots' new nodes off from the root. Submodularity of cuts allows only 2^(k−1) such nodes.

Conversely, Dilworth's theorem covers any order by at most W + N/L chains of length L. So one construction serves every order. <sup>[Lean](../../lean/Vrf/Hash/Graph/Statement.lean)</sup>

| Requirement | W | Layout |
|---|---|---|
| Any order | N | the Merkle table |
| In order | 1 | any chain tree |
| Any order within w consecutive slots | w | put slot t on chain t mod w |
| Unopened outputs survive a theft of the key w slots later | N/w | put w consecutive slots on each chain, derive the chains from a seed tree in place of one seed, and erase each after use |

So **32 bytes of proof buy one doubling** of the slots, or one halving of the public key or of the verifier's work. At 2^20 slots, no hash graph has fewer nodes than these, if it serves any order in the first column, and if its verifier makes fewer than twice the chain length in hashes in the others: <sup>[Lean](../../lean/Vrf/Hash/Graph/Statement.lean)</sup>

| Chain length | 1 (any order) | 32 | 256 | 1,024 | 4,096 | 65,536 |
|---|---|---|---|---|---|---|
| Verification, ms | 0.015 | 0.022 | 0.096 | 0.36 | 1.4 | 22 |
| Proof with one node in the key | 656 | 512 | 416 | 352 | 288 | 160 |
| With a 1 KiB key | 496 | 352 | 256 | 192 | 128 | 32 |
| With a 32 KiB key | 336 | 192 | 96 | 32 | 32 | 32 |

The times are *estimated*, and the summary has *measured* ones for lengths 1 and 1,024.

The theorem counts nodes, and does not cover schemes that split or XOR them. So it does not show that 656 B and 352 B are the fewest bytes possible.

By a *follower* we mean a verifier that has seen the earlier proofs. For a follower, the nodes it stores count as P, and the longest gap between proofs counts as N. A Merkle table then averages 48 B if every slot is opened, and 339 B if one slot in 1,000 is. With chains of 1,024 consecutive slots the averages are 32 B and 61 B respectively. When slots come in order, the follower stores at most one 640 B path for each key. At 2^20 slots, both for the table and for chains of 1,024, the prover stores a seed and less than 100 kB of cache, while a single chain requires 672 B, with the pebbling of 2014/329, a schedule that reverses a hash chain from a few stored values.

## 3. The spend-on-win lottery

Since a losing ticket is never shown, its secret is not used up. Each secret is kept until it wins, and the owner moves along the chain only after that win. Because each secret hashes to all the earlier ones, the verifier can check that the position is correct.

Cut the slots into *windows*, and give each window m consecutive positions of one chain. An *epoch* is a run of slots in one window that share a beacon. Before the beacons, the owner registers its key, its windows and a *cap* p on its rate of winning. A window's *schedule* starts at its first slot and position, and repeats these steps.

1. Read the position's output on (account, epoch, beacon) as a fraction u. Skip ⌊ln u / ln(1 − p)⌋ slots, in fixed-point arithmetic.
2. If that leaves the epoch, go to the start of the next epoch, and keep the position.
3. Otherwise this slot is a *candidate*, and its value is p times a second such fraction. Move on by one slot and one position.

A candidate wins if its value is below the owner's rate. The rate may be anything up to p, and may differ from slot to slot. It may fall at any time, but it must not rise once the slot's beacon is known, since the owner then knows its values. An owner who could move a rate r among n accounts would win a slot with probability 1 − (1 − r)^n, about n times as often while nr is small. So with one beacon, every rise in the key's life is fixed in advance, as in any lottery that compares an output with a rate.

The ticket is the position's proof. The verifier hashes it until it opens, which finds the position, and then replays the window's schedule. It reads the key's registered windows and cap, which the 32 B key does not hold, and keeps no other state for any key.

**Theorem 3.** <sup>[Lean](../../lean/Vrf/Hash/Lottery/Statement.lean)</sup> Under one sequence of beacons, and with the errors of Theorem 1 and the rounding in step 1 (below 2^−193 for each key of 2^20 slots), each slot has an independent uniform value, secret until a ticket for it or a later slot is shown. The owner can prove just the first m values below p in each window. Neither withholding nor a change of rate alters any value.

**Bias.** An owner shows a wanted pattern of wins with at most the probability that independent values contain it, apart from the rounding and from collisions and guesses of beacons, which add as in Theorem 1. <sup>[Lean](../../lean/Vrf/Hash/Lottery/Statement/Turns.lean)</sup> The bound has three conditions.

- Each key registers before the first beacon of the windows it uses. The keys share their parameters (windows, epochs, m and cap among them), and the pairs of key and account are distinct.
- The wanted pattern of wins, with the rate of each key in each slot, is fixed before the very first beacon, although a key for later windows may register after it. For an owner who moves a rate r among n accounts between beacons, the bound for a slot is therefore 1 − (1 − r)^n. That the true chance stays at most about r is *sketched*.
- Each beacon is hard to guess given all earlier messages, tickets among them, and does not otherwise depend on the hash. So the bound does not cover beacons that are hashed from tickets alone.

In the table below, the windows lie on one chain or are spread over the chains of a chain tree. A win is *forfeited* when its window has no position left.

| Beacons, at p = 1/1,000 | Window | m | Chains | Ticket | Verify | Wins forfeited |
|---|---|---|---|---|---|---|
| One, or a few | 2^20 | 1,498 | 1 | 32 B | 0.53 ms† | under 2^−128 |
| One in each slot | 8,192 | 24 | 1 | 32 B | 0.85 ms† | 2^−21 |
| One in each slot | 4,096 | 16 | 8 | 128 B | 0.21 ms† | 2^−21 |
| One in each slot | 256 | 6 | 16 | 160 B | 0.55 ms | 2^−24 |

The forfeited shares are upper bounds that hold at any fixed rate. <sup>[Lean](../../lean/Vrf/Hash/Lottery/Statement/Law.lean)</sup> For the first row, the verifier finds each *gap*, the number of slots skipped in step 1, with 64-bit arithmetic, and moves to 256 bits only near a boundary between two values of the gap. Working in 256 bits throughout raises the verifier's time to 1.5 ms†. For 2^30 slots, 1,024 chains as in the first row need 354 B, of which two bytes give the position, and 56 ms of key generation, compared with 640 B and 39 s for a chain tree with chains of 2,048. When each slot has a beacon of its own, the owner draws in every slot, which means that finding a win needs about 0.27 ms† in total, and proving it then takes 0.001 ms†.

**Why the cap and the windows come first.** If gaps followed the current rate, shedding 1% of the stake after the beacon would move a win to nearly any chosen slot. So would choosing a window's first slot after the beacon (both *measured*, in findings 3 and 4 of [analysis/s-hash.md](../../analysis/s-hash.md)).

**What is given up.** There is no separate proof of a loss, but a ticket settles the earlier slots in its window. The chain lengthens as the cap grows. The verifier needs every beacon in the window, and for the 128 B ticket these amount to 128 KiB. These beacons must be authentic: an owner who supplies the earlier ones can try all m positions at a slot, and thereby win about m times as often (15.8 times at m = 16, *measured* in [analysis/s-hash.md](../../analysis/s-hash.md#3-two-conditions-on-the-lotterys-windows-and-beacons)). Lean proves the m trials, but not the factor. <sup>[Lean](../../lean/Vrf/Hash/Lottery/Statement/Broken.lean)</sup> When two branches of a ledger carry different beacons, a ticket shown on one branch may expose later slots of the same window on the other.

**Corruption after a beacon.** An attacker who picks its victims late must not see which keys win, nor their outputs. A slot's value fixes both, and Theorem 3 keeps its errors if other owners are corrupted at any time. <sup>[Lean](../../lean/Vrf/Hash/Lottery/Statement/Late.lean)</sup> Apart from collisions, a thief can show only the tickets that the owner could claim, and a ticket gives away those for the earlier slots of its chain. <sup>[Lean](../../lean/Vrf/Hash/Lottery/Statement/Thief.lean)</sup> With one beacon a thief gets every win of the key, past and future. The resulting bound on the wins of stolen keys is *sketched* in proofs.md.

## 4. Nodes shorter than 256 bits

Because the owner chooses both sides of a collision, it can fork a 128-bit node, that is, find two inputs that hash to one node, in 2^64 steps. A salt prevents this only if the node's input was fixed before the salt.

### The self-salting chain

Let each value be the salt for the next. With a 136-bit hash F and a salt ρ for the key, draw the last two values and compute backwards:

> x(j−2) = F(ρ, j, x(j−1), x(j)).

The public key is (ρ, x(−1), x(0)). The proof for slot j is x(j), and the output is H(pk, j, x(j), m). A follower holds the two previous values and checks the equation. After a skipped slot it needs two new values.

To fork slot j, the owner must fix x(j−1) first and then search for a collision. But slot j + 1 shows that x(j−1) is a hash of x(j), and so came second. An owner who plants a fork can therefore continue *neither* branch.

**Theorem 4.** <sup>[Lean](../../lean/Vrf/Hash/SelfSalt/Statement.lean)</sup> An owner can open each slot in at most one way, apart from the last slot that it can open at all. That slot has at most 31 values. The error is q/2^128, or 10q²/2^128 for quantum queries.

It follows that a value is exactly unique as soon as its successor appears. A plain chain sent in halves, in which each 32-byte value serves two consecutive slots, provides the same in 16 B (*sketched*; run in [analysis/s-hash.md](../../analysis/s-hash.md)), but its first halves cannot be checked until the second halves arrive. What the salt adds is an immediate check. If values are 16 bytes, a search of 2^124 hashes, with about as much memory, finds a fork that continues and so breaks the self-salting chain (*computed*; tables.md).

**The catch.** Forking a last value takes 2^68 hashes, <sup>[Lean](../../lean/Vrf/Hash/SelfSalt/Statement/Witness.lean)</sup> or 2^45 quantum queries with a table of that size in quantum-accessible memory. The owner picks the slot and pays only once: the key then forks under every beacon, and in every account that may register it. Across n slots the mean number of values is at most 1 + 30/n, yet the owner's seats double in the slot it chose. That makes this chain unsafe for committees, and anywhere keys can be replaced at will.

It is tolerable for a feed of outputs, one in each slot, from one long-lived key, where withholding already gives a similar choice in every slot. If messages name the account and a later beacon, 2^60 classical hashes on each side of the beacon raise the chance of a wanted output for a given account, slot and message by at most 2^−15. <sup>[Lean](../../lean/Vrf/Hash/SelfSalt/Statement/Single.lean)</sup> A key that retires must show one further value, or a fork in its final slot will go unnoticed.

### The audited table

The owner sends its heads, and a table's own salt, to a registrar, who *then* draws a 16-byte salt. The registrar rehashes each head to 128 bits, and builds a tree of 128-bit nodes. Every hash takes the salt and its own address. The salts and this root become the key. A verifier must know that the registrar made it, from a ledger or from a certificate that the sizes leave out. In the ROM the salt may instead be the 256-bit hash of the heads, so that anyone can repeat the audit.

**Theorem 5.** <sup>[Lean](../../lean/Vrf/Hash/Audit/Statement.lean)</sup> A fork breaks collision resistance, or the target collision resistance on which SPHINCS+ rests (2019/1086). Pseudorandomness is as in Theorem 1, even with the heads public. <sup>[Lean](../../lean/Vrf/Hash/Audit/Statement/Secrecy.lean)</sup> The registrar's salt acts as a beacon on all messages, so one registration shows wanted outputs with probability ε, apart from a fork and a guess of the salt. For quantum queries the guess and 256-bit collisions add to its square root. <sup>[Lean](../../lean/Vrf/Hash/Audit/Statement/Bias.lean)</sup> The owner can draw the hashed salt again alone, so for classical queries the bound is then qε, apart from a fork and a term of about 2^h·q²/2^256 for 2^h heads. <sup>[Lean](../../lean/Vrf/Hash/Audit/Statement/Salted.lean)</sup> The factor on ε need not count the hashes that build trees of 128-bit nodes. <sup>[Lean](../../lean/Vrf/Hash/Audit/Statement/Spared.lean)</sup>

If the registrar reads a level of 2^a nodes, the a siblings on a path from that level to the root shrink from 32 to 16 bytes, which saves 16a bytes. Hence the table takes 336 B after 32 MiB, and the chain tree takes 192 B after 32 KiB. <sup>[Lean](../../lean/Vrf/Hash/Audit/Statement.lean)</sup> This suits a ledger where reading costs less than storing. If the registrar is corrupt, the key forks by a birthday search on a 128-bit node: an owner who learns the salt early needs 2^65 hashes (proofs.md, section 5). A verifier that can store 32 KiB gets 336 B without trust, from a longer key (section 2).

A *deadline* can replace the registrar. Take the salt from the account and a beacon just before registration. The beacon must be as hard to guess as a node, and each account registers one key. If the owner has 2^80 classical hashes in the interval from that beacon to registration, 192-bit nodes give 496 B and fail with probability 2^−33 in each such interval. <sup>[Lean](../../lean/Vrf/Hash/Audit/Statement.lean)</sup> The owner sees the salt before it registers, so it shows wanted outputs with probability at most 2^80·ε in each interval, apart from the same failure. <sup>[Lean](../../lean/Vrf/Hash/Audit/Statement/Timed.lean)</sup> This is not category 1.

## 5. Several messages in a slot

Two cases cost nothing extra. When proofs may wait until the end of the slot, a single opening proves any number of outputs. When the protocol numbers its messages, each number is a slot.

**The one-input VRF** keeps the outputs on a slot's other messages secret once one proof has been given. It is a unique Winternitz signature. The idea is that of X-VRF (2021/302), which uses its XMSS signature to the same end. Because the signer may choose neither a randomiser nor a counter, we commit to the randomiser and let the verifier recompute the counter. <sup>[Lean](../../lean/Vrf/Hash/OneInput/Statement/Scheme.lean)</sup>

- A leaf hashes its address, a secret 16-byte r, and the ends of 16 chains of 256 values, whose steps hash a 16-byte salt from pk.
- For input m, take the **least** counter for which the first 16 bytes of H(pk, slot, r, m, counter) sum to 2,040. That takes 748 trials on average; give up after 2^17.
- The proof is r, the chain values at those 16 digits, and the path. The verifier repeats the search and completes the chains.
- The output is H(pk, slot, counter, r, chain values, m).

It takes 528 B and a path. The bounds of Theorem 1 hold for up to 2^40 keys of 2^20 slots and 2^64 requests, with (q + 1)/2^128 up to q = 2^120, or (2q + 1)/2^64 for quantum queries, as the distance from the ideal unless salts coincide. <sup>[Lean](../../lean/Vrf/Hash/OneInput/Statement.lean)</sup> A second proof voids that slot's pseudorandomness. <sup>[Lean](../../lean/Vrf/Hash/OneInput/Statement/Ideal.lean)</sup> A ten-bit input i needs neither randomiser nor counter. It gives the two digits i and 1,023 − i directly, on two chains of 1,024 values, which we call *opposite* because one digit rises as the other falls. So opening one slot in each 1,024 and hiding the rest takes 384 B. That key keeps its salt, and a further hash of the output takes the message. <sup>[Lean](../../lean/Vrf/Hash/OneInput/Statement/Messages.lean)</sup>

X-VRF's proof takes 2.76 kB at 2^19 slots (*quoted*), on chains of 16 values. On such chains ours takes 1,680 B at 2^20 slots. As in X-VRF (Lemma 1 there), uniqueness rests on collision resistance, and so our chains have 256-bit values. Second-preimage resistance does not bind an owner, who can build a known collision into a chain (Bodaghi and Safavi-Naini, FC 2024).

**The secret walk** allows Q proofs on arbitrary inputs, and unlimited outputs without proofs. The key hashes the roots of k Merkle tables of t secrets. The index into table j is H(pk, j, m, the secrets met so far) mod t. The output hashes pk, m and all k secrets, and the proof opens them.

If the indices were public, k proofs on chosen inputs would uncover the secrets of a target. <sup>[Lean](../../lean/Vrf/Hash/Walk/Statement.lean)</sup> In this design an attacker can target table j only with an input that passes every earlier table on exposed secrets, and such inputs grow fewer from table to table until they run out.

**Theorem 6** (with a numerical step). <sup>[Lean](../../lean/Vrf/Hash/Walk/Statement.lean)</sup> For one key and q classical queries, at Q = 2^10, the advantage is at most 2q/2^128 for 14 tables of 2^20, or for 35 tables of 2^14.

The first set, of 14 tables, comes to 9,184 B, which is larger than [a proof about a cipher's circuit](../d-symmetric/README.md). The second, of 35 tables, is 560 B if an 18 MB key lists its leaves. Both sides then hash that key once under the label of the indices and once under that of the output, and store the two SHA-256 states reached after it. Some mechanism must enforce Q, because 2Q proofs reduce the second to 2^108 trials of plain search, in which the attacker evaluates other inputs on the exposed secrets. <sup>[Lean](../../lean/Vrf/Hash/Walk/Witness/Controls.lean)</sup>

## 6. Signatures and stock verifiers

Because a signature need not be unique, its nodes can be 128 bits long. A Winternitz signature of the form in section 5 is then 274 B, counter included. Using a separate key for each slot, erased once it signs or the slot ends, makes it forward secure and brings it to 594 B. Placing these keys under the VRF's tree yields **786 B** in order and 930 B in any order, with 160 s of key generation. <sup>[Lean](../../lean/Vrf/Hash/Clock/Statement.lean)</sup>

**Clocked keys** serve a signer that seldom signs. Give each run of 1,024 slots eight one-time keys, and spend them in turn. Replace each key's r by a chain, its *clock*, whose end is in the leaf. In every slot the owner hashes each unspent clock one step forward and erases the old value. A signature covers its slot's number, and its randomiser is the clock at that slot. A thief cannot wind a clock back.

The clock both dates a key and randomises its signature, and each role stops an attack (findings 5 and 6 of [analysis/s-hash.md](../../analysis/s-hash.md)). If keys were numbered only by wins, the unspent keys that a thief steals would fall in the past under a different beacon (*measured*). If the ticket were the randomiser, then once it was shown, anyone who supplied the message could forge in 2^69 hashes (*computed*, and run on 32-bit digests).

The owner must **tick the other clocks before it releases a signature**, as Praos evolves its key (2017/573). Otherwise whoever corrupts a leader on seeing its block signs a second block with the next key. So the owner signs at most once in a slot. The count of spent keys must also never roll back. <sup>[Lean](../../lean/Vrf/Hash/Clock/Statement/Broken.lean)</sup> Once a key has signed twice, even in different slots, a forgery takes about 2^29 hashes (*computed*, [analysis/s-hash.md](../../analysis/s-hash.md)).

**Theorem 7.** <sup>[Lean](../../lean/Vrf/Hash/Clock/Statement.lean)</sup> A thief forges for a slot that the clocks have passed with probability at most 4q/2^128, or 24q²/2^128 for quantum queries. That is within two bits of work of key search on AES-128. With the roots in the public keys, the bound holds for up to 2^36 owners at once if their salts differ, which random salts fail to do with probability up to 2^−57. <sup>[Lean](../../lean/Vrf/Hash/Clock/Statement/Many.lean)</sup>

Including its path, the signature is 482 B, and a 32-byte ticket brings it to **514 B**. Its security does not depend on beacons or stake, and the ticket may be shown first. Eight keys for each run forfeit 2^−19 of the wins at a rate of 1/1,000. <sup>[Lean](../../lean/Vrf/Hash/Clock/Statement.lean)</sup> Thirteen chains of 1,024 values and a three-byte counter yield 467 B with the ticket, with verification at 1.4 ms and key generation at 4.3 s, and save as much in a chain tree with these keys. The bounds of Theorem 7 apply to them unchanged. <sup>[Lean](../../lean/Vrf/Hash/Clock/Statement/Long.lean)</sup>

iVRF with Falcon takes 19 minutes to make a key of 2^18 leaves, each with its own Falcon key, but verifies in 0.05 ms (both *quoted*) and can sign often.

**LMS and XMSS serve as VRFs** (*proved* for LMS, *sketched* for XMSS), with one tree, 256-bit hashes and the leaf index forced to the slot. An LMS leaf's one-time public key K is bound by the root. It is secret until that leaf signs, because other paths show only its hash (2017/553). So H(pk, slot, K, m) is an indexed VRF at no extra bytes, whatever was signed. <sup>[Lean](../../lean/Vrf/Hash/Lms/Statement.lean)</sup> This holds whether the chains start from a seed or from independent draws, as RFC 8554 allows. The proof of pseudorandomness takes a key whose identifier is drawn at random, and leaves out a signer that derives its identifier or its randomisers from the seed. The output needs a tag of its own, apart from those of LMS, and the length of m before m, since SHA-256 would otherwise extend an output to longer messages. The verifier already computes K, and must export it or compute it again. A hardware module yields K only by signing. For XMSS the secret is the list of chain ends, since other paths show their compressed value (RFC 8391).

With the 192-bit parameter sets, this VRF has only 96-bit uniqueness. **SLH-DSA, XMSS^MT and HSS with two or more levels do not work as VRFs** in this way, because only their top tree is bound. The fork is *proved* for HSS with two levels <sup>[Lean](../../lean/Vrf/Hash/Lms/Witness/Claims.lean)</sup>, and the remaining cases follow by analogy. Neither fact matters for their use as signatures, which need not be unique. The second fact was observed for SPHINCS+ in 2019/574, as a channel for a backdoored signer ([note 000011](../../../000011-bitcoin-upgrade/13-signing-devices.md#a-device-that-leaks-its-seed)).

## 7. Renewing a key

A hypertree uses one-time keys to sign the roots of its lower trees, so that those trees can be built later. A one-time signature protects against outsiders, but not against its owner, who can sign any lower root. So if our tables were hung under a hypertree, each choice of lower table would give a new valid output. Slashing two signatures from one key would not help, since the owner tries many tables and publishes one (*sketched*).

**Theorem 8.** <sup>[Lean](../../lean/Vrf/Hash/KeyGen/Statement.lean)</sup> Take any perfectly complete scheme in the ROM in which two conflicting verifications always contain a collision. If key generation sees σ bits of coins and hash answers, then 2σ proofs, on inputs of which none opens a later one, let an attacker predict an output with probability at least 0.55, less a negligible amount, by polynomially many queries and unlimited computation. With 256-bit hashes, σ = 2^30 and up to 2^22 queries in each algorithm, as for a table of 2^20 slots, that is under 2^31 proofs and 2^110 queries.

Since σ counts bits, this limit is linear in the hashes of key generation to within a factor of about 512. The theorem does not rule out schemes that fall outside its two conditions. Our tables must be renewed, and each of these ways to do it brings in something else. The first result in the table is Theorem 1 for each posted key, and the other two are *sketched*.

| Renewal | Cost | Result |
|---|---|---|
| **Post the next key on a ledger** before its beacon | 32 B for each renewal | Unique for the ledger's readers. |
| Commit to each table's seed, and reveal it afterwards | 32 B an epoch | Cheating is caught late, and the epoch's outputs become public. |
| Open all but one of m seeded tables | m times the work, and a beacon | Cheating succeeds once in m. |

## 8. Checks, prior art and open problems

**Checks** (*measured*; ref.out, toy.out, stock.out).

- The designs in the summary all ran at full size, and each rejected a proof with one bit flipped, whichever byte the flip was in. The one-input VRF fills the subtrees off its path with random strings.
- In 120,000 small runs, the lottery's schedule agreed with independent trials.
- On 20-bit values, the self-salting chain's last value forked after 2^10.4 hashes, and a fork that continues took 2^18.5.
- As the key's owner, we made 50 LMS signatures from one leaf, all with the same K, and ten HSS signatures for one index, with ten values of K. All are valid signatures, and OpenJDK's verifier correctly accepted them.
- A thief tried each stolen clocked key against each known clock value, and did not forge in any of 40 slots ([analysis/s-hash.md](../../analysis/s-hash.md), which also runs the attacks that lead to the four conditions on clocks, spent keys, windows and beacons).

ref.py ticks the clocks and fixes the windows, but rollback and beacon authenticity are left to its caller. The caller of the verifier in c/ must also refuse tickets for future slots, since that verifier is not told how many beacons it has and would otherwise read past the last beacon. The Rust implementation returns an error in that situation.

**Files.** calc.py prints tables.md and walk.py evaluates Theorem 6's bound, from which calc.py takes the secret walk's number of tables. ref.py runs every design in the summary's comparison, the experiments are in toy.py, and stock.py tests against OpenJDK 21. The C prototype, its tests and its times are in c/. The commands are listed in [runs.toml](runs.toml), and running `python3 run.py designs/d-hash` from the note's folder repeats them.

**Prior art.** The Merkle table and the chain tree have the structure of iVRF (2022/993), and the one-input VRF follows X-VRF (2021/302). Caucus, as described in 2018/319, elects leaders with a chain and a beacon. The secret walk is DFORS (2020/564), here with the adaptive bound of Theorem 6. The fixed digit sum goes back to Bos and Chaum and to Vaudenay, and is optimal among tree-shaped one-time signatures (2023/850). WOTS+C (2022/778) reaches it with a counter. The clock is a hash-chain range proof, which goes back to Rivest and Shamir's PayWord (see 2021/297). Theorem 2 models keys in the way that Bleichenbacher and Maurer (CRYPTO 1994) modelled one-time signatures, as directed acyclic graphs of hashes (see 2023/850, §4.1). BLT-W (2019/673) already spends one-time keys successively and dates each by a chain, which runs the other way and needs a time-stamping service. Rohatgi (CCS 1999) commits to the randomiser, and the leader election known as proof of elapsed time relies on waiting times. Theorem 2 depends on a sharp form of Marx's anti-isolation lemma (Pilipczuk and Wahlström, arXiv 1507.02178, Lemma 4.3).

**Open problems.**

1. For arbitrary uses of the oracle, does the law of Theorem 2 hold with sizes counted in bits rather than in nodes?
2. Does exact uniqueness, without a delay or a certificate, cost a follower 32 B?
3. There are no QROM proofs for the walk's pseudorandomness or the self-salting chain's bias, and we know no attack beyond Grover's. Uniqueness and bias under a hashed salt or a deadline have no such proof either, and a deadline must leave room for quantum collision search, which costs about 2^64 queries at 192 bits.
