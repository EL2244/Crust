# Signed anchors for the cell design: paying once, and privacy with standard BLAKE3

A wallet sends a payment, and it does not appear on the chain. When is it safe to try again? If two attempts spend different notes, both can be mined, and the user *pays twice*.

This page studies a variant of [the cell design](../systems/cell-design.md), which builds each transaction from identical cells of two inputs and two outputs. In the variant, signatures cover the fee and the *anchor*, the recent block against which the inputs are proved. An approved payment is then good only on chains that contain that block, and only for 64 blocks after it. By keeping a small record of each attempt, called a *lock*, the wallet ensures that no chain accepts both an attempt and a retry that names it, provided that it has read the chain since their anchors. For shielded inputs, the proof needs only collision resistance and checks that validators make outside the circuit.

The price is haste. Signing, proving and first relay must fit in 24 to 31 blocks, or about 30 to 39 minutes, so slow signers cannot spend. The variant also gives up [re-proving without re-signing](../../goals.md#r7) and [raising the fee after signing](../../goals.md#r8).

The page then continues [the cell design's privacy theorem](cell-privacy-theorem.md), which we call the *base theorem*. We work out what the locks can reveal, and carry the theorem over to this wallet in [the standard mode](../systems/cell-standard-blake3-mode.md), which calls BLAKE3 only through its public interface. With BLAKE3 idealized, the figures stay within four bits of the base theorem's. The proofs treat classical attackers and concern the rules as written. [A model of the lock rules](../../code/zero-knowledge/cell-privacy-standard-mode/) tests paying once, [conditions M3 and M4](#conditions-on-the-log) on the locks, the end of waits and that selection reads no payee, on random histories. In it a range is a whole transaction, records come from no server, and there are no sessions or returned pivots.

## 1. Two ways to retry safely

Alice approves a payment with anchor 800, so it can be mined only in blocks 811 to 864. Before anything is signed, Alice's wallet writes a lock that holds the height 864 and singles out one of the inputs, the *pivot*. The payment seems to be stuck, and Alice asks for a retry.

Suppose that the retry has anchor 832. The first attempt could still be mined, so the wallet makes the retry spend the pivot too. The two then share a nullifier, and a chain takes at most one.

Suppose instead that the retry has anchor 864. The wallet checks that the pivot is unspent, which shows that on its own chain the first attempt expired unmined. Another chain might have mined it. But the retry signs the hash of block 864, and so is valid only on chains with the very history that the wallet has just checked. It need not share any input with the first attempt.

The full rules extend this to co-signers who keep locks of their own, to cancellations, to attempts known only from the mempool, and to lost disks.

## 2. Signing the anchor

We use the objects and rule labels of [the cell specification](../systems/cell-specification.md). A *device* holds the seed, and an *approval* is the user's consent in an honest run of its command APPROVE. The *host* is the computer that drives the device. It lays out a payment as a *plan* with Build, keeps the work in progress in a *session*, and proves with Prove. An account's *policy* is a threshold of its members' keys, and is *honest* if the adversary holds fewer than that threshold.

A transaction with $m$ cells has $2m$ *actions*, each of which spends one note, possibly a dummy, and makes one. Commitments called *links* pass hidden state from cell to cell. An approval signs a message `msg` that binds the transaction's sighash `sh` and a *range* $[\mathtt{lo}, \mathtt{hi}]$ of its actions. In a *joint* session, several payers each approve their own range. A *version* is one proved instance of a transaction. A transaction may also have transparent outputs, and transparent inputs that each spend an earlier output, or *prevout*. Every statement about these rests on Assumption (transparent layer), in Appendix A.6 of the design.

Consensus rule C2 accepts a transaction at height $t$ only if its anchor height $h$ is a multiple of 8 with $h + 11 \le t \le h + 64$, in the same *branch* (the period between two upgrades). Write $[y] = 8\lfloor (y - 10)/8 \rfloor$, so that $[\mathrm{tip}]$ is the newest anchor old enough for the next block. The anchor fixes the price $b(h)$ of an action, and with it the fee $\phi$, which consensus deducts from output 0.

In the specification's own wallet, the *default wallet*, an approval signs a hidden *scope* `sc`: its range, a deadline $D$ and a cap on the fee. The prover picks the anchor, and the circuit enforces both limits. Here the sighash includes the *signed anchor*, the digest

```math
\mathtt{sa} = \mathrm{B2}(\mathtt{anc};\ 64,\ h,\ \text{hash of block } h,\ \phi),
```

with fields of fixed width, where $\mathrm{B2}$ is the hash used for transaction digests. The circuit stays the same, and the other rules change as follows.

- **Wire.** The txid covers the byte $(h/8) \bmod 256$, in a slot that is empty if $m = 0$. If $m > 0$, then `sh` and every other signature digest hold both the byte and `sa` in that slot, and the expiry height is 0. The mutable section, which lies outside the txid, keeps only the version's salt $s$ and the links. A verifier keeps header hashes, finds $h$ from the byte and C2, and computes `sa` on its own chain, so `sa` is never sent.
- **Relay.** A relay tests C2 before C1, the rule on encodings and transparent items. It *admits* $h$ if C2 allows it in the next block and $[\mathrm{tip}] - 24 \le h \le [\mathrm{tip}]$. These are the four newest anchors, 10 to 41 blocks below the tip, and a version needs an admitted anchor when first seen. Its conflict record stays until $h + 64$, or until its branch or block $h$ is gone. Meanwhile no other version of its txid is taken, except from a block on a side fork. An evicted txid may return once in each period of 8 blocks, up to $h + 64$. Caches keyed by wtxid (the identifier that also covers the mutable section), and caches of transparent authorization, are keyed by wtxid and `sa`.
- **Device.** In place of its scope `sc`, APPROVE reads the range, $h$, the block hash and $\phi$. Device rule D1 also tests that $8 \mid h$, that $`0 < h < 2^{32} - 64`$, that $`\phi < 2^{51}`$ and that the expiry height is 0. It derives the byte, `sa`, the deadline $D = h + 64$, and the cap, which is $\phi$ (or 0 if $\mathtt{lo} > 0$). The screen shows the cap as the fee, and the user has no deadline to check. At $m = 0$ the signing code computes the empty slot itself.
- **Build** takes $h = [\mathrm{tip}]$, or in a joint session the agreed $h$ if relay admits it, and derives the deadline and cap as the device does. Rules K1 and K2 below come first, replacing the retry rules Y1 to Y4 and the skipping of pending inputs. They do not apply to coinbase notes or to *shadow* cells, which serve as proofs off chain. The *intent* $V$, Build's digest of the plan, holds no request id, cancel bit or Y3 bit. Any change to `sa`, the scopes or the data under the txid means a new Build, which only a user's request starts.
- **Prove**, shadows apart, proves at Build's $h$. It stops if its session is gone, if the host's chain lacks block $h$, holds one of its nullifiers or spends one of its transparent inputs, if the next block is outside the branch of `sh`, or if relay does not admit $h$. It reads and writes no lock. A delegated prover can vary only the salt, links and proofs.
- **Joint.** The parties also agree on $h$ and its block hash. They take Build's $h$ on the lowest of their tips, and a party refuses one more than 8 below its own. By default each pays $2b(h)$ per cell, and cell 0 bears the fee for transparent items. Each checks `sa` on its own chain and proves only at the agreed $h$.

A version now shows the last height at which it can be mined, and only new approvals renew it. Nor can a malicious host obtain a long-lived approval by naming an anchor far in the future, since it would have to know that block's hash.

Signing a recent block's hash is an old idea. [Gaži, Kiayias and Russell](https://eprint.iacr.org/2018/248) use it so that a transaction cannot be moved to an attacker's private chain. [Stifter, Judmayer, Schindler and Weippl](https://eprint.iacr.org/2021/1182) study the risk of transactions whose effect depends on the fork, and that risk applies here: a fork that replaces block $h$ cancels the payment. [The page on expiring approvals](../keys/expiring-approvals.md#related-work) covers the forms in BIP 115 and Solana, which bear on safe retries and on the window.

**Lemma (death height).** Take the witnesses of accepted proofs as given, and assume the hypotheses of the specification's Theorem 2 (spend authority) and collision resistance of $\mathrm{B2}$. Suppose that a valid chain accepts a nullifier of an honest policy at height $t$, in a branch that signs `sa`, and that honest devices follow the rules above in that branch. Then an honest member approved one of the ranges that tile that version, with this chain's $h$, block hash and $\phi$. Also $h + 11 \le t \le h + 64$, and output 0 loses that $\phi$.

Let $`T^*`$ be the greatest height up to which this chain's headers, withheld or not, were all hashed before the approval. Then $`t \le T^* + 64`$ under any host. This bound treats the header hash as a random oracle, and fails with probability at most $(T + l)^2 2^{-256}$. Here $T$ counts the adversary's queries until it shows the chain, and $l$ the hash calls of honest parties, among them one for `sa` in each approval. If the approval followed an honest host's run of rule K3 below on the same request, then $t$ is at most 54 above that host's tip at K3.

*Proof.* The proof of Theorem 2 against theft (event I3) gives an approval of the sighash that the validator computes from its own chain. Collision resistance equates the two values of `sa`, and so the height, hash and fee. C2 bounds $t$, and consensus deducts $\phi$ in the leaf of action 0.

Now take the chain's highest header at or below $h$ that was first hashed after the approval. Its hash appears in the approved request, or in the next header, which was hashed earlier. So a fresh query met a value fixed before it. There are at most $T + l$ queries and as many such values, one in each earlier header and one in each approval, and a pair has probability $2^{-256}$. If there is no such header, then $`h \le T^*`$. An honest host's K3 tests that relay admits $h$, so its tip is at least $h + 10$. ∎

The height $`T^*`$ counts only the accepting chain's own headers, because height is not work. Where the difficulty follows the headers' timestamps, a private fork at low difficulty can stand far above the public tip.

For the default wallet, Theorems V1 and V2 limit [who can prove a transaction again](../recursion/cell-leaf-extraction.md). They use witness indistinguishability and simulation extraction. Here the lemma above and the next one take their place, and use neither.

**Lemma V0 (one sighash).** Barring collisions, all versions of one txid that verify on one chain at one tip have the same sighash.

*Proof.* C2 confines $h$ to a range shorter than the byte's period of 2,048 blocks. So the txid, chain and tip fix $h$, `sa` and the prevouts' amounts and scripts, and these fix the sighash. ∎

The salt, links and proofs can still vary, so the wtxid is malleable. By inspection, the wallet's scan, the lock rules and Prove's stop depend on them only through block hashes and the public verdict that a version verifies, so nothing has to be extracted from them.

## 3. Locks

### What the host knows

The host scans its chain $C$ from a starting height, the *birthday*, and keeps *records* of what its keys find. It has three trial decryptions: In for payments received, Own for its own outputs such as change, and Out for payments sent on record. A record has *body level* if it reads whole transactions.

An *item* is a nullifier or a prevout. It is *filed* at a height where the chain publishes the nullifier or spends the prevout. It is *credited* if a record, read without gaps from its birthday to the tip, holds its note or output, and *absent* otherwise. (That record needs the viewing key `vk` or a stronger key, and for a prevout, body level.) It is *unspent* if it is filed at no height that the record covers. We always order credited items by their place on the chain: notes by position, then prevouts by height, rank in the block and output index.

A cell is *own* if one of its nullifiers is that of a credited note, or of the dummy input that an account of the host derives for that action. An *own input* is a credited prevout, or the nullifier of a credited note of nonzero value.

### What a lock holds

A range *spends* a set $S$ of items. These are the nullifiers of its notes of nonzero value, as device rule D2 opens them, and, only if $\mathtt{lo} = 0$, the prevouts that this host or its device signs for it. A *lock* holds:

- the set $S$ and a pivot $p \in S$;
- a death height $x$;
- a group name, shared by the locks of one *group*, such as an attempt and its retries;
- the txid, which identifies the lock's sessions;
- a label, read only by the screens and marks of K3: the payees, the values, the remainder, whether this is a cancel, and the sum and count of payments made off the record.

At anchor $h$ a lock is *live* if $x > h$, and *dead* otherwise (at $m = 0$, take Build's $h$). A plan *meets* a lock if their sets $S$ intersect. A plan *names* the locks that the user names, the live locks that it meets, and all locks of their groups. A plan that names a lock is never built at $m = 0$. A *cancel* is a plan whose range is the whole transaction, with no payee and no transparent output, that keeps all the value of $S$ but the fee.

The host may also learn of an attempt from the mempool. A *seen* version is a verified version there that has an own input and an anchor $h' > h - 64$ (at $m = 0$, take $h' = [\mathrm{tip}]$ when it is read). It is kept in memory with the hash of block $h'$. The user may name one if it has $m > 0$ and its own inputs $S'$ belong to the plan's accounts. It then counts as a lock on $S'$, with the first item as pivot, death height $h' + 64$, its txid as group name, and as label its transparent outputs and what Out reads.

The locks are the wallet's whole *log*, and they never steer what it reads from the chain. Each group is stored as one checksummed unit. Any set of groups may be lost, and a corrupt one is shown as a loss.

### The rules

K2 is the test from Section 1. K1 chooses inputs with it in view, and K3 runs it again and writes the new lock before anything is signed.

**K1 (inputs).** Build takes the pivots that K2 forces, repeating until no more are forced, and refuses if they do not fit the plan's accounts. It *skips* the items of live locks that are not named, and any own input of a seen version unless a named lock holds it. Unless the user declines, it also takes the *free* pivots: those of dead named locks that are credited, unspent, in the plan's accounts, not skipped and, if notes, in the tree at the anchor.

**K2 (refusals).** The pivot of each named lock must be credited and unspent, and if the lock is live the range must spend it. Otherwise the host refuses, shows any transaction that spent the pivot, and queues nothing. Two *passes* exempt a lock, which stays named.

- The user may pass a dead lock whose pivot is credited and is filed in $C$ above $x$, and not at or below $x$, if the host can account for the spender. Either the spender's txid is that of a lock on this disk, or each output of its own cells is read by Own or by Out. Out counts only in a record of body level, and with its test that one of the cell's nullifiers is the account's.
- A cancel passes the locks whose pivots are filed or absent, and shows them as "not canceled".

A co-signer may hold locks that the builder lacks. If K2 is the only test of K3 that fails at the current tip, the co-signer's user may have it *return*, in order, the credited, unspent pivots of its live named locks that belong to the plan's accounts. The builder's user may copy them into one request on the same accounts, and they are stored nowhere. Build takes those that are credited, unspent, in the tree at the anchor, worth more than $b(h)$ and not skipped, and shows them with $m$ and $\phi$.

**K3 (writing a lock).** Before APPROVE, or any transparent signature at $m > 0$, every signer's host does the following at its user's request, in one durable step.

1. Run the device's checks D1 to D4, except on transparent keys that do not come from the seed, and read $S$.
2. Test `sa`. Test that $C$ is read without gaps to its tip, that the branch is the next block's, that block $h$ is in $C$ by hash, that relay admits $h$, and that $S$ is credited and unspent, with its notes in the tree at the anchor.
3. Show the wallet's own transactions (marked incomplete if the record came through a server), the seen versions as Out reads them, and every lock with its group, label and death height. Mark each lock as live or dead, and whether it is met. Mark it *paid* if its txid is in $C$. Mark it *spent* if one of its items is filed at or below $h$ by a txid that is a cancel's or is in no lock of its group. Mark it *unread* if it is paid and its transaction has a cell that is not own, or an output of an own cell that neither Own nor Out reads.
4. Show the new $S$, label and death height, and ask again which locks the user names. Stopping writes nothing.
5. Test K2. For each named seen version, test that block $h'$ is in $C$ by hash, that $h' \le \mathrm{tip} - 10$, and that $S'$ is credited and unspent.
6. If $S$ is not empty, drop the other sessions of named locks, store the named seen versions as locks, and move all named locks into the group `msg`. Add to that group a lock on $S$ with death height $h + 64$. Its pivot is the first named pivot in $S$, or failing that the first item of $S$.

A session is dropped at $h + 64$, and a shadow's session is never stored. A group is *pruned*, whole, when the tip reaches 128 above its greatest death height. This happens before any other use of the log, and never earlier.

**T0 (lost locks).** After locks are lost, a request may give a height $T_0$, read elsewhere after the loss and at least as high as any tip that a lost host saw. Build and K3 then refuse while $`h < T_0 + 54`$, which means a wait of 64 to 71 blocks, or while $`h < T_0 + 64`$ if a past host may have lied.

**U5 (the user's duty, beside the design's U0 to U4).** At K3, name a lock of every group that tried the same request. Before a new request, read the live locks, seen versions and history. After a refusal or a cancel, a request for that payment may leave a group unnamed only if K3 marks each of its locks dead or spent, and no seen version of it is unnamed. Make no such request once a lock is paid whose label holds that payment, or which is unread and in a group that tried it.

The caller of an unattended host counts as its user, but makes no user's pass and copies no returned pivot. Build warns that a released version ties up its inputs on relays until its death height, and that a cancel renews its group.

## 4. Paying once

Let $A$ and $B$ be ranges with $m > 0$, in branches that sign `sa`, on sighashes $`\mathtt{sh}_A`$ and $`\mathtt{sh}_B`$. A chain *executes both* if it accepts transactions whose sighashes, as validators compute them, are $`\mathtt{sh}_A`$ and $`\mathtt{sh}_B`$, and if the ranges are disjoint when the sighashes are equal.

Suppose that $A$ and $B$ passed honest runs of K3 on valid chains $C_A$ and $C_B$, that $A$'s run wrote a lock, and that all records read have birthdays at or below both anchors $h_A$ and $h_B$. Alternatively, $A$ may be a seen version of another txid that was named in an honest run of K3, either $B$'s or an earlier one. Then $`\mathtt{sh}_A`$ is its sighash when it was read, $C_A$ is that run's chain, and step 5 of that run stands in for $A$'s.

**Lemma (paying once).** Assume collision resistance of $\mathrm{B2}$ and of headers, the consensus rules C0 to C2, C4, N1 and N3, and that no prevout is spent twice. In (a) to (c), let $A$'s lock be on the disk of $B$'s host, or named there.

- (a) If $B$ is not a cancel and names $A$'s lock at its K3, no valid chain executes both. Naming any lock of the group is enough.
- (b) If $B$ does not name the lock, a valid chain executes both only if the lock was shown as live and not met, or $C_B$ accepts $`\mathtt{sh}_A`$ at or below $h_B$.
- (c) Suppose that $A$'s txid is not in $C_B$. If $A$'s lock is dead at $h_B$, or an item of $S_A$ is filed in $C_B$ at a height $u \le h_B$ not below the birthdays of $A$'s records, then no valid chain executes both.
- (d) Suppose that $B$'s host has no lock of $A$. If neither is a cancel and both name one lock that is live at $h_A$ and $h_B$, as two clones of a host might, no valid chain executes both. If $B$ gave a $T_0$ at least the tip of $C_A$, one does only if $C_B$ accepts $`\mathtt{sh}_A`$ at or below $h_B$.

*Proof.* Let $C'$ execute both, at heights $t_A$ and $t_B$, and let $i$ be either of $A$ and $B$. The sighash $`\mathtt{sh}_i`$ fixes the txid, `sa` and the data from which K3 read $S_i$, so a transaction with that sighash files $S_i$. Because of `sa`, the chain $C'$ holds block $h_i$ of $C_i$. Headers commit to the transactions, so $C'$ equals $C_i$ up to $h_i$. By C2, $h_i + 11 \le t_i \le x_i = h_i + 64$.

Validators may prune old nullifiers and rely on proofs about them, but they keep a *window* of recent ones. Rule N3 prunes only nullifiers filed at least 128 blocks ago, by a count made outside the circuit, and N1 searches all that are kept. So a nullifier filed at height $t$ is refused at any later place below height $t + 128$.

*A dead lock.* Suppose that $x_A \le h_B$. Then $t_A \le h_B$, so $C_B$ accepts $`\mathtt{sh}_A`$ at or below $h_B$. This is the conclusion of (b), and contradicts the hypothesis of (c). The pivot of $A$ is filed in $C_B$ at a height in $(h_A, x_A]$, inside any record that credits it. So in (a), K2 refuses and no pass applies. The second claim of (d) is also this case, since $x_A \le T_0 - 10 + 64 \le h_B$.

*A shared item.* Suppose that $y$ lies in both $S_A$ and $S_B$. If the sighashes are equal, the ranges are disjoint. Then a nullifier $y$ appears in two actions of one transaction, against the window, and a prevout $y$ would need both ranges to start at 0. Otherwise there are two transactions, which we number so that $t_1 \le t_2$. If $t_1 \le h_2$, then $y$ is filed in $C_2$ above $h_1$, so the second one's K3 saw it and refused. If not, then $`t_2 - t_1 < 64`$, against the window or the single use of prevouts.

That settles (a) for a live lock, because K2 puts its pivot in $S_B$. It settles the first claim of (d), because both clones spend the common lock's pivot. In (b), a live lock cannot have been met, or it would be named.

*An item filed at $u$.* In the remaining case of (c), the filing lies in $C'$ too. As $A$'s txid is not in $C_B$, we have $`u \le h_B < t_A`$. If $u \le h_A$, then $A$'s K3 would have refused. If $u > h_A$, then $`t_A - u < 64`$, against the window or the single use of prevouts. ∎

### Where witnesses come back

The proof reads no witness because it speaks only of the two approved sighashes. That an honest policy's funds move under no unapproved sighash is spend authority (events I3 and I4 of the specification), which is proved given witnesses. So is the fact that two distinct overlapping ranges on one sighash cannot both take effect (its Lemma T). The single use of prevouts is Lemma (transparent side)(a) in Appendix A.6 of the design, which needs witnesses unless N3 is off and validators keep every nullifier.

### Reach and costs

The exception in U5 rests on part (c), lock by lock, and so on the mark *paid*. That mark is exact if the host has a record under `vk` or a stronger key for the account of $A$'s first output, which is always an own output. For a lock made from a seen version, it needs a record that credits the pivot. A lock that has been pruned would still be dead, unless the tip falls by more than 87 blocks.

A shared account may retry with a different quorum. In a $t$-of-$`n`$ policy with $f'$ leaked members and $2t - n > f'$, any two quorums share an honest member. Given spend authority, parts (a) to (c) then apply at that member's host, if the member uses one host and loses no lock.

If a repeated request names no lock of the first attempt, the host shows that attempt but does not refuse. No rule tests that $T_0$ is high enough, and against a lying host it must reach the $`T^*`$ of the lemma on death height, for the chain that accepts $A$. In (c), the transaction that filed the item may itself be a clone's try at the same payment. The lemma does not cover an empty $S$, the case $m = 0$, requests against U5, other attempts at a seen version's request, or, beyond (d), locks that are lost or on another host. Nor does it cover a silent rollback of the disk, or a pass after one.

The rules can also get in the user's way. A request that names a lock is refused until the group is pruned if the pivot is filed at or below its death height, spent by a transaction that allows no pass, reorganized away, or withheld by a server.

## 5. What the wallet's choices reveal

The privacy game compares the plans that a wallet picks, and does not bound what the picking shows. Locks do affect it. A retry that spends a pivot is linked to the versions that it names. A transparent input that the user types into a request may meet a live lock, and so name its group, which can show in $m$. We therefore bound what the choice depends on, and for how long.

The specification (Section 8) calls the deterministic part of a host's call Sel. It reads the user's request, the public state of the chain (tip, block hashes, anchor, price and branch), the records, any server's answers, the seen versions, the log after pruning, and the session that the request names, if K3 has not dropped it. A request holds the payments and all of the user's options, or else a *loaded* plan that was built elsewhere. Sel outputs a plan, a wait or a refusal for Build, a refusal or a write for K3, the list of pivots for a return, and a stop bit for Prove.

The rules look circular, since naming a lock forces its pivot, which may meet another lock. So let Named be the least set of locks that holds the user's names, is closed under groups, and holds every live lock that meets a typed transparent input, the $S$ of a loaded plan or a *forced* pivot. The pivot of a live lock in Named is forced if it is credited and unspent; if it is not, K2 refuses any plan but a cancel. A named seen version counts as a live lock. These conditions are monotone, so Named exists and is unique.

Sel takes the typed inputs and the forced, free and returned pivots. It then adds the fewest credited, unspent notes that are in the tree at the anchor, worth more than $b(h)$ and not skipped, breaking ties by position, at the least $m$ that fits, with $m \ge 1$ if Named is not empty.

### Conditions on the log

The specification puts five conditions on a log, M1 to M5, which we adapt to locks. M2 asks that the games hold when the adversary picks every plan, and for privacy it is Theorem 5(d) below. The proofs in this section go through the rules of Sections 2 and 3 and list what each one reads. Like SYM and DF below, they are statements about those rules, and an implementation must read nothing more.

**M1 and M5 (how the log acts).** Every call of the host is Sel followed by a core that reads only the keys, chain, plan and randomness, and for Prove the session. The log changes a plan only by skips, by named or returned pivots, by requiring $m \ge 1$ of a plan that names a lock, and by refusals.

*Proof.* The disk holds records, locks and sessions. Locks are written by K3 and pruning, and read by K1, K2, K3 and a return, which are all part of Sel. Build reads no session, and copied pivots, joint agreements and seen versions are in the request or in memory. Prove reads no lock. The log reaches it only when K3 drops its session, which sets the stop bit. Every input that is neither typed nor forced avoids the skipped items, so it meets no live lock outside Named. Hence, on one log and at one anchor, a built plan whose $S$ holds its typed inputs names exactly Named. So does a loaded plan that K2 accepts, and a refused one names a subset, which its return reads. A lock written between Build and K3 is tested at K3. The new lock depends on the log only through which pivots in $S$ are named. ∎

Call a request *fundable* if it is neither loaded nor joint and nothing apart from the log stands in its way. That is, the records have the levels that credit items, the accounts fit one APPROVE in the next block's branch, the payees are payable, the transparent items meet D4, $h$ and $\phi$ are in the ranges of D1, and the typed inputs are credited and unspent. Also, the inputs that Sel picks with nothing named or skipped cover the payments and fee, and fit a layout within the mempool's size limit $2m + n_X \le 128$, where $n_X$ measures the size of the transparent part.

**M3 (an empty disk yields a plan).** With no lock, no seen version and no $T_0$, a fundable request yields a plan.

*Proof.* Nothing is named, forced or skipped, and K2 is vacuous. So Build gives a plan, after a read without gaps and any wait that C2 imposes. K3 passes as long as block $h$ is in $C$, the branch is unchanged, relay admits $h$, and $S$ is credited and unspent. Its notes are in the tree at the anchor, since Sel takes no others, and the plan meets D1 to D4 because the request is fundable. ∎

**M4 (locks expire).** Let $H$ be the greatest tip at a write to a group, or to a group merged into it. From tip $H + 88$ on, the group steers no call whose user neither names one of its locks nor makes a pass. It is gone by tip $H + 182$.

*Proof.* Each of its locks was written with an anchor at most $[H]$, by steps 2 and 5 of K3, so $x \le [H] + 64$. A Build that is not joint has $h = [\mathrm{tip}] \ge x$ as soon as the tip reaches $H + 64$. From tip $H + 88$, a joint Build, K3 or a return is either refused by relay's test, which reads no lock, or has $h \ge [\mathrm{tip}] - 24 \ge x$. A loaded plan is not built again, and meets only K3 and a return. Its `msg` fixes $h$, so it is not the group's name. The locks are thus dead, and neither named nor skipped, and removing them changes no plan, bit or write. The same holds for a seen version, with $H$ the tip when it was read. Pruning comes by $x + 128 \le H + 182$. ∎

The specification's M4 sets the default wallet's figure at 1,334 blocks, and ours is 182. In M4 the tip is the one that the host sees, so a host fed a higher chain prunes early, and the user's own acts can renew a group without limit. On a host whose accounts are all honest, the waits and refusals that the locks cause come to an end once writes to its log and approvals stop, as Proposition L of the specification shows for the default wallet.

**Proposition (waits end).** Let the host's accounts have honest policies, and let no theft (I3) and no hash collision occur. Let $H$ be the greatest tip at a write to a group in its log, or to a group merged into one, and $`h^*`$ the greatest anchor that a device approved for a range with a note of these accounts. Suppose that the tip is at least $H + 182$, and that $h = [\mathrm{tip}]$ is at least $`h^* + 64`$ and at least $T_0 + 64$, if a $T_0$ is given. Then a fundable request that names nothing yields a plan, and this host's K3 passes as in the proof of M3.

*Proof.* By M4 the log is empty, and T0 does not refuse. A seen version that holds the nullifier of a credited note has a range approved on its sighash, which fixes its anchor $h'$. So $`h' \le h^* \le h - 64`$, and it no longer counts as seen. The other seen versions have only prevouts as own inputs. With no lock there is no pivot, so Sel takes a prevout only if the user types it, and then whether or not a seen version holds it. It skips no note. The proof of M3 now applies. ∎

The proposition is about one host. A co-signer's K3 reads a log of its own, which empties in the same way.

### Selection reads no payee

One rule needs care. A pass depends on whether Own and Out can read the outputs of an earlier transaction, and we must check that this tells nothing about whom it paid.

The device's rule D3 types each output $a$ as *own* or *pay*, under the keys of that action's account $`\mathrm{ref}_a`$. An own output gets its note key $k$ from the change key `chg` and from `ad`, a public digest tied to its action. Its address key `pk` commits to the account's owner value `ow`. A payment to the address `adr`, whose first 32 bytes are `pk`, gets $k$ from a KEM seed $\mu_s$, the digest `ad`, a diversifier $d$ and `pk`. It also publishes

```math
\mathtt{out} = \mathtt{adr} \oplus F(\mathtt{ovk};\ \mathtt{out}, \mathtt{ad}, \mathtt{cm}, \mathtt{fs}),
```

where $F$ is the wallet's PRF, its second argument a tag, `ovk` is the outgoing viewing key and `cm` the note commitment. The value `fs` is 0 for a payment kept on record and random otherwise, and the *record bit* says which. Let col be the base theorem's event of a hash collision, extended to two distinct calls of $F$ under this tag that agree on their first 32 bytes.

**Lemma (readings).** Outside col, the following hold.

- (F1) For one `cm`, all openings that D3, In, Own or Out recompute agree on the note $(v, \rho, \mathtt{rcm}, \mathtt{pk})$ and on $k$. Either all are payments and agree on $(\mu_s, \mathtt{ad}, d, \mathtt{pk})$, or all are own and agree on $(\mathtt{chg}, \mathtt{ad})$.
- (F2) Let output $a$ of an accepted or verified version lie in a range approved on its sighash. If D3 typed it own, then Own accepts under the $(\mathtt{chg}, \mathtt{ow})$ of $`\mathrm{ref}_a`$ and under no other, and Out accepts under no key. If D3 typed it pay, then Own accepts under no key, and Out accepts under $\mathtt{ovk}'$ exactly when $\mathtt{fs} = 0$ and $\mathtt{ovk}'$ is the `ovk` of $`\mathrm{ref}_a`$. It then reads the approved address and value.

*Proof.* F1 is proved as Theorem F(b) of [the delivery proofs](../delivery/cell-labeled-kem.md), without its hypothesis DK3. In the standard mode `cm` fixes the expansion of `rcm`, and so `rcm` itself.

For F2, the sighash fixes `ad` and the fields that Own and Out read. It also fixes `sa`, so the amount deducted from the output is 0, or at $a = 0$ the fee, which is the cap and so at most $v$, by D3. Hence Own, for an own output, and Out, for a payment with $\mathtt{fs} = 0$, repeat D3's computation under the keys of $`\mathrm{ref}_a`$ and accept. F1 excludes the other kind, another `chg` and, through `pk`, another `ow`. Finally, let Out accept a payment under $\mathtt{ovk}'$. It reads the address

```math
\mathtt{adr} \oplus F(\mathtt{ovk};\ \mathtt{out}, \mathtt{ad}, \mathtt{cm}, \mathtt{fs}) \oplus F(\mathtt{ovk}';\ \mathtt{out}, \mathtt{ad}, \mathtt{cm}, 0),
```

which by F1 has the same `pk` as `adr`. So the two pads agree on their first 32 bytes, and $(\mathtt{ovk}', 0) = (\mathtt{ovk}, \mathtt{fs})$. ∎

**Lemma NI (what selection reads).** Suppose that all the host's accounts have honest policies, and that neither col nor a theft occurs (event I3, or in the privacy game the events Int and Stop of the base theorem's Lemma U2). Then Sel and what K3 writes, apart from the locks' labels, depend only on:

- the settings, the request and the session that it names, the public state, the notes of the plan's accounts, the log, server answers and public transparent data;
- for seen ranges that a device approved, their own inputs, the accounts of those inputs, and the anchor's height and hash;
- for named groups, in any account, the death heights and the state of the pivots;
- for a pass, the spender's height, its output types and record bits, any lock on its txid, its accounts $`\mathrm{ref}_a`$, the keys held for them, and the records in which its nullifiers are those of held notes or dummies.

Prove's stop bit also depends on the filings of its own nullifiers and on the sessions that K3 drops. No payee in a record, the log or a seen version is read.

*Proof.* The locks' labels and marks go only to the user. The rules read the chain, records and seen versions in four places.

1. The tests on gaps, the branch, C2, hashes, relay, `sa`, $T_0$ and liveness, and the expiry of groups and sessions, read the public state, request, settings, server answers and log.
2. The tests that an item is credited, unspent, in the tree and worth more than $b(h)$, and the order of items, read only the plan's accounts, the typed inputs and the pivots of named locks.
3. A seen version counts by its anchor's height and hash and by its own inputs. As there is no theft, an own nullifier in a verified version lies in an approved range, whose sighash fixes that height and hash. Own transparent inputs are public.
4. A pass reads $x$, whether the pivot is credited, the heights at which it is filed, whether the spender's txid is in a lock, and Own and Out at the spender's own cells. An own cell holds a nullifier that opens under an honest policy. Event I3 covers every such nullifier, those of dummies and of notes worth zero included, so the cell lies in an approved range, ranges being whole cells. By F2, each of its outputs is read exactly when a record covering that height holds the key of $`\mathrm{ref}_a`$, and the output is either own, or a payment with $\mathtt{fs} = 0$ that is read at body level and passes Out's test on the nullifiers.

No rule compares an address, a value paid or a text taken from a record, a seen version or a label. Prove's stop reads the data of item 1, whether its inputs are filed, and whether K3 dropped its session. ∎

The lemma leaves room for a leak across accounts in our rules. A loaded plan that meets a live lock names its whole group, which may hold a dead lock on another account. Whoever supplied the plan can thus test that lock's pivot and, by varying $h$, its death height, at one bit per act of the user.

Item 3 also shows, under the same hypotheses, that an outsider alone cannot renew the skipping of a note. A skip comes from a lock or from a seen version, so it ends at the latest at an anchor height that a user's act or an approval fixed. Transparent inputs lack this protection, since a holder of their key or of signed bytes can show them again.

## 6. Privacy in the standard mode

In [the base theorem's game](cell-privacy-theorem.md), the adversary sends pairs of commands to honest wallets, and must tell whether the challenger runs the left or the right ones. It sees the transparent keys, and may ask for others, but only as they are made. Each field that should look random is a *serial*, named by the inputs that determine it. The challenger runs both commands symbolically, on terms built from serials, and refuses the pair unless they succeed alike, show the same public values and repeat serials in the same pattern. In nine steps, the proof replaces the serials by independent values, and a tenth shows that the two sides are then identical.

The game has two variants. In the *strings* game, the symbolic runs read any data that they are fed, so a pair is refused if a copied nullifier makes its sides differ. In the *ledger* game, invalid data is dropped, an approval also sends its sighash, and the symbolic runs ignore an action with a hidden account's nullifier unless it is *in place*: in the cell that the challenger built for it, under a sighash so sent. The adversary is then free to probe wallets with copied nullifiers, and the bound pays for the probability that it makes a copy valid.

The base proof uses BLAKE3's compression function as a PRF with secrets in the message block, in what we call the *keyed-data mode*. [The standard mode](../systems/cell-standard-blake3-mode.md) hides notes, nullifiers and links with a commitment instead. To commit to 32 bytes, it adds to them a public linear function of a 96-byte mask, and hashes the sum with the mask. Lemma C there shows that, for any fixed hash function and most linear maps, the result under a uniform mask is close to a fixed distribution, whatever the 32 bytes are. Each of the circuit's secrets $x$ (the note's `rcm`, the address's `bl`, the nullifier key `nk` and a link's salt) is expanded outside the circuit into a key and a mask, written $\mathrm{Ex}(x)$. The fixed distributions need not be uniform, so their largest mass $\mu$ replaces $2^{-256}$ wherever a commitment must be unguessable.

### The game and what it leaks

The game's command Log now runs K3. A command also carries $T_0$, the user's names, passes and declines, and any returned pivots. A named seen version is either the adversary's string or one that the challenger sent. Sharing a plan sends no request id or Y3 bit. A refusal may return pivots, but to the adversary only if it has the full viewing keys of the plan's accounts. Whether an action is in place is judged with the `sa` of the chain on which it is read. Only K3 and pruning write the log, so in the base theorem's Lemma ML, which removes stored records from the game, the adversary names steps and the challenger drops their groups.

The *leakage* is what the two sides must agree on. It loses request ids, the bits of the old retry rules, the deadline, the cap and, at $m > 0$, the expiry height. It gains block $h$, whether K3 succeeds, a peer's view of the anchor's height and hash, dropped sessions, and returned pivots and refusals, which can depend on the pivots and death heights of other accounts. A retry has fresh dummy inputs, so a repeated nullifier marks a real one, and the distance $t - h$ shows how long a payment took.

The base theorem's Lemma L+ translates patterns of serials into leakage, in the ledger game with only addresses shown. It holds here too, again supposing that the sides agree on three items: the seed and index of the wallet's own transparent items, its read level and mempool setting, and the anchor of a shadow that proves who paid. The patterns then agree exactly when the sides agree on the rest of the leakage, on Tell (the command that reveals a predicate of a host's result), and on which salts $s$, links and proofs repeat. Two runs of Prove give the same salt, link or proof only if the randomness supplied to them repeats, and in that case these values can show whether the quorum changed.

The assumption SYM says that hosts and devices branch only on five kinds of test, Z1 to Z5, which the challenger can answer symbolically. We class the new rules' tests as follows.

| Kind | Tests in the new rules |
|-|-|
| Z1: trial decryption | Credited; read by Own or Out |
| Z2 and Z5: a value occurs; a proof verifies | Unspent; seen; Prove's stop; a spender's txid and own cells |
| Z3: two terms are equal | Sets that meet; groups; a spender's txid is a lock's; a lock's sessions |
| Z4: tests on plaintext and public data | Live; filing height; cancel; fit; pruning and session expiry; `sa`; $T_0$; relay's test; $m \ge 1$; whether to return; the order of items |

Items are ordered by their place on the chain, so no rule orders serials. Transparent identifiers are shown to the adversary. The locks' labels and marks reach it only through Tell.

The assumption DF is the counterpart for data flow. It says that every value sent is described by its term, with serials named as in the base theorem (Table 1, as amended in Appendix C of the standard mode and below). Also, under its Rule X on which keys reveal others, a hidden value is read only where the proof says. Both SYM and DF are read off the written rules, and an omission in either could let a pair of commands win the game outright.

### The bound

The adversary makes $T_1$ queries before the wallets stop and $T$ in all, and the challenger makes $l$. The base theorem's limits apply, among them $n$ each of cells, builds, proving attempts and addresses, and $U$ accounts. Hashes that no circuit computes are random oracles, and BLAKE3 is a concrete function. Section 4 of [the standard mode](../systems/cell-standard-blake3-mode.md) states the theorem for the default wallet and explains each term. The bound for our wallet is the same.

**Theorem 5 (privacy with signed anchors).** Consider a classical adversary against the signed-anchor wallet in the standard mode. Assume SYM and DF for the new rules, the other hypotheses of the base theorem, and that wallet proofs have a *shape* (the proof parameters) for which Section 4 of the standard mode gives witness indistinguishability. With the terms defined there, let

```math
\delta = K(5n) + \mathrm{col} + e_{\mathrm{coin}} + d_W + e_{\mathrm{DK}} + K'(2n) + \mathrm{circ} + e_P + e_C + K(n) + g + \mathrm{enr}.
```

The parts keep the letters that they have in the base theorem.

- (a) In the strings game, the advantage is at most $2(\mathrm{col} + \delta)$.
- (b) In the ledger game, the bound gains col and the probability of theft (I3) from the accounts whose full viewing keys are hidden, by an adversary that makes $T_1$ queries and also does the work of the hosts and provers.
- (d) The same holds when the adversary supplies every plan, with inputs among the credited notes in the tree at the anchor.

*Proof.* Appendix C of the standard mode carries the base proof to that mode. We follow it, and give what the new rules change.

*Names.* Table 1 loses the request id. Seen versions have no id, so the base theorem's exception for those ids does not arise. A sighash sent before its cells is named by the data under the txid and by `sa`. That digest, the anchor byte, the deadline and the cap are open functions of $m$, the transparent items, `lo` and the chain.

*Lemmas.* In Lemma ML the log is written only by K3, in one step, and by pruning, which is a function of the log and the tip. So replaying the steps whose groups survive gives the same log. Lemmas Hr and He say that the hash inputs behind Build's and Prove's randomness fix what those calls produce. The intent $V$ holds the hash of block $h$, the deadline (so the anchor byte) and the cap, and locks act on a plan only through its inputs and $m$, by M1 and M5. So $V$ still fixes Build's bytes. The digest `sa` is not among them, and Prove's and the device's randomness take it in through the sighash. Lemmas U1, Gam and VK read no rule that has changed.

*Steps 1 and 2.* The new rules have no key of their own. K3 repeats the device's calls, and the tests *credited* and *read by Own or Out* are the scan's trials. So step 1 closes the same inputs, and step 2 answers the same trials from lists. A lock holds nullifiers, prevouts, a txid and a `msg`, which only tests of kinds Z2 and Z3 read. Two distinct terms among them have equal values only in col, or in the events that step 9 pays for.

*Steps 3 to 10.* A host proves when its session is there and tests of kinds Z2, Z4 and Z5 pass. The witness is then valid, since the deadline $h + 64$ and the cap meet the circuit's rule A1. In step 8, `sa` and the anchor byte are open arguments of the closed calls. Nothing else in these steps reads the log, the anchor or the scope.

*Parts (b) and (d).* The digest `sa` of the chain on which data is read is open, so the two symbolic runs still agree on whether an action is in place. An approval is on the sighash that a verifier computes from its own chain. So if valid data shows a closed account's nullifier with another anchor or fee, its sighash has no approval, and Lemma U2 holds as before. Part (d) uses Lemma Hr and that the inputs are credited notes in the tree at the anchor. ∎

None of these changes depends on the hash mode, so, given SYM and DF for the new rules, the base theorem's own bound for classical attackers holds for this wallet in the keyed-data mode. Part (c) of the base theorem, for an observer who sees only the final chain, is a sketch there and carries over as one. The theorem is classical. For quantum queries, Lemma CK in C.6 of [the sealed-cell design](../systems/sealed-cell-design.md) gives the form of step 6 for such commitments, with twice the count in the leading term of $K'$ and with $2e_C$ in place of a PRF term under a root.

### Figures

To put numbers on the bound we use the model M sketched in Section 7 of the base theorem, in which BLAKE3's compression function is also a random oracle and proofs are ideal. We take $\mu = 2^{-256}$ and that section's counts, among them $n = 2^{40}$ and $U = 2^{30}$. The term $e_P$ of step 7 is counted as $K(2n) + K(U)$, and we estimate $`e_{\mathrm{coin}}`$ by its value in the keyed-data mode with a fresh seed for every proving attempt, which grows like $K(n)$. The leading part of $K(k)$ is $`(T + T_1)\,k\,2^{-256}`$, so the hash terms that face all $T$ queries add about $`22\,nT\,2^{-256}`$ to the bound. Against quantum queries of depth $D$, each $K(k)$ leads with $`2\sqrt{DTk\,2^{-256}}`$ instead.

The table gives $\log_2$ of the number of queries at which the bound reaches 1, or 1/2 in the last two rows, [computed](../../code/zero-knowledge/cell-privacy-standard-mode/bits.py) and rounded down. Each entry is classical / quantum. The quantum figures for this mode are estimates, which give each $K$ its quantum form and, as model M does in the base theorem, have no term circ.

| Terms | Here | Base theorem |
|-|-|-|
| Hash terms that face all $T$ queries | 211.5 / 103.1 | 211.4 / 103.1 |
| Collisions while wallets run, part (a) | 127.5 / 84.1 | 127.5 / 84.1 |
| With theft while wallets run, part (b) | 121.8 / 62.3 | 125.5 / 62.3 |
| The same, charging long inputs by blocks | 125.2 / 62.3 | |

The first quantum figure falls to 99.1 at $n = 2^{48}$, and rises to 144.3 or 166.3 if the depth is limited to $2^{62}$ or $2^{40}$. With the doubled count of Lemma CK it is 103.0. The term enr keeps its values in the base theorem, from 123.0 down to 97 classical bits as the number of shared accounts per seed grows.

The last two rows add five collision terms to the bound on spend authority through twelve levels, which is Theorem E of the standard mode. They also make the assumptions on recursive proofs in Section 7 below. Some hash inputs of this mode hold hundreds of digests. The third row counts such an input as one query, and the fourth charges it by its 64-byte blocks, which asks more of the random-oracle heuristic (Section 5, item 1, there).

Some terms do not depend on the adversary's work. Those of the base theorem remain, among them $2^{-46}$ for a repeated diversifier. This mode's new one is far smaller: $e_C$ adds $2^{-107.5}$ to the bound, and as much again where circ applies. That figure is an average over the linear map. By Lemma C, each of the five kinds of commitment has its divergence at most $2^{40}$ times the bound on its mean, for all but a fraction $2^{-40}$ of the maps, and a distance grows as the square root of the divergence. So for the one map fixed at genesis the figure is $2^{-87.5}$, unless that map is among a fraction $5 \cdot 2^{-40} = 2^{-37.7}$ of bad ones. If the prover keeps its seed after an abort, as the specification's does, our estimate of $`e_{\mathrm{coin}}`$ also pays for the probability of any abort. In the keyed-data mode that adds $2^{-23}$ (Section 1 of [the analysis of the cell's proof](../recursion/cell-leaf-extraction.md)).

The table leaves out the KEM's terms, which include Module-LWE and its failure rate. The first row also credits BLAKE3 with far more than its stated 128-bit target. At that target the PRF terms give 82 classical bits, for the work of the attacker and the challenger together (Section 5, item 10, of [the standard mode](../systems/cell-standard-blake3-mode.md); item 8 treats $\mu$).

## 7. Through the recursive proofs

The lemma on death height takes witnesses as given, but a validator sees cell proofs only through a *tower*, a fixed stack of recursive proofs. [The transfer theorem](../systems/cell-transfer-bounds.md) carries such results through the tower, assuming correct circuits and the random-oracle heuristic at each level, for proof shapes whose round errors it bounds. Theorem E of the standard mode is its form for that mode, given distinct hash keys for each shape and level, shapes that keep to that mode's layout and limits (its condition KD), round errors of at most $2^{-132}$ (its condition RBR) and, for spend authority, the hypotheses of its Theorem S on the signature. It applies here with small changes. Its reductions keep a chain's headers, with their commitments to proofs and maps left opaque, and so fix `sa`. Devices still make no hash call under a proof's tags. Its event COL includes CR3, a collision in the hashes outside the circuits, which now also covers `sa`, the headers, the list of txids, the scan digest `cs` and the core digest, which holds the nullifiers. Validators check all of these outside the circuit, along with the anchor's context `ctx`, the deduction of the fee, rule C2, the search of the window in N1 and the count of blocks in N3.

**Sketch Bd (death height on the tower).** Consider the event that a theft (I3) occurs, or that the approvals covering a transaction have a height, block hash or fee other than the chain's. Under the transfer theorem's hypotheses for spend authority, it is bounded as I3 is, with the enlarged CR3, by extracting the transaction's $m$ cells. This leaves out transparent keys and the lemma's bounds on $t$ by $`T^*`$ and by the host's tip.

Paying once has no witness to extract, so it needs no assumption about the tower, beyond any that the single use of prevouts brings in.

**Lemma P (paying once on the tower).** Given the single use of prevouts, the lemma on paying once holds, with the same conditions, on a tower of any height, outside the event COL with the enlarged CR3.

*Proof.* Run the hosts inside the adversary, so that their hash calls count among its classical ones. Outside COL, the accepting chain holds blocks $h_A$ and $h_B$ of the two hosts' chains, and files the nullifiers that their runs of K3 read. The rest of the proof in Section 4 uses only C2, the window of N1 and N3, and the single use of prevouts. Validators check the first two outside the circuit, so the proof applies unchanged. ∎

With ideal hashes, the bound on COL [reaches 1](../../code/systems/cell-transfer-bounds/readings.out) at $2^{128.4}$ classical or $2^{84.5}$ quantum queries. This counts up to $2^{83}$ calls for mining, since the enlarged CR3 compares headers (Section 4 of the transfer theorem's page). For Bd [the figures](../../code/systems/cell-standard-blake3-mode/figures.out) are those of spend authority through twelve levels, $2^{122.3}$ and $2^{62.8}$, or $2^{125.8}$ classical queries when long inputs are charged by blocks. Both quantum figures are for the transfer theorem's restricted class of attackers.
