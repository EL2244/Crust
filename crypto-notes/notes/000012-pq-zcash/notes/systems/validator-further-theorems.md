# Beyond safety: spending, hiding and upgrades on a validator in Lean

This page continues [our validator in Lean](lean-validator-trust.md), a program $V$ that checks the blocks of our prototype of [the logged design](logged-design.md), a hash-based shielded ledger, in its first stage. The *safety theorem* there bounds the probability that $V$ accepts inflation, a double spend, an altered payment or theft. But a ledger must do more than refuse bad payments. An owner should still be able to spend after an attacker has written the whole chain, the proofs should not give away their witnesses, and safety should survive an upgrade.

Lean settles a precise part of each. An owner can build a next block that makes their payment, if the chain's rules leave room for it. A transparent (public) coin moves only with a signature or its owner's approval. A wallet's proof can be simulated from its statement and the values that it passes to the block's proof. And for an extended validator, safety carries over to a node that prunes its state, undoes blocks and loads new rules as it goes.

All four results are reductions, for classical attackers and a random oracle, and do not model time. None of them forces the code to accept any chain at all, so beside each we say what [tests](../../code/systems/validator-further-theorems/) show.

## The setting

We keep the safety theorem's game, limits and notation. $H$ is the hash behind commitments and nullifiers, and $G$ is the random oracle, which is queried at most $T$ times. The attacker writes the *genesis record* of parameters, after trying at most $M$ of them. It also writes the *circuit files*, which hold the constraints and rules of each *branch*, the stretch of chain between two upgrades. $V$ tests those files with randomness drawn after they are fixed. There are $U$ honest keys, each on a signing *device*. They are uniform, never revealed, and made after the attacker has fixed the matrix with which devices commit to their keys. An account needs *approvals* from $t$ of its keys to spend.

A payment is a list of *actions*, each with one input and one output. A *wallet proof* covers two actions, an approval is itself a small proof, and a *block proof* vouches for both kinds.

We write $\mathsf{Thf}$ for theft and $\mathsf{Broken}$ for the other three failures. Their bounds add small explicit terms to the probability that rewinding the attacker finds a collision on 255 or on 480 bits of $H$. The bound on theft also has a term $MU/2^{119}$, and a sum $\Delta$ of pseudorandomness advantages against $H$ and AES. Figures in bits need the hypothesis `Priced`, that collisions cost what they would for a random function, with $T$ also bounding everyone's work. The size of $\Delta$ is an assumption about $H$ and AES.

## An owner can build the next block

An attacker who cannot steal a note might still freeze it, by steering the chain into a state where $V$ accepts no payment. Under badly chosen rules, this happens to our validator. A *mint*, which pays a miner's reward into the shielded pool, becomes a note only after a delay. If a branch caps the new notes per block too tightly, one block can list so many mints that no block fits under the cap when they fall due. [A test chain](../../code/systems/logged-design-premises/) with such a cap halts for good. We also made circuit files that pass $V$'s tests and yet allow no payment, or no withdrawal to a transparent coin.

So the theorem needs a hypothesis on the rules. We wrote a *builder* in Lean, which makes a payment's wallet proofs, collects its approvals and proves the block. It comes with a test of the files, `lim`, which $V$ does not run. If the files pass, `lim` reports the branch's *limits*. These are its fee per byte, the number $K$ of *epochs* (fixed runs of blocks) that its proofs can cover, and the actions and bytes that a lone payment may have after any chain.

Call a payment inside the shielded pool *admissible* if it is well formed and within these limits. Chiefly, it has an even number of actions, at least $2t$, and pays its outputs and fee from distinct notes of one account. Its *anchor*, the state that it is proved against, holds those notes, has not expired and sees at most $K$ closed epochs. The next block, with the delay of mints added, lies below height $2^{25}$ and epoch 1,023.

**Theorem 1 (`thaws`).** Let an attacker choose a genesis record, circuit files, a chain, a payment with its notes' openings, and $t$ keys of the paying account. Run the builder on the whole chain and the values of $G$ that $V$ reads there, with one fresh approval from each key. Say that it *fails* if it does not produce a block that $V$ accepts and that makes the payment, although

1. $V$ accepts the chain, the files pass `lim` and the payment is admissible;
2. no epoch has recorded a nullifier of the notes, and the pool's public balance covers their value.

Then

```math
\Pr[\text{the builder fails}]\le\frac{T+2^{47}+1}{2^{200}}+\frac{1}{2^{113}}+\varepsilon,
```

where $\varepsilon$ is the probability of a collision on 255 bits of $H$ among the strings of the chain, the notes and the builder. The same holds with no payment, for an empty block below height $2^{25}$.

The builder's own queries account for the $2^{47}$. Our provers *grind* for their Fiat–Shamir challenges, trying nonces until the oracle's answer is acceptable. The first term pays for running out of nonces, and the second for bad files passing the test. No theorem gives $\varepsilon$ a value, and `Priced` does not cover it. Under a hypothesis of the same form, with $T+2^{47}$ as the work, it would be bounded by $(T+2^{47})/2^{127}$. That is the largest of the three terms, at least $2^{-80}$, and $2^{-12.8}$ at $T=2^{114.2}$. [A script](../../code/systems/validator-further-theorems/bits.py) computes these values, and those after Theorems 4 and 5.

Condition 2 seems to leave the attacker two easy ways to freeze a note: publish its nullifier, or drain the pool. But the first is theft and the second is inflation, and the safety theorem bounds both.

**Corollary 2 (`frees`).** Let the chain come from the safety theorem's game, in which the attacker opens the payment's notes and their account. In place of condition 2, suppose that any transaction that shows one of their nullifiers was approved by fewer than $t$ keys, counting every key outside the honest $U$ as approving. Then the bound of Theorem 1 holds with $\Pr[\mathsf{Thf}\text{ or }\mathsf{Broken}]$ added.

The payment and the $t$ keys are named once the game has ended, by a program that may read the honest secrets and whose queries count in $T$. The builder's approvals come after the game, so they do not count as approving.

The whole guarantee is no stronger than the safety theorem, $\Delta$ included. It treats a note as spent once it appears under a txid that $t$ keys approved, even if they meant to spend other notes. Whether that can be narrowed to the notes that they approved is open. That an unspent note within the limits has an admissible payment, if it can pay the fee, is proved for the extended validator below.

Neither result says that funds stay spendable. They concern one payment, alone in the next block, and leave out miners, races, approvals made earlier, and moves to or from transparent coins. And a payment near the end of the $K$ epochs can make notes that no usable anchor holds, as we saw in [a test](../../code/systems/validator-further-theorems/node_cases.out).

The builder is not the prototype's wallet, and the hiding theorem below does not cover it. It reads more from a device than the prototype's device sends, and the device's own checks are not modeled. But it does run. For four of the wallet's payments, of up to four actions on short chains, it [made blocks](../../code/systems/validator-further-theorems/builder.out) that the prototype's two validators accept, though each took minutes, longer than the time between blocks. On 8 of the 11 distinct branches of our test chains, `lim` [allows](../../code/systems/validator-further-theorems/limits.out) 256 actions, and the other three have deliberately low caps. A test that refused all files would satisfy both results (`lim_none`).

## A transparent coin moves only by its owner's routes

The safety theorem counts transparent coins only in total, so it does not say who may move one. A transparent address is a hash of two halves, one for each *route* by which the coin can be spent. One half commits to an SLH-DSA key, and the other to a shielded account, whose devices approve as usual. Either half may be marked unused.

Say that the attacker *grabs* a coin if it opens the coin's address, and $V$ accepts a chain that spends the coin by neither route. That is, the chain has no signature on the txid that passes $V$'s SLH-DSA check under that key, and fewer than $t$ of the account's keys approved the txid, counted as in Corollary 2.

**Theorem 3 (`owned`).** In every chain that $V$ accepts, a payment's transparent outputs are worth its transparent inputs plus the net amount that it withdraws from the shielded pool. In the safety theorem's game, the probability of a grab satisfies its bound on theft, with $\Delta$ measured on grabs, and with collisions sought also among the strings that open addresses. The terms of this $\Delta$ are advantages in the same four games on $H$ and AES as for theft (`grab_games`).

For the signing route, this says only that $V$ ran its check. The parameter set is SLH-DSA-SHA2-128f, of NIST category 1, and the signed message is the txid followed by a hash that covers the key. The check is the verification of FIPS 205 as [note 000014](../../../000014-standards/) defines it. It matched OpenSSL on 800 test cases, 200 of them valid. Lean does not prove it secure. No signer is modeled, and the signing key alone takes the coin. A bound for honest signers needs a further term for forgeries. [Proposition S6.7](logged-ledger-theorems-pruning.md#a-transparent-pool) adds one on paper, a forger's advantage times the number of keys, for at most $2^{64}$ signatures per key. [Barbosa et al.](https://eprint.iacr.org/2024/910) check a security bound for SPHINCS+, the scheme behind SLH-DSA, in EasyCrypt.

A txid does not list a payment's change, fee or nullifiers, so a grab does not see them. That matters for a deposit into the shielded pool, where the change can hold nearly all of the value. But the txid does list one 32-byte hash for each wallet proof, which commits to the payment's *plan*: the owner and amount of the change before the fee, a cap on the fee, and the notes spent. The safety theorem's event of an altered payment includes a transaction that departs from an opening of its txid or of these hashes, and it does not mention approvals. So on either route, except with probability $\Pr[\mathsf{Broken}]$, a transaction mined under a txid that is opened, with all these hashes, pays its change to the plan's owner, with a fee of at most the cap. Among the notes that are opened, it spends exactly those of the plan. This protects an owner who checked the plan behind the txid before signing or approving it, and those checks are not modeled.

The theorem would also hold of a validator that closed both routes, and it ignores the maturity of coins. Three test chains show no grab, and show one if we strike out an approval, change a payee or corrupt a signature.

## The proofs can be simulated

A wallet proof commits to an encoded table in a Merkle tree and opens 40 of its columns, so the prover mixes random *masks* into the table. We wrote this prover in Lean, with a simulator and a block prover. The simulator gets no witness, only the statement and the *ports*, the 1,808 bytes that a wallet proof shares with the block proof, off chain.

The attacker makes up to $Q$ requests for wallet proofs or approvals, on circuit files and witnesses of its choice. A request is for one approval, or for a batch of up to eight wallet proofs of one payment, which share their challenges. It is answered with true randomness, provided that it is well formed, its witnesses are valid and the files pass a test `ok`, which checks among other things that the constraints leave the masks free. The provers' queries count in $T$, at [about $2^{24}$](../../lean/systems/validator-further-theorems/Hiding/HidingStatement.lean) on average for a batch. The argument moves through five *modes*, each building on the last.

| Mode | What changes in a wallet proof |
|-|-|
| 0 | Nothing: this is the real prover, which gives up on a round after two unusable challenges or a fixed number of nonces |
| 1 | The challenges are drawn in advance and programmed into $G$ |
| 2 | The salted hashes of unopened columns become random strings |
| 3 | The simulator replaces the prover |
| 4 | The simulator answers even when the witness is invalid |

The heart of it is the step from 2 to 3. With the challenges fixed, and outside a rare set of them, Lean gives a bijection of the prover's randomness that turns its messages and opened columns into the simulator's. The step from 1 to 2 needs $H$ to look random behind a secret salt, and its cost stays in the bound.

The modes follow the route of [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116) (Section 3.2 and Lemma 7.5), whose leaves are commitments and whose simulator programs the oracle. There the oracle also hashes the leaves, while our $H$ is a fixed function. [Almeida et al.](https://eprint.iacr.org/2021/1149) and [Sidorenco, Oechsner and Spitters](https://eprint.iacr.org/2021/437) check zero knowledge in EasyCrypt for interactive MPC-in-the-head protocols, the latter for honest verifiers. Both leave the Fiat–Shamir transformation to future work.

The block prover takes its work from a separate program, `owed`. This calls a block *ready*, and lists the statements to be proved, if the block passes $V$'s tests other than those of its proofs. It counts each block proof at its longest, 172 kB, and checks that the statements assigned to it fit.

**Theorem 4 (`hidden`).** In mode $n$, let $p_n$ be the probability that the attacker outputs 1. Let $\sigma_n$ be the probability that a query to $G$ contains a digest made under a random key that the prover never shows, and $\kappa_n$ that two of the strings whose digests the provers send to $G$, or that are planted as in part 3, collide on 480 bits. Put

```math
\delta_n=\frac{(T+1)^2}{2^{250}}+\frac{Q}{2^{200}}+2\sigma_n+\kappa_n.
```

1. Simulated proofs look real: $\lvert p_0-p_3\rvert\le\lvert p_1-p_2\rvert+\delta_1$.
2. All the proofs pass their checks, except with probability $\delta_1$ in mode 0 and $\delta_4$ in mode 4.
3. In mode 4, let the attacker *plant* values, which are hashes under a tag that none of the ledger's relations uses. The probability that $V$ accepts a planted nullifier or commitment, in a transaction that never went to the simulator, has a bound of the same form as $\Pr[\mathsf{Broken}]$, with its term $32(T+1)^2/2^{256}$ doubled.
4. Suppose that a block is ready, and that its wallet proofs and approvals pass on the listed statements. If $2^{54}$ of the $T$ queries remain, the block prover completes it to a block that $V$ accepts, except with probability $T/2^{128}+T^2/2^{250}+2^{-110}$.

Part 3 is a form of simulation soundness. A privacy proof replaces honest nullifiers and commitments by planted ones, and must know that the attacker cannot copy them into a payment of its own. The form concerns statements, not proofs. A request names all of a transaction's fields other than proofs and signatures, among them the anchor and the fee. The transaction went to the simulator once such a request for any of its wallet proofs was answered. So nothing excludes new or altered proofs for such a transaction. The simulation extractability of [Dao and Grubbs](https://eprint.iacr.org/2023/494) (Definition 3.1) denies those to a prover without the witness.

Lean gives no figure in bits for part 3. If `Priced` holds for its terms in mode 4, we compute 0.48 at $T=2^{120.2}$, so 120 bits stand. The first term of $\delta_n$ reaches 1/2 at $T=2^{124.5}$. The bound of part 4 does so near $T=2^{124.4}$, and is never below $2^{-74}$.

A companion theorem, `hide_games`, writes the two pseudorandomness terms as advantages against $H$ behind fresh 32-byte keys. The difference $\lvert p_1-p_2\rvert$ is at most a sum of $Q$ advantages, one for the salted leaves of each request. And $\sigma_n$ is at most two advantages plus $(2^{29}+1)QT/2^{480}$. This theorem belongs with Theorem 4, since part 1 alone would also hold if the first modes were defined to reuse a salt, by making $\lvert p_1-p_2\rvert$ large.

The size of these terms is an assumption about $H$. Suppose that guessing a key is the best attack on these games, and that $T$ also bounds all hashing with $H$, the provers' included. A prover hashes each salt, so there are at most $T$ salts, and $\lvert p_1-p_2\rvert+2\sigma_n$ is at most about $T^2/2^{256}$. That is a 64th of the first term of $\delta_n$, and $2^{-27.6}$ at $T=2^{114.2}$.

The theorem does not say that payments are private. The ports include an encrypted witness, under a key that only the prover holds (the design's condition 6), and nothing here says that they hide it. Even a zero key is allowed. Since the ports determine the witness, a simulator with unlimited time could search for it and run the real prover. So the theorem has content only for a named simulator that does no such search. Ours, `simB`, runs the prover's own formulas on a table of masks, with two words set from the statement, the ports and the challenges. It reads the ports through a single field element, an affine function of them (`sim_ports`). Its code hashes nothing but the empty Merkle subtrees. This is not a theorem: we read it from [a scan](../../lean/systems/validator-further-theorems/CodeScan/SimulatorScan.lean), which lists the definitions that the code reaches and that name a hash. The prototype also uses seeded randomness, a further step that no bound here covers, and none of its programs tests the masks.

Part V of [the privacy game's proofs](../zero-knowledge/privacy-game-proofs.md) sketches the rest of a privacy proof, for a somewhat altered scheme. The Lean theorem `joins` supplies its three lemmas. They are facts about code, with no game or probability. They hold for any total function $G$ and any chain that $V$ accepts, if the rules pass a test of sizes that $V$ does not run.

- **L1.** Let a transaction's anchor be on the chain and within the $K$ epochs of a proof type, and let the files pass `ok`. Then the statements that $V$ derives from it are well formed for the prover, and the chain supplies the Merkle paths that their witnesses need.
- **L2.** Replacing a block's nullifiers, change commitments and proof digests by others of the same length keeps it ready, if its header is redone and its nullifiers stay fresh.
- **L3.** The statements that `owed` lists are $V$'s own. Theorem 4 alone would let it list statements that no proof passes, and then even a block prover that did nothing would satisfy part 4.

The sketch, with the ordering and building of its blocks, is argued on paper. It has two more assumptions. L0 says chiefly that an honest wallet's witnesses are valid, as they were for all [24 real wallet proofs](../../code/systems/validator-further-theorems/relation.out) that we tried, and L4 bounds running time.

On our reading, a prover whose tests refused all files, together with an `owed` that found no block ready, would satisfy `hidden` and `joins`. Lean checks one step of this, that all modes are then the same game (`ok_false`). In tests, our prover reproduces the prototype's wallet proofs byte for byte, given its randomness. The block prover [does the same](../../code/systems/validator-further-theorems/closer.out) for block proofs of up to five wallet proofs, of the thousand or so that one may cover. A simulated proof passes the prototype's check with the programmed oracle, and fails with the real one.

## Three corollaries of the safety theorem

- **One bound for both failures (`both`).** If `Priced` holds for both reductions, $U\le2^{100}$ and $T\le2^{114.2}$, then $\Pr[\mathsf{Thf}\text{ or }\mathsf{Broken}]\le1/2+\Delta+MU/2^{119}$. This bounds the added term in Corollary 2, and is vacuous once $MU\ge2^{118}$. It also covers theft as [the design's written proof](logged-ledger-theorems.md) defines it, if the attacker fully opens every payment that was approved.
- **A block prover in code (`takesBy`).** The safety theorem's clause `Takes`, on one acceptable payment, only shows that a block prover exists. Under that clause's conditions, and given one more test of the files, for all but $2^{-110}$ of $V$'s randomness, a program gets the payment accepted, within $2^{46}$ queries, with probability at least 3/4 minus that of a collision. The program calls the builder's block prover. No test runs it with the clause's payer, which sends a blinding key that the prototype's reference device refuses.
- **A validator that sees the whole oracle (`onAll`).** In the safety game, $V$ sees $G$ only where others have queried it. If $G$ is one random function on 128-byte inputs, which $V$ queries at most $n$ times, both bounds hold for attackers whose every query is one such call. They hold with $T+n$ in place of $T$, and with the terms for collisions and $\Delta$ taken in the game where the attacker also makes $V$'s queries. The number $n$ is a parameter. Like the safety theorem's clause `Calls`, the result covers these two bounds only. Theorems 1, 3 and 4 stay with the game's oracle, in which one query can return up to 512 blocks of 64 bytes.

The theorem `all`, in [the Lean folder](../../lean/systems/validator-further-theorems/), states the safety theorem, Theorems 1, 3 and 4, `joins` and the four corollaries together, about the one validator $V$.

## Records loaded later, undo and caps

$V$ is given every branch at the start and replays the whole chain. A real node learns of upgrades later, follows reorganizations and prunes its state. So we wrote an extended validator $V^+$, and a pruned node that follows it. A *record* is a branch's rules and circuit files, and its *name* is their digest. Records are data for one fixed program. They may change circuits, $K$, fees, block caps and the subsidy, but not the chain's timing or the proof system.

Whoever writes a record has real power, and $V^+$ adds rules to limit it.

| Rule | Cost or limit |
|-|-|
| The genesis record may cap total issuance, the subsidy per block and the fee per byte | Each cut in the subsidy is a branch, and can be dropped until it is announced |
| A payment of 32 actions and $2^{16}$ bytes must always fit in a block | Smaller block caps do not load |
| $K$ never falls from one branch to the next, and no mint or deposit may make a note beyond it | Mints and deposits pause near the end of $K$. Payments inside the pool can still make such notes |
| Each load tests all files on fresh randomness, including their masks and the encrypted witness | [19 to 41 seconds](../../code/systems/validator-further-theorems/load_times.out) per branch, with the processor's field product |
| If the genesis record sets a *notice*, each block announces what starts that many blocks later. That is a branch's name, nothing, or a *stop*, from which $V^+$ accepts no block | One byte per block, or 33 for a branch. A node stalls at the announcing block unless it has already loaded the record |

The node has three *moves*. It can undo some blocks and add others, going at most $d$ blocks below the greatest height that it has reached. It can *load* new records and a new stop, in place of those not yet announced. Or it can *start* afresh from any genesis record.

The difficulty is one of order. The safety game has the attacker fix all files before it sees the randomness that tests them, while here it picks new files after watching earlier tests. But that randomness serves only to test files. Call files *firm* if no verdict of $V^+$ on them depends on it. While the files are firm, the node's whole history can be replaced by one replay of its last chain, under new randomness, and we are back in the old game.

**Theorem 5 (`loaded`).** $V^+$ satisfies the safety theorem's bounds. Let an attacker drive the node, with at most $L$ attempts to load or start, each tested on true randomness drawn after it is chosen, and let the node's last files name the matrix that the attacker fixed before the keys were made.

1. The probability of $\mathsf{Broken}$, or of $\mathsf{Thf}$, on the node's last chain is at most $L/2^{109}$ more than when $V^+$ replays the last records and chain.
2. Except with probability $L/2^{109}$, the transparent coins, the pool's public balance and the delayed mints on that chain are together within the cap, if any, of the genesis record last started.
3. Files that are not firm pass with probability at most $2^{-109}$. As long as its files have been firm, the node accepts a move exactly when the move is allowed and $V^+$ accepts the resulting chain from the start.

The replay in part 1 is an average over the randomness of the loads. So the figures of [the safety theorem](lean-validator-trust.md), 120 bits for $\mathsf{Broken}$ and 114 for $\mathsf{Thf}$, reach the node, with $L/2^{109}$ added to the probabilities, if `Priced` holds for the averages of its terms. The sum $\Delta$ enters as an average too (`node_broken_mean`, `node_thf_mean`).

Nothing ties $L$ to $T$. The added term is $2^{-79}$ for $2^{30}$ attempts and reaches 1/2 at $L=2^{108}$, so the two figures need $L$ well below that.

We argue the case of several nodes on paper. Let $L$ count the attempts at all of them, each on fresh randomness. By part 3 and a union bound, all files that load anywhere are firm except with probability $L/2^{109}$. The randomness then cannot split the nodes: $V^+$ gives one verdict on the same records, files and chain, though nodes may still differ in which moves are allowed.

### What else holds for the extended validator

Lean proves Theorems 1, 3 and 4, Corollary 2, `joins`, `both` and `onAll` again for $V^+$, though it does not carry them to the node. The tests of limits, sizes and masks are no longer hypotheses, since $V^+$ runs them itself. Theorem 1 now needs a height before the stop, and also covers a block that mints. There are three new results.

- `sweeps`: while the $K$ epochs last and the next block is within the bounds on height and epoch, a note made on the chain that meets condition 2 of Theorem 1 has an admissible payment, if its account has $t\ge1$ and at least $t$ keys and the note is worth the fee for $851+470t$ bytes. That payment has empty memos, so the prototype's devices, which give every memo its full length, do not approve it.
- `rows_encrypt`: on files that load, the constraints force well-formed ports to encrypt a witness, apart from its Merkle paths. This is the design's condition 6, which $V$ does not enforce. The result is about constraints alone, with no chain or game.
- `names_asked`: if $V^+$ accepts under two genesis records with a branch name in common, they have the same parameters up to that branch, other than the stop, unless two of the oracle's answers in those two runs collide on 31 bytes.

$V^+$ does not supersede $V$. It accepts fewer genesis records, has no clause `Takes`, and seeks collisions in a longer list.

For an upgrade to a new proof system, the theorem `ByteValidator.other` gives sufficient conditions, by letting $V^+$ check no proofs at all at chosen heights. The bounds on totals survive, as does Theorem 3 for addresses with only a signing key. The bounds on $\mathsf{Broken}$ and $\mathsf{Thf}$ survive if every payment at those heights comes with its witnesses and its approvals. The approvals are needed separately: in a test, a payment proved with no approval satisfied our prototype's relation and passed its check. Assuming witnesses and approvals already excludes theft at those heights. What the theorem adds is that the accounting then holds across the whole chain, while a single payment without them leaves both bounds silent everywhere. The block format and the rules on fees and sizes must stay, which rules out the design's second stage, a log of merges.

### Upgrades are still not safe

**Record writers keep their power.** After the notice, and within the caps, they can raise the subsidy, close both routes for transparent coins, freeze small notes with fees, or stop the chain. Anyone may load or start, since we model no authority and no clock. A genesis record with no caps has no notice, and one with caps may set the notice to 0.

**Notice is weak.** What it gives is agreement: two nodes with the same genesis parameters and a positive notice that accept one chain agree on names and on the stop, as far ahead as the notice (`told`). But $V^+$ loads no notice longer than an epoch, nor an epoch longer than $2^{15}$ blocks, which is 28 days at 75 s. The notice counts blocks, which cost nothing in this model, and undo shortens it. With a notice of 100 and $d=30$, a node can undo 30 blocks and load a record that starts only 70 past the old tip. $V^+$ does not test that any notice remains.

**Payments do not commit to announcements.** In tests on our node, a fresh start on relinked headers backdates a record or lifts a stop, and keeps every payment. Nodes that disagree on a record split at its announcement, while they still share a branch name, so payments replay on both sides until the branch starts. A stop is in no name, so approvals replay between chains with different stops. How to mend these is open.

**The node is a model.** Lean bounds its state between moves, but the bound grows with the transparent coins, and the node also holds every record. Fork choice, the fate of undone payments and the cost of a move are outside the theorem. With the cap on bytes lifted, a valid block of 19.0 MB [overflows its stack](../../code/systems/validator-further-theorems/node_cases.out).

A validator and node that refuse everything satisfy Theorem 5, as Lean checks for part 3 (`q_void`). On our reading, so would a pair that refused only when the genesis record has caps or more than one branch is listed, and the earlier theorems would not exclude it either. So we compared the node with the prototype's replay, after giving the prototype the added rules. They agreed on all of 5,500 moves, including undos, loads, starts and stops. Of these, 1,400 were on chains with real proofs. The rest had placeholder proofs and ran through a copy of the node without its tests of proofs and files, so 3 further moves, which only a proof check would refuse, are not counted.

The prototype's validators rely on a list of admitted files and test no circuit, so we tried the load tests separately. The prototype's tables pass, and at $K=64$ [blanking](../../code/systems/validator-further-theorems/tables.out) any one of 2,364 constraints makes $V^+$ refuse the files, whereas $V$ misses 219 of them. The tests do not fix every byte, and files with junk digests or unadmitted routes still load.
