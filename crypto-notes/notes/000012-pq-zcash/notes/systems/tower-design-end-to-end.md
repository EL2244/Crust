# The tower design end to end: from four levels of proof to ledger security

[The tower design](tower-specification.md) is a shielded ledger built from hashes, which stacks four fixed levels of proof. A validator checks only the top level, the *block proof*. That verifies *batch proofs*, which verify *wallet proofs*, and under those sit *history proofs* that the notes (coins) being spent were not already spent long ago. The ledger's security theorems start from the other end: they take the wallets' witnesses as given. What can we conclude from an accepted chain, and what must we assume on the way?

We remove the levels one at a time, restate the ledger's guarantees in a form that survives the removal, and add up the losses. For *supply integrity* (no value is created) the sum reaches 1 at $2^{127.1}$ hash calls, and for *spend authority* (only approved spends pass) at $2^{126.4}$, or $2^{126.2}$ if the device must also have shown the note's true value. The generic bound on finding one 256-bit collision reaches 1 at $2^{128.5}$. For privacy we have a sketch. All attackers on this page are classical.

The terms of these sums come from ideal models, and we pass from one model to the next by heuristics that come close to assuming their conclusions. For supply integrity, counted in hash calls at success probability 1/2, they lie within 1.7 bits of the conclusion, under three assumptions (Section 2). What the sums add is a check on the parameters: they bound what every round and hash layout in the tower loses in its model, and show how the total compares with a generic collision.

## 1. The idea and the results

### One level at a time

The usual way to get a witness out of a hash-based proof is to model its hash as a random oracle and read the prover's queries. That fails for a stack of proofs. The batch circuit verifies wallet proofs, so it contains their hash as code, and a random oracle has no code. [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show that succinct proofs cannot in general handle computations that query the oracle themselves; [Chapter 7](../../07-recursion.md) has the background.

[A short tower](../recursion/short-proof-tower.md) can instead be taken apart from the top. The block proof uses BLAKE2b, which no circuit computes. Model only those calls as random, and leave all other hashing as real code. Now extraction works, and turns an accepted block proof into batch proofs that pass. So we can replace the block proof's verifier by a *box*, an ideal verifier that accepts a statement only if the adversary hands over the proofs beneath it. What remains is a tower of three levels, on real hashes. We do the same with the batch's hash calls, and so on down, until the adversary is handing over witnesses.

For correct circuits, each removal is a theorem. Before each one, though, we replace real hash calls by random ones, and that is a heuristic. There are four, H1 to H4, one for each level.

### Only visible events survive

Such a heuristic says that whoever can attack with the real hash can also attack with the random one. It does not say that the two attackers behave alike. The witnesses that we get at the bottom may belong to a quite different chain from the one that we started with, and all that is carried down is that the attack succeeded. So success has to be defined by what can be seen at the top, where there are no witnesses.

"Some note was spent twice" cannot be seen there. A spend publishes the note's *nullifiers*, and in this ledger, as in [Tachyon](../../01-tachyon.md), they change with each *epoch*, here about 3.6 days. Suppose that the adversary owns two notes worth 20 each. On one chain it spends each of them once. On another it somehow spends the first twice, three epochs apart. Either way the chain shows distinct hashes of secrets, and the shielded pool ends with the same balance. If the proofs hide their witnesses, no observer can tell the two chains apart, and the first is honest.

The remedy is to have the adversary *name* the notes concerned, by writing them out with their keys. Once the first note is named, anyone can compute its nullifiers and find both spends. Or the adversary can name all the notes still unspent, which are now worth more than the pool holds. Naming costs it nothing, so only notes that nobody ever computed escape.

### What we get

Throughout, one set of circuits runs from the first block, and we assume that the circuits are correct, in the sense of (Dec) in Section 2: at every level, explicit decoders turn any satisfying assignment into children that pass the level's predicate Chk, and the circuits make the tests and tagged calls that the inner protocols describe.

**Supply integrity** (Statement 1). The adversary plays every prover and miner. It wins by producing a valid chain and naming distinct, mined, unspent notes that are worth more than the pool's net deposits. Under H1–H4, it yields a machine that finds a collision or a preimage of zero in one of the ledger's two hashes, BLAKE3 and TurboSHAKE128. Let $c$ bound the hash calls of all parties in each game, and take collisions to be as hard to find as for a random function. Then, up to far smaller terms, the losses add up to

```math
3c\cdot 2^{-132}+c\cdot 2^{-140}+3c^2\cdot 2^{-256}.
```

The first two terms bound the probability of a lucky challenge at one of the four levels. The last is made of six birthday terms, one for each level and one for each of the ledger's hashes.

**Spend authority** (Statement 2). A user's *device* holds the seed, and displays and signs each payment. An account has a list of keys, of which one or two must sign. The adversary also plays the *host*, the untrusted computer that drives the device. It wins by getting a named note's nullifier mined although too few of the account's keys approved the spend or are corrupt. This needs only H1–H3, and yields a collision, a zero preimage or a forged signature. A fifth heuristic treats the signer's functions as random, and the sum then reaches 1 at $2^{126.4}$ calls, for $2^{30}$ accounts and devices in all and $2^{64}$ signatures per key. Showing that the device displayed the note's true value takes the fourth level too, and the transparent pool's rule that identifiers do not recur (N6⁺, Section 4). For a note in the tree it gives $2^{126.2}$. Section 5 has the conditions on seeds and devices.

**Privacy** (Statement 3). For simplified wallets, we sketch a bound on telling apart two histories that agree in their public data. It has terms for the proofs, for PRFs and preimages, and for failures of honest provers, and we reach no total.

On this page "$`x`$ bits" means that a sum reaches 1 at $2^x$ calls. At probability $2^{-20}$ the terms linear in $c$ dominate, and the figures are about 17 to 20 bits lower. The sums ignore the running time of the reductions, and Section 7 estimates what charging it would cost. Section 8 lists what lies outside these results, such as liveness and forks.

## 2. The ledger, the levels and the assumptions

A *word* has 256 bits, $p=2^{-256}$, and each $`H_{\mathrm{tag}}`$ is a hash to words. A list of hash calls is *clean* if distinct calls have distinct values and no value is 0. On a clean list, a value determines its tag and its arguments. A list that is not clean exhibits a collision or a zero preimage.

### The base ledger

The tower's ledger is a variant of a simpler [base ledger](hash-signature-ledger.md), whose theorems we will use. Here is as much of it as we need.

**Notes.** A note $(pk,v,\psi,rcm)$ has an address $pk$, a value $v$, a nonce $\psi$ and a blinding word $rcm$. Its commitment is $`cm=H_{cm}(\kappa,\psi,v)`$, where $`\kappa=H_{own}(rcm,pk)`$. The address is a hash of two keys $ak$ and $nk$, and $`ak=H_{ak}(avk,\beta)`$ blinds the account's key $avk$. The note's nullifier in epoch $f$ is $`nf_f=H_{nf}(mk,f)`$, where $`mk=H_{mk}(nk,ak,rcm,\psi)`$.

**Transactions.** An *action* spends a note or outputs one. Actions come in *groups* of up to four, and group $j$ commits to its actions with one hash $A_j$, its *descriptor*. The groups form a ring. Around it they pass a running sum of values, which must come back to where it started, and a *source* from which new notes derive their nonces.

Validators compute a transaction's identifier $tx$ from its *signed* (or *effecting*) *data*. These are the number of actions, the descriptors, a memo, and three fields that concern the transparent pool of public coins: the *flow*, which is the net value leaving the shielded pool, fee apart; the identifier $id$ of a transparent input, or 0; and the *payout*, which says where the value goes.

A *version* of the transaction is one proved instance of it. It adds an epoch $e$, an anchor height $\ell$, a fee, a commitment $`cm_{*}`$ to the change, and a pair of words *shown* by each action.

**The chain.** Blocks count from 0, and an epoch has 4,096 of them. The first word of every pair enters the note tree, even if it is a nullifier, and so does $`cm_{*}`$. During epoch $f$, validators collect one word from each action in a set $F_f$. They keep only the latest two sets, so a spender must prove absence from the older ones. The *anchor* $`an_{\ell}`$ commits to the blocks below $\ell$. Its epoch $ep(\ell)$ trails by a fixed *lag*: it is that of block $\max(\ell-513,0)$. An anchor of epoch $e$ contains a word $hist$ that commits to every $F_f$ with $`f<e`$.

**Rules.** Each group proves two statements. The first, $V_j$, is about value.

- **V1.** The anchor is the hash of $e$, a tree root and $hist$.
- **V2, V3.** The witness opens $`A_{j-1}`$. It computes $A_j$ from the actions, their keys $ak$, the running sum, the source and a last epoch, and in the last group alone from the change and a cap on the fee.
- **V4.** The source passes around the ring, and is tied to a spent $cm$ or to $id\ne 0$.
- **V5.** Values are in range, and the cap and last epoch are respected. The nonce of $`cm_{*}`$ is the last descriptor.
- **V6.** A spend shows $`(nf_e,nf_{e+1})`$. An output shows $(cm,\psi)$, where $\psi$ hashes the source.
- **V7.** A spend has a path to the tree root from some block. That block's epoch $b$ is the *birth*.
- **V8.** Paths under $hist$ show that a spend has $nf_f\notin F_f$ for $`b\le f<e`$.

The second, $S_j$, is about signatures.

- **S1.** All the keys $ak$ under $A_j$ blind one $avk$.
- **S2, S3.** That key signed $msg$, a hash of $tx$ and of a *range* of groups that contains $j$.

A validator checks each version in a block $h$ of epoch $y$ as follows.

- **N1.** Its sizes are within bounds that keep sums below $2^{64}$.
- **N2.** $\ell\le h$ and $y-1\le e\le ep(\ell)$.
- **N3.** Its shown words and $`cm_{*}`$ are distinct.
- **N4.** Action by action, the first word is not in $F_e$ and the second is not in $`F_{e+1}`$. Then the word for epoch $y$ joins $F_y$.
- **N5.** Its proofs pass.
- **N6.** No $id\ne 0$ recurs on the chain.

A *run* is one display and approval on a device.

- **D1.** The device recomputes the descriptors of a range, blinded by that range, from the notes that it displays. Then it signs.
- **D2.** The device limits the displayed inputs less the outputs and the change (before the fee). The limit is the flow if the range's final group has the change, and 0 otherwise. If $id\ne 0$, the flow is a limit in either case. (By V3, only the version's last group has the change.)

**What witnesses give.** The *pool* is the shielded balance: deposits less outflow and fees. A note is *rooted* if its $cm$ is in the tree. It is *credited* if, besides, no mined version has the note's $nf_e$ as a first word, for that version's $e$. Let $\mathcal{D}$ list the $`H_{\mathrm{tag}}`$ calls of the validator, the witnesses, the notes and the runs. If $\mathcal{D}$ is clean, [the base ledger](hash-signature-ledger.md) gives us four facts.

- $cm$, $nf_f$, $A_j$ and $tx$ determine their openings, and $cm$ determines $mk$ where keys are given (its Lemma 2).
- A version with witnesses balances (its Lemma 3(a)).
- Two such versions that make notes with the same $\psi$ spend a common $cm$ or have the same nonzero $id$ (its Lemma 4).
- On a chain with witnesses, a spent note was made in the block that its path names, and a rooted note was made on the chain (its Lemma 5(a), (c)).

### The tower's ledger

We take [the specification](tower-specification.md) with its hash-based signer and without its optional valueless ("virtual") actions. Its transparent pool starts empty, and only issuance creates value. Its ledger hashes with tagged BLAKE3, and by our reading differs from the base ledger in nine ways.

- **(C1) Items.** Proofs speak of short digests of statements, called *items*. Let $x_j$ be the instance of $V_j$ without its anchor. Group $j$ has the items $`\mathsf{v}_j=H_V(x_j)`$ and $`\mathsf{s}_j=H_S(A_j,tx,j,A_{j-1})`$.
- **(C2) A set of anchors.** N5 asks for proofs on the items of all groups and on a set of this chain's anchors $`an_{\ell}`$, with $\ell\le h$ and $ep(\ell)\ge y-1$. Groups may use different anchors of the set. Nothing else moves a proof to another anchor.
- **(C3) Records.** The *record* of epoch $f$ hashes the previous record, a tree over the sorted $F_f$, the number $f$, and a number $\mathrm{lo}$. This is the least birth that needs no older set, and here it equals $f$. The hash is TurboSHAKE128, whose permutation is twelve rounds of Keccak ([Bertoni et al.](https://eprint.iacr.org/2023/342)). Now $hist$ is the record of epoch $e-1$. See Section 3 of [the history proof](../sets/pruned-epoch-nonspend.md).
- **(C4) History proofs.** V8 becomes V8′: a history proof passes on $hist$, a nonce and eight *ports*. A port is what the history proof shares with $V$, off chain, about one note: a word $\chi$, a number $\mathrm{lo}$ and a bit that turns the port on. A spend with $`b<e`$ picks a port that is on and has $\mathrm{lo}\le b$.
- **(C5) Reads.** That port's $\chi$ must be the chaining value of $`H_{nf}`$ after the spend's $mk$, so that $nf_f$ is one more compression, of $f$ under $\chi$. A *read* opens the record of an epoch $f$ down to two adjacent words that enclose this compression.
- **(C6) Quorums.** S3 becomes S3′, the check in Section 7 of [the signer](../signing/stateless-hash-signer.md), on two signatures. The key $avk$ opens to a threshold $\mathsf{thr}\le 2$ and a tree of keys, whose filled positions are its *seats*. Each key is hashed with an *upgrade word*, a field reserved for a later change of signature scheme, which $S$ leaves free.
- **(C7) Mints.** A *mint* is a public triple $(id,\kappa,v)$, within the bounds on value and block size. It puts $`H_{cm}(\kappa,H_{mt}(id),v)`$ in the tree and adds $v$ to the pool.
- **(C8) Encodings and refusals.** $tx$ is a tree hash that includes lengths, which fix its shape. Some hashes take further constants or public words. Further rules, on expiry and sizes for example, only refuse more transactions.
- **(C9) Branches and other details.** $tx$ includes the current branch number, which selects the circuits and the group size. The hash tags fix neither the lag nor the signer. $V$ gets a hash of $id$. A range without spends uses a key of the host's.

The list $\mathcal{D}^+$ adds to $\mathcal{D}$ the 256-bit tagged calls of (C1), of (C6)–(C9) and of $`H_{it}`$ below. A second list, $\mathcal{D}'$, has the TurboSHAKE128 calls of the validator and the witnesses.

### The four levels

Each level has a hash, a *format* (a protocol over binary fields and its layout of hash calls, given in [the inner protocols](../short-proofs/tower-inner-protocols.md)), and a predicate Chk that its circuit is meant to enforce. Chk takes a statement and its *children*, which are lower proofs or witnesses. A wallet proof is a V proof or an S proof. A V proof has one history proof among its children, and an S proof has none.

| Level | Hash | Statement | Children pass Chk if |
| --- | --- | --- | --- |
| 1. Block proof | BLAKE2b | Items and a set of anchors | Up to 64 batch proofs pass. Each item $\mathsf{v}$ has an even slot of a batch with the word $`H_{it}(\mathsf{v},a)`$, for an anchor $a$ in the set. Each item $\mathsf{s}$ is the word of an odd slot. |
| 2. Batch proof | BLAKE3 | 2,048 words, one per slot | Proof $k$ passes on word $k$, as a V proof for even $k$ and as an S proof for odd $k$. |
| 3. Wallet proof | Keccak-f | One word | V: the word is $`H_{it}(H_V(x),an)`$, and V1–V7 and V8′ hold. S: the word is $H_S$ of an instance, and S1, S2 and S3′ hold. |
| 4. History proof | BLAKE3 | As in V8′ | Each port that is on has reads in all the records from $hist$ back to one with the port's $\mathrm{lo}$. |

Below the top, we always take a claimed proof in the *long form* that the circuit above it checks, with its free bits and padding.

### Removing one level

We use the model of Sections 2 to 4 of [the short tower](../recursion/short-proof-tower.md). Level $i$ tags its hash inputs, so they occupy a thin *slice* of the inputs to the cipher or permutation inside its hash, of density $\nu_i\le 2^{-204}$. In the world $`\mathsf{W}_i`$, a random function $\varphi$ answers on that slice, and is inverted by taking the least preimage. All other hashing is real code. Batch and history proofs call BLAKE3 under public keys and counters, and we assume that this model fits such calls (see [hash modes](hash-modes.md)).

A *game* is a classical machine that reaches $\varphi$ only to digest formats or statements and to check or make proofs. An *event* is a predicate on the game's view. In the *box*, a claimed proof passes only if the adversary hands in children that pass Chk. In the *deferred box*, the adversary declares the verdicts as it likes, and owes the children at the end, for statements that the game picks.

A level's verifier can be replaced by a box under three conditions.

- (i) In each round of the protocol, the bad challenges have density at most $\rho_i$, the *round error*. Grinding bits count as part of the challenge. An extractor maps each accepted transcript with no bad challenge to an *assignment* of the wires that satisfies the circuit.
- (ii) A decoder maps such an assignment to children that pass Chk.
- (iii) None of this depends on $\varphi$.

Then each adversary $\mathcal{A}$ in $`\mathsf{W}_i`$ yields an adversary $\mathcal{B}$ against either box, and the probability of any event falls by at most

```math
\lambda_i(c)=c(\rho_i+\nu_i+p)+c^2p/2,
```

where $c$ counts the calls of all parties. The terms pay for a bad challenge, for an inverse call that lands in the slice, and for a digest that hits an earlier value. For the block proof this is Theorem 1 of [the short tower](../recursion/short-proof-tower.md). For the lower levels it is Theorem 5 of [the inner protocols](../short-proofs/tower-inner-protocols.md), which treats V and S in one game and takes formats that are fixed independently of $\varphi$.

### What we assume

Conditions (i) and (iii) are shown in Section 3. Condition (ii) says that the circuits are correct. Lean proves part of it (Section 8), and we assume the whole.

**Assumption (Dec).** Condition (ii) holds at all four levels, by explicit decoders of a given size, for one set of *circuit files*: the circuits and verifiers, whose hash is the *circuit digest*. Moreover, a circuit's check of a long form makes the tests and the tagged calls that [the inner protocols](../short-proofs/tower-inner-protocols.md) describe, and the batch's schedule passes the three tests in Section 5 there.

To get from real hashes into $`\mathsf{W}_i`$ we use the heuristic of Section 5 of [the short tower](../recursion/short-proof-tower.md).

**Heuristics H1–H4.** *For level $i$, take the tower's own circuit files, one of this page's games with boxes at the levels above $i$, and the event that the adversary wins. Whoever exhibits a machine of $t$ gates that causes the event with probability $P$ on the real hashes can exhibit one of $t$ gates that causes it with probability at least $P$ in $`\mathsf{W}_i`$, with each call there priced at $g$ gates.*

Here $t$ includes the work of finding the machine, and the price $g=g_i$ is at most the least amortized cost of a real call. The heuristic is granted anew for each game, event and class of machines, and the class must contain each $\mathcal{B}$ that arises. It is neither a theorem nor a falsifiable assumption, so we call the results that use it Statements.

Two properties of our fixed circuits underlie the heuristic. First, they interpret no program; this is true by design and is not checked mechanically. Second, a level meets its own slice, where its challenges are derived, only through the hash calls of the compiled format: neither its circuit, whatever the witness, nor its interactive verifier makes a call there, in either direction, or tests one that the prover supplies. We have no proof that these properties suffice. [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) demonstrate why caution is needed: in a GKR-based protocol, they prove false statements using a circuit that computes the challenges of that same proof.

The interactive verifiers test only equations in a field. Among the circuits, the second property is immediate at levels 1 to 3, whose circuits compute only the hashes of other levels. Some circuits do compute the primitive of their own level or a higher one: the wallet circuits compute BLAKE3, and the history circuit computes BLAKE3 and TurboSHAKE's rounds of Keccak-f. Both BLAKE3 slices consist of calls with the flag for keyed hashing and a tag in the counter (Section 9 of [the inner protocols](../short-proofs/tower-inner-protocols.md)). The ledger's hashes and the signer's $H$ are unkeyed, so their calls lack that flag and have counter 0. They stay off the slices if the circuits fix either field as a constant, and symbolic checks of [the wallet circuits](../../code/systems/tower-specification/circuits/calls.out) and [the history circuit](../../code/sets/pruned-epoch-nonspend/child/slice_check.out) find that they do. The V circuit also makes the keyed calls of the history proof's verifier, whose counters hold another constant than the batch's. TurboSHAKE128 runs only the last twelve rounds of Keccak-f, on single blocks whose 256 capacity bits enter as zero, and H3 takes it that this overlap does no harm.

Only H1 comes with a construction. By design no circuit computes BLAKE2b. So if a machine uses that slice as a black box, and no honest code meets the slice otherwise, we can simply reroute the machine's calls to $\varphi$. Lower down this fails, because the machine contains provers for the level above, and they prove statements about the hash's code. There the heuristic in effect assumes that level's conclusion. So does H1 as worded, for arbitrary machines.

### How much the heuristics assume (a sketch)

For supply integrity we can measure how close the heuristics are to the conclusion. A collision between the commitments of two notes with different values wins in every world $`\mathsf{W}_i`$: deposit the smaller note and name the larger. So a generic collision search is always available there. And an attack on a game with boxes becomes an attack on the real game, by proving the children that it hands in, provided that provers are complete and their work is capped. It follows that H1–H4 all hold for this event if no real attack beats a generic collision search. Conversely, H1–H4 give our sum, with (Dec) and generic collision bounds.

So the heuristics lie between two forms of the conclusion, and [we compute](../../code/systems/tower-design-end-to-end/sums.py) that these are close. Counted in calls, they are at most 1.7 bits apart at probability 1/2, and 8.1 bits at $2^{-20}$. With time charged we estimate 1.9 to 8.8 bits at 1/2 (Section 7). Section 5 of [the short tower](../recursion/short-proof-tower.md) lists the assumptions behind this sketch, and Appendix A of [the graded tower and the seal](../short-proofs/graded-tower-seal.md) proves the comparison in calls from three assumptions.

The alternative to a fixed stack is unbounded recursion, as in [the recursive design](recursive-design-end-to-end.md), where extraction is simply assumed. On this sketch, bounding the depth buys no bits over that. It buys a reduction that terminates and can tolerate lossy steps, and ideal worlds in which proofs keep their real bytes. That is what lets us check every round, tag and layout against a bound.

## 3. From accepted proofs to children

We first collect the round errors, from our own bounds for Reed–Solomon codes (Section 7 compares published ones). The prover commits to matrices column by column, and the extractor has to recover those columns from the log of its hash calls.

**Lemma 1 (round errors).** Assume the second sentence of (Dec). Then (i) holds with $\rho_1=\rho_2=\rho_3=2^{-132}$ and $\rho_4=2^{-140}$, and with polynomial-time extractors, for transcripts taken from the log of all calls, the verifier's included.

*Proof.* Theorems 1–4 of [the inner protocols](../short-proofs/tower-inner-protocols.md) state (i) when all columns are known. They rest on Theorems 1(b), 2 and 3 of [testing with polynomial multipliers](../short-proofs/reed-solomon-polynomial-multipliers.md) and Theorem 1 of [folded openings](../short-proofs/folded-tower-openings.md). Six points remain.

- *Missing columns.* Read the matrix from the log when the next challenge is drawn, and put zero for a column that is missing. The matrix is then a function of the transcript so far. A column that is opened later is already there, unless a new digest hits an earlier value, which $\lambda_i$ pays for separately. So an accepted transcript stays accepted.
- *Order.* How a stored column is read depends on data that the prover sends: a linear map that removes the column's salt, in wallet and block proofs, and a mask on the column's index, in the history proof (Section 5 of [folded openings](../short-proofs/folded-tower-openings.md)). These data precede the first challenge, as do the format and the statement, so the committed matrix is fixed in time.
- *Fractions.* The polynomial-multiplier test extracts the polynomial parts of rational functions, and these may be far from the committed matrix. Condition (i) asks only that they satisfy the circuit.
- *Lists.* At level 4, up to 33 assignments fit the commitment. The theorem on folded openings joins their bad sets, at a cost of $33\cdot 2^{31}/2^{192}$ (Theorem 4 of the inner protocols), and its extractor needs only unique decoding.
- *Free bytes.* These belong to the long form, and transcripts ignore them. Each choice of them that is hashed counts as a new call.
- *Time.* For a wallet proof the extractor solves one linear system (Theorem 2 on polynomial multipliers) and divides polynomials. For a folded level of $R$ folds it makes $2^R$ unique decodings, on points that the level's folded row singles out (Theorem 1 on folded openings). Wires that are not committed are functions of those that are, and it evaluates them in the circuit's order. ∎

An ordinary Reed–Solomon decoder, which only corrects errors in the committed matrix, can take the extractor's place, by parts (c) and (d) of Lemma (decoder) in [the supplement on graded towers](../recursion/graded-proof-towers-proofs.md). Lemma 1 does not use it, but the estimates with time charged do, under Assumption (built decoder) in Appendix A of [the short tower's block proof](../short-proofs/short-tower-block.md).

**The games.** In the real game $`\mathcal{G}_0`$, the adversary plays all hosts, provers and miners, as in Section 4 of [the base ledger](hash-signature-ledger.md). The game runs the devices and one validator. The adversary outputs a chain and names notes. A note counts as named only with keys $ak$ and $nk$ that hash to its $pk$, so that its $cm$ determines its nullifiers. Where an event asks for them, the adversary also writes out versions, whole policies (thresholds and trees of keys), and blinding words $\beta$ that lead from a policy's $avk$ to $ak$. Being the host, it knows the honest users' notes too. The game recomputes all of this, and lists the calls in $\mathcal{D}^+$. Every event includes that the chain passes, and a union of events is an event.

The validator checks the chain from its first block. Pruning changes no verdict, by Theorem 4 of [the base ledger](hash-signature-ledger.md); for the tower's ledger and rules N1 to N4 this is proved in Lean, by `chain_accepts`, with `ChainS.spec` for the anchors (Part 4 of [the ledger's supplement](hash-signature-ledger-games.md)).

The game $`\mathcal{G}_i`$ is $`\mathcal{G}_{i-1}`$ with the deferred box at level $i$. It picks the statements of all block proofs and, lower down, those of all children. Starting from an event $`\mathcal{E}_0`$, the event $`\mathcal{E}_i`$ adds to $`\mathcal{E}_{i-1}`$ that the children owed at level $i$ pass.

**Proposition 1 (one level).** Assume (Dec). Let $\mathcal{A}$ cause $`\mathcal{E}_{i-1}`$ in $`\mathcal{G}_{i-1}`$, in the world $`\mathsf{W}_i`$ and with $c$ calls. It yields a $\mathcal{B}$ that causes $`\mathcal{E}_i`$ in $`\mathcal{G}_i`$, on real hashes, with probability lower by at most $\lambda_i(c)$.

*Proof.* We check that $`\mathcal{G}_{i-1}`$, with the boxes that it already has, is a game in the sense of Section 2. It is a classical machine. It checks proofs of level $i$, in N5 or inside the Chk of the level above, and makes none. At level 1 the format's digest is the circuit digest, which the game only passes to N5, and lower down it is a constant computed off the slice. All other hashing is code, even on the same cipher: the game runs the real code itself, whatever the input, and does not reach $\varphi$ that way.

The children handed in so far lie in the game's view, so $`\mathcal{E}_{i-1}`$ is an event. Lemma 1 gives (i), and (Dec) gives (ii). The circuits, Chk, the extractors and the decoders are fixed code, and the bad sets depend only on the transcript, which gives (iii). ∎

**Down the tower.** Now alternate the heuristics with Proposition 1. Whoever exhibits a machine of $t_0$ gates that causes $`\mathcal{E}_0`$ with probability $P$ can exhibit machines of $t_i$ gates that cause $`\mathcal{E}_i`$ with probability at least

```math
P-\sum_{k\le i}\lambda_k.
```

Here $\lambda_i=\lambda_i(c_i)$, where $c_i$ is $`t_{i-1}/g_i`$ plus the game's calls. The *last machine* is the final one in this sequence, run together with its game. Each loss arises in its own world, with one ideal hash, so their sum is not a probability in any single game. Since $`\mathcal{G}_0`$ has no honest prover, aborts and hiding play no part.

The machines grow on the way down, as $t_i$ is the size of $\mathcal{B}$. Theorem 5 of [graded towers](../recursion/graded-proof-towers.md) sketches a bound on that size for $c_i\le 2^{128}$. It is for the reduction of that page's Theorem 1, which can stand in for our $\mathcal{B}$ under the conditions on layouts in its Section 5. The loss there exceeds $\lambda_i$ by $c_i2^{-141}$ and far smaller terms, which move none of our figures. Our main sums take one $c$ that bounds every $c_i$ and the last machine's calls. Section 7 also estimates what happens if we start from $t_0$.

## 4. From children to the ledger

The last machine hands in children. We now show that these are witnesses for the ledger's statements, and that the base ledger's theorems survive the differences (C1)–(C9). No probabilities are involved. Lemmas 2–8 assume that $\mathcal{D}^+$ and $\mathcal{D}'$ are each clean, and that the children pass at levels 1 to 3 ("on $`\mathcal{E}_3`$") or at all four levels ("on $`\mathcal{E}_4`$").

**Lemma 2 (items).** On $`\mathcal{E}_3`$, each group has a witness of V1–V7 and V8′ for its own instance $x_j$, at an anchor of the set, and a witness of S1, S2 and S3′.

*Proof.* Some even slot holds $`H_{it}(\mathsf{v}_j,a)`$, with $a$ in the set. A V proof passes on that word, and its children write the word as $`H_{it}(H_V(x),an)`$. Values determine arguments, so $an=a$ and $x=x_j$. The same argument applies to $`\mathsf{s}_j`$. ∎

No rule has to tie an even slot to an odd one. Both witnesses open the public descriptor $A_j$, and so they open it alike.

**Lemma 3 (anchors).** On $`\mathcal{E}_3`$, let a group in block $h$, of epoch $y$, have the anchor $`an_{\ell}`$. Then $e=ep(\ell)$, the tree root and $hist$ in its witness are the chain's true ones, and $`y\in\{e,e+1\}`$. A note that it spends was made or minted in the block that the note's path names, which is below $h$. And every rooted note was made or minted on the chain.

*Proof.* V1 opens $`an_{\ell}`$, which gives $e$, the root and $hist$. Since $\ell\le h$ we have $ep(\ell)\le y$, and N2 gives $y-1\le e$. By Lemma 2, every mined group has a witness of V5 and V6. So the tree holds only nullifiers and the commitments of made or minted notes, which their tags tell apart, and parts (a) and (c) of Lemma 5 of [the base ledger](hash-signature-ledger.md) go through group by group. ∎

The fourth level enters here. A second spend soon after the first is caught by the validator, and a later one by the history proof. The only way left is to claim a later birth, so that the history proof skips the epoch of the first spend.

**Lemma 4 (records).** On $`\mathcal{E}_4`$, a spend has $nf_f\notin F_f$ for $`b\le f<e`$. If two spends have the same $mk$ and the first is mined in epoch $y$, the second is born after $y$.

*Proof.* The page on [the history proof](../sets/pruned-epoch-nonspend.md) anchors at block $\ell-1$, so its epoch is our $ep(\ell)$, and its "one-word rule" is our N4. Let $`b<e`$. The port that the spend picks has reads from the true $hist$ back to a record with $\mathrm{lo}\le b$. By the definition of BLAKE3, the compressions that they enclose are the spend's $nf_f$. As $\mathcal{D}'$ is clean, Lemma 3 of that page gives the first claim.

The second follows as in Lemma 6 of [the base ledger](hash-signature-ledger.md). The first spend puts $nf_y$ in $F_y$. The second has an epoch $e'\ge y-1$. If $e'$ were $y-1$ or $y$, it would show $nf_y$ again and N4 would refuse it. So $e'>y$, and a birth at or before $y$ would contradict the first claim at $f=y$. ∎

No step compares a value of BLAKE3 with one of TurboSHAKE128, which is why the two lists need only be clean separately. It does matter that the anchor contains $e$. Otherwise a spender could use a stale record, which omits recent sets, and [a small search](../../code/systems/tower-design-end-to-end/records.py) then finds second spends.

Next come mints, which make notes outside any transaction. Write **N6⁺** for the condition that N6 holds and that mints have distinct $id$.

**Lemma 5 (mints).** On $`\mathcal{E}_4`$:

- (a) The pool covers any credited notes with distinct $cm$. This does not need N6.
- (b) Given N6⁺, Theorems 1 and 2 of [the base ledger](hash-signature-ledger.md) hold, with mints counted as made notes. In their numbering: no $cm$ or $mk$ is spent twice (1(c)); no $\psi$ or $cm$ is made twice (1(d)); no two mined versions share $tx$ or a descriptor (1(e)); and an action that shows a nullifier of a rooted note spends that note (2(b)).

*Proof.* (a) We follow the remark after that Theorem 1. Versions balance, so the pool is the value made less the value spent. Spends of one $cm$ have one $mk$, so by Lemma 4 their births rise, and their paths open different blocks. The spends therefore inject into the made notes, counted by position in the tree, and each maps to a note of equal value. A credited note was made, by Lemma 3, and it is not spent, since a spend of its $cm$ would show its nullifier.

(b) Put each mint into the induction of that Theorem 1, as a step that spends nothing. Its nonce has a tag of its own and determines $id$, so it differs from every other nonce. ∎

Lemma 5(b) still speaks of what the witnesses spend and make. To carry it up the tower, we restate the guarantees as five failures that the real game can see.

**Lemma 6 (events).** The following are events of $`\mathcal{G}_0`$. None of them holds on $`\mathcal{E}_4`$, given N6⁺ for (E2)–(E4), and (E5) is excluded already on $`\mathcal{E}_3`$. N6⁺ can be checked on the chain, so "given N6⁺" makes it part of the event.

- **(E1) Inflation.** Named credited notes with distinct $cm$ are worth more than the pool.
- **(E2) Repeat.** A word repeats among the pairs, the change commitments $`cm_{*}`$, the descriptors and the $cm$ and $\psi$ of mints; or a $tx$ repeats.
- **(E3) Respend.** Two actions show nullifiers of one named note.
- **(E4) Twins.** Two named rooted notes differ in $cm$ but share a nullifier, at named epochs.
- **(E5) Preemption.** A version $Y$ that meets N1 is named, with witnesses of V2–V6. A mined version shows a word of $Y$'s pairs, although it shows no nullifier of $Y$'s inputs and shares no nonzero $id$ with $Y$.

*Proof.* Each uses only public words and named data, so it is an event. Lemma 5(a) excludes (E1). For the next three we use Lemma 5(b).

(E2) Equal words have the same tag. Equal nullifiers have one $mk$ and one epoch, so they lie in two actions, against 1(c). Commitments and nonces are distinct by 1(d), and descriptors and $tx$ differ across versions by 1(e). Equal descriptors within a version would have the same first action, and so the same first word, against N3.

(E3) By their tags, both words come from spends with the note's $mk$, against 1(c).

(E4) Both notes were made, by Lemma 3, and they have the same $\psi$, against 1(d).

(E5) The shared word is a commitment or a nonce, so both versions make a note with the same $\psi$. Then they share a nonzero $id$ or a spent $cm$, and in the second case the mined version shows that input's nullifier. ∎

Excluding (E5) means that nobody can block a waiting transaction by copying the words of its outputs: N4 refuses it only once its $id$ or a nullifier of its inputs has appeared. Every nonce is public, as a second word, a last descriptor or a mint's nonce. So excluding (E2) gives all of 1(d), the uniqueness of nonces that Theorem 1 of [the history proof](../sets/pruned-epoch-nonspend.md) relies on.

Other guarantees of [the base ledger](hash-signature-ledger.md) are left behind. Section 1 sketched why we cannot carry its claim that no note at all is spent twice. Also worded in terms of witnesses, and so not carried, are the balance of a single version, the game against burning a note (showing its nullifier without spending it), Theorem 3(e) on value in groups that no device saw, and the accounting of Corollary 2. Theorem 5, on liveness, is lost for another reason: a box lets the adversary abort honest proving.

Taking (E1) down the tower, and applying Lemma 6 to the last machine, gives our first result.

**Statement 1 (supply integrity).** Grant (Dec), and H1–H4 for (E1). Whoever exhibits a machine that causes (E1) with probability $P$ can exhibit a last machine that finds a collision or a zero preimage of BLAKE3 or TurboSHAKE128 with probability at least

```math
P-\sum_{i\le 4}\lambda_i.
```

The same holds for (E2)–(E4) given N6⁺, with the heuristics granted for those events, and for (E5) under H1–H3 alone.

Enforcing N6⁺, and checking that deposits are funded, is the job of the transparent pool.

## 5. Spend authority

A thief wants to get a note's nullifier onto the chain without its owner's approval. The argument against this is a short walk along hashes. The nullifier determines the note's keys, and these determine the account. The witness of the S proof holds that account's signatures, and the signed message determines what the device displayed. No step looks at the chain's history, so three levels are enough.

There is one catch. A nullifier does not hash the note's value, and to know that the device displayed the true value we will need the fourth level.

### Devices and events

Devices follow the *derived game* in Section 7 of [the signer](../signing/stateless-hash-signer.md), a forgery game in which many signing keys come from one seed. A device's seed gives a *master* $s_0$, by cSHAKE256. With two tagged hashes $\Psi_3$ and $\Psi_4$, the master gives each account a secret $sk=\Psi_3(s_0,\text{label})$, and the account's signing key comes from $\Psi_4(sk,5,1)$. We assume that seeds are uniform and independent, have 256 bits, and key nothing beyond what this section lists.

The adversary sees $\Psi_4(sk,\cdot)$ at all other arguments. It also sees $\Psi_3(s_0,\cdot)$ at arguments that are not labels, which give the shares of shared accounts and the key of the enrollment tag. So it has the provers' randomness and the *view root* $vr$, from which the account's address keys are derived. It may corrupt devices or single accounts, and a seat is *corrupt* unless its key belongs to an uncorrupted account on an uncorrupted device. We count seats, and one device may fill two of them. A key signs only in a run, and only on the user's approval.

The device in Section 7 of [the specification](tower-specification.md) has three more uses for its secrets. It takes a second child of the seed by cSHAKE256, which keys the transparent pool. It hashes the upgrade word from $sk$, under a tag of its own. And for an account with one member it derives from $sk$ a digest $lz$ of the transparent keys, in a way that is left to the transparent pool. The derived game extends to these.

**Lemma (further uses).** Take the tags of $\Psi_4$ and of the upgrade word, and any tags that are reserved for the transparent pool. Read $\Psi_4(sk,\cdot)$ as the family of all hashes under these tags whose first word is $sk$. Let $lz$, and any key behind it, depend on $sk$ only through values of this family other than the signing seed. Let the adversary see those values, and the second child of every seed. Then Lemma 7 of [the signer](../signing/stateless-hash-signer.md) still holds, with its hop for cSHAKE256 and no further term. In its part (a) the PRF terms are for $\Psi_3$, for this family and for cSHAKE256 on both children. In part (b) the hashes under all these tags are random.

*Proof.* Inputs are encoded injectively, so the family is one function of the tag and the remaining words, and the signing seed is its value at one point. The proof of that lemma uses nothing else about $\Psi_4$. In (a) the reduction takes the further values from its oracle, and likewise the second child, which is the value of cSHAKE256 on the seed under another customization string. In (b) these values are uniform and independent of the signing seed and of the master. The first hop hides the points of cSHAKE256 at the seeds along with those of $\Psi_3$ at the masters, as in Lemma 7′(b) of [the wider signer](../signing/recursive-hash-signer.md), and the lemma's allowance for ties covers equal seeds, masters and values of $sk$. A call meets a hidden point only if it holds a seed, a master or an $sk$ in the key's place. Each call has one tag and one such place, so the probability per call is the same as before. ∎

From here on the derived game includes these uses. No circuit computes a hash under these tags, since $S$ leaves the upgrade word free, no proof checks how keys are derived, and the transparent pool has no proofs.

For the first two events, the adversary names a note $X$, a whole policy and a word $\beta$. The policy must hash to a key $avk$ for which $`H_{ak}(avk,\beta)`$ is the $ak$ of $X$. An action in group $j$ of a mined version shows a nullifier of $X$. Say that a run *approves* this action if it is on the version's $tx$, has $j$ in its range, and displays a spend with the $pk$, $rcm$ and $\psi$ of $X$.

- **(E6) Theft.** Fewer than $\max(1,\mathsf{thr})$ seats of $avk$ are corrupt or have a run that approves the action.
- **(E7) False value.** $X$ is rooted, and (E6) holds when approval also requires the displayed spend to have the value of $X$.
- **(E8) False display.** A mined version disobeys the signed data, outputs, change, fee cap or last epoch that a run on its $tx$ displayed, or two runs on its $tx$ have ranges that overlap but differ. The last epoch limits the version's $e$, so mining may come one epoch later.

**Lemma 7 (three levels).** On $`\mathcal{E}_3`$, let an action show a nullifier of $X$ as above. Then the witness of $S_j$ holds valid signatures on $msg$ under the keys of $\max(1,\mathsf{thr})$ seats of $avk$. Each run that signed $msg$ approves the action, at the value in the witness of $V_j$. Moreover, (E8) never holds on $`\mathcal{E}_3`$.

*Proof.* Lemma 2 gives the two witnesses. By V6 and the tags, the action is a spend. Its nullifier determines $nk$, $ak$, $rcm$ and $\psi$, so these are those of $X$. V3 and S1 open $A_j$ alike, so the account key in $S_j$ is the named $avk$. Lemma 6 of [the signer](../signing/stateless-hash-signer.md) compares its opening with the calls that compute $avk$ from a whole policy. Here the game makes those calls, from the named policy, so they are in $\mathcal{D}^+$. On a clean list the comparison gives the signatures, at distinct seats.

The message $msg$ determines $tx$ and the range, which contains $j$ by S2. In turn $tx$ determines the signed data, and a descriptor determines the range of every run that recomputes it. D1 and V3 open the descriptors alike, down to each action's kind and $cm$, the change, the cap and the last epoch. V5, V6 and N2 tie these to the public words. We have used none of V1, V4, V7 and V8′, and no call in $\mathcal{D}'$. ∎

If (E6) holds, one of the seats in Lemma 7 is not corrupt and never signed $msg$. Its signature is a forgery in the derived game, found by a machine that runs $\mathcal{B}$ and the devices' checks. This is Proposition 1 of [the signer](../signing/stateless-hash-signer.md), whose hypothesis (I1) is our descent through three levels in Section 3, and (I2) our Lemma 7.

### The true value

Here is what would go wrong in our ledger without V8. A payer sends the user a note $X$ worth 20. Three epochs later it spends the same input again, and makes a twin of $X$ that differs only in being worth 1. The host presents the twin, and the user approves spending 1. The two notes have the same nullifiers, so 20 is burned. The fourth level prevents this by refusing the payer's second spend.

**Lemma 8 (true value).** On $`\mathcal{E}_4`$ and given N6⁺, if $X$ is rooted then the value in the witness is that of $X$.

*Proof.* By Lemma 5(b), the action spends $X$ itself. ∎

So the runs of Lemma 7 display a rooted $X$ at its true value, and D2 uses that value when it limits what a range passes to groups that the device did not see. Excluding (E7) also supplies the condition in Theorem 1(ii) of [the history proof](../sets/pruned-epoch-nonspend.md), that only its owner can show a note's nullifiers. It does so for named, rooted notes, with a quorum of approving or corrupt seats as the owner.

**Statement 2 (spend authority).** Grant (Dec). Let all devices run one firmware, without faults, and use their secrets only as in the derived game.

- Grant H1–H3 for (E6). Whoever exhibits a machine that causes (E6) with probability $P$ can exhibit a last machine that finds a collision or a zero preimage of BLAKE3, or forges in the derived game, with probability at least $`P-\sum_{i\le 3}\lambda_i`$.
- Under H1–H3 for (E8), the same holds for that event, without the alternative of forging.
- Under H1–H4 for (E7), and given N6⁺, the first claim holds for that event with the further loss $\lambda_4$. The collision or zero preimage may then be one of TurboSHAKE128.

It is the transparent pool's job to authorize versions that spend no note, and to pay out as signed. Some ways of losing money are none of these events (gap 8 in Section 8).

### A fifth heuristic

It remains to bound forgery. Model the signer's hash and PRF, $\Psi_3$, $\Psi_4$ and cSHAKE256 as random functions of their whole inputs. For $2^{30}$ accounts and devices in all, and $2^{64}$ signatures per key, Theorem B and Lemma 7(b) of [the signer](../signing/stateless-hash-signer.md) then bound it by

```math
c\cdot 2^{-126.999}+2^{-193},
```

where $c$ does not count honest signing. With 128-bit seeds [this bound](../../code/systems/tower-design-end-to-end/sums.py) would have just under 98 bits, because a generic search has $2^{30}$ seeds to aim at.

But the S circuit contains the signer's hash as code, so we need one more heuristic, with $t$ and $g$ as before.

**Heuristic H5.** *Whoever exhibits a machine of $t$ gates that wins the derived game on the real functions with probability $P$ can exhibit one that makes $t/g$ evaluations and wins it on random functions with probability at least $P$.*

This is of a different kind from H1–H4. It has no slice, devices call the functions directly, and two hashes are ideal at once. Like H2–H4, it comes with no construction, and all that we take from it is the bound above, asserted for the real signer. Without H5, Theorem A and Lemma 7(a) of [the signer](../signing/stateless-hash-signer.md) reduce forgery to standard games on fixed functions, one of which is derived from the signer's hash. Section 7 prices that route too.

## 6. Privacy (a sketch)

A privacy game has honest provers, so we must simulate their proofs as well as extract from the adversary's. Our simulator programs the hash. But then a simulated wallet proof could never get into a block, because the batch circuit checks it with the real hash.

Taking the levels in order gets around this, at the price of the heuristics. Once levels 1 and 2 are boxes, no circuit checks wallet proofs any more, and in $`\mathsf{W}_3`$ we can simulate them. The history proof is hidden along with the rest of the witness, so we do not need H4. What remains is a ledger with ideal proofs, whose privacy is Theorem 7 of [the ledger's supplement](hash-signature-ledger-games.md), below just "Theorem 7". The event that we carry down is a correct guess, which can be seen without witnesses.

### The game

We start from the game in Corollary 3 of [the base ledger](hash-signature-ledger.md). The adversary describes two histories of honest wallets, the *sides*, by sending pairs of moves. One side is run, and the adversary must guess which. A move can reveal an address, lay out and sign a payment (a *plan*), hand the adversary a version of a plan (a *release*), open a note, list a nullifier, or ask whether a note is credited. To credit a note, a wallet *tests* that the note is its own, has its $cm$ in the tree, and has had no nullifier shown on the chain. It runs the same tests on each input before a release.

The corollary has conditions that keep the sides from differing in public. These are the main ones.

- The sides agree in their *verdicts*, which are the wallets' refusals and their answers about credit.
- They agree in shape: in the number of actions, flow, $id$, payout, memo, chain, $\ell$ and fee, in the values of opened notes, and in which words repeat. A plan that is released in two epochs also has as many spends on each side.
- No nullifier is revealed again, in the same version or later, except by its own action.

Theorem 7 also asks that each plan use fresh randomness, and that a note be opened at once or never.

Our game $`\mathcal{G}'_0`$ draws a side and plays this with real proofs, on the following terms.

- Each account has one device, and seeds are uniform and independent and key nothing else. Unlike in Section 5, the adversary gets none of an honest account's keys.
- An input's age $e-b$ is at most 1,023 epochs, about 9.96 years.
- A release comes with two *attempts* for each group, one at a V proof and one at an S proof. Each ends in bytes that give a long form, or in a *stop*, where the prover gives up. The release counts as made in either case. There are $u$ attempts in all, and each takes a new uniform *fresh word* that is never revealed or used elsewhere.
- The adversary makes all batch proofs, block proofs and mints. The game checks the chains named in both moves, in a fixed order, and the pair counts only if they pass.
- A chain *holds* a release if one of its versions has the release's *words*: its $tx$, $e$, descriptors, shown words, fee and $`cm_{*}`$.
- The fields added by (C8) and (C9) agree in paired moves, and the added refusals may depend only on revealed words.

If the guess is correct with probability $P$, the advantage is $\mathrm{Adv}=2P-1$.

### Two ingredients

**The ledger with ideal proofs.** Theorem 7 bounds the advantage by

```math
2Z(2\epsilon+\epsilon'+3Qp).
```

Here $\epsilon$ is the advantage against the ledger's hash as a PRF, under any of twelve kinds of key, and $\epsilon'$ is the probability of finding a preimage of a uniform word. $Z$ bounds the number of honest hashes, with both sides added. It also bounds the number of keys, taken as the sum over the kinds of the most keys of that kind in any play of any hybrid. $Q\ge Z$ bounds the number of words that the adversary writes or that occur in honest hashes.

We will need the outline of its proof. A *handle* is a revealed hash with a secret argument, such as an honest descriptor. The proof first stops computing honest witnesses, and takes its verdicts from the releases that a chain holds. It raises a *flag* if a test on the true values disagrees, or if a malicious witness computes a handle. It then replaces the keyed functions by random ones, kind by kind.

**The simulator.** A wallet's prover hides its assignment under masks, which it draws by *mask calls* to the hash, on its own seed, the fresh word and a digest of its inputs. By Theorem 14(a) and (c) of [the page on hiding](../zero-knowledge/masked-proof-hiding.md), a deterministic prover with a satisfying assignment is within a distance $\zeta$ of a simulator Sim. Sim sees only the statement, and in each attempt it overwrites one point of $\varphi$. Call the resulting function $\varphi'$. With no fresh word repeated, [we compute](../../code/systems/tower-design-end-to-end/sums.py) $`\zeta<2^{-87.9}`$ at $u=2^{40}$ and $c=2^{128}$. Part (c) allows inverse calls, and is proved in Part 3 of [that page's supplement](../zero-knowledge/masked-proof-hiding-completeness.md), and in Lean (`inverse_leaf_chain`).

To use the simulator we need a converse of (Dec).

**Assumption (Fill).** A wallet's children that pass Chk, signed by its device, give a satisfying assignment of the V or S circuit. The wallet's prover is the one in [the page on hiding](../zero-knowledge/masked-proof-hiding.md): no circuit uses a mask or the gate reserved for a pad; tags, step numbers, encodings and the choice of least nonces are as stated there, and so are the sizes and the grinding that its Theorem 14(c) asks for; and there are no faults.

### Removing the wallet proofs

A box for privacy must make proofs as well as check them. Ours follows the *hiding box* of [the short tower](../recursion/short-proof-tower.md).

- *Make* refuses if the wallet's children fail Chk, as the real prover does. Otherwise it announces only the format and the statement, and the adversary supplies a proof or a stop.
- *Check* accepts exactly if the adversary says so, and either Make has announced this format and statement or the adversary hands in children that pass.

The game $`\mathcal{G}'_i`$ has boxes at levels 1 to $i$, with the hiding box at level 3. None is deferred, because moves depend on which chains pass.

The danger in mixing simulation with extraction is that a point written by Sim might help the adversary prove some other statement. But a transcript begins with its statement, so to reach that point from another statement takes a collision, and $\lambda_3$ has already paid for such collisions.

**Lemma 9 (simulating and extracting).** Assume (Dec) and (Fill). Add the mask calls to the slice of $`\mathsf{W}_3`$, as [graded towers](../recursion/graded-proof-towers.md) do. They are single blocks of SHAKE128 like the other calls there, so the bound on $\nu_3$ stands. Then each $\mathcal{A}$ that plays $`\mathcal{G}'_2`$ in that world yields a $\mathcal{B}$ that plays $`\mathcal{G}'_3`$, and their probabilities of success differ by at most $\zeta+\lambda_3(c)$.

*Proof.* Theorem 14 of [the page on hiding](../zero-knowledge/masked-proof-hiding.md) lets an attempt draw its masks from one hidden word and one known word. The game and $\mathcal{A}$ together form an adversary for it, with the fresh word as the hidden one and the prover's seed as the other. No hidden word is used twice, so the digests of inputs may remain real code. Up to $\zeta$, we may therefore let Sim answer Make, while everyone else calls $\varphi'$. All parties now form one algorithm on $\varphi$, and Sim makes no more calls than a prover.

The proof of Theorem 5 of [the inner protocols](../short-proofs/tower-inner-protocols.md) *places* a step of a transcript, giving it a position, once its predecessors are in the log. It lets each older call rule out one digest. Mask calls have other tags, so they change nothing there. Except with probability $\lambda_3(c)$, three things hold at every moment: placed steps have distinct digests, all steps that follow from a format's start are placed, and proofs that pass under $\varphi$ decode.

Now let a proof pass under $\varphi'$, for a format and statement that Make has not announced. Suppose that its verifier met a written point. The proof of Theorem 15 of [the page on hiding](../zero-knowledge/masked-proof-hiding.md) then gives two transcripts that differ in format or statement, meet, and read only $\varphi$ until they do. Their steps are placed and their first steps differ, so two placed steps have the same digest, which we have excluded. Hence the proof passes under $\varphi$, and decodes. So $\mathcal{B}$ samples $\varphi$ lazily, runs Sim, gives the verifier's answers under $\varphi'$, and decodes. ∎

### Back to the base ledger

The game $`\mathcal{G}'_3`$ is not quite that of Theorem 7. Its proofs speak of items, and groups may use different anchors, so the adversary can assemble one version from several releases of a plan. We check that this gains it nothing.

**Lemma 10 (mixed releases).**

- (a) In $`\mathcal{G}'_3`$, up to a collision or a zero preimage of $H_V$, $`H_{it}`$ and $H_S$, the following holds for each group $j$ of an accepted version. Each of $S_j$, and $V_j$ at an anchor of the set, either was released or has children that pass.
- (b) If honest children pass, Theorem 7 holds for the tower's N5 and Chk.

*Proof of (a).* An announced word was hashed from a released instance, and any other word is opened by its children. Argue as in Lemma 2. ∎

*Proof sketch of (b).* The proof for the base ledger uses malicious witnesses only for the flag, and to show that a version with a handle copies a release. Count mints as such witnesses, and note that Chk is just code.

Let group $j$ have a handle among $`A_{j-1}`$, $A_j$, its shown words and $`cm_{*}`$. Children would compute these words, by V2, V3, V5 and V6. So if there is no flag, $V_j$ was released. Then $`A_{j-1}`$ is a handle of the same plan, and we go around the ring. All the instances contain the version's $e$, which determines the shown words. The release of the last group gives the fee and $`cm_{*}`$. Children of $S_j$ would compute $A_j$, by S1, so $S_j$ was released too, and its item gives $tx$. So the version has the words of that release, if not its anchor, and the game's tests use only words.

Paired releases name the same chain, $\ell$ and fee, so both sides announce the same groups at the same anchors. Items, added arguments and added refusals are functions of released words and of chains, so no key gains a new use. ∎

Two more differences remain. A history proof has room for only so many reads, and a refusal for lack of room could leak the age of the inputs. And the tower derives its keys in more steps.

**Lemma 11 (reads and keys).**

- (a) In $`\mathcal{G}'_0`$, with its bound on the age of inputs, let the wallet's tests pass on the named chain. Then the history circuit has a satisfying assignment for the reads of a group, unless a nullifier is 0 or all ones.
- (b) Let $avk$ be any function of a hash $`H_{hv}(vr)`$ and of further outputs of $\Psi_4(sk,\cdot)$. Theorem 7 holds if its PRF assumption also covers the tag $hv$, the tags of $\Psi_4$ as read in Section 5, and two more kinds of key: the master under $\Psi_3$, and the seed under cSHAKE256.

*Proof.* (a) Lemma 4 of [the history proof](../sets/pruned-epoch-nonspend.md) gives an assignment for up to eight notes whose nullifiers have not been shown and are neither 0 nor all ones, if they need at most 4,095 reads in all, in trees of depth at most 14. Four inputs need at most $4\cdot 1023$ reads. A set $F_f$ has at most $2^{28}$ words, and depth 14 has room for $3\cdot 4^{14}$. The words 0 and all ones have no read, and we count them in $Q$.

(b) First replace the functions keyed by the seed and the master. Once those of $sk$ and $vr$ are replaced too, $avk$ is independent of all later keys. It enters only $ak$, which is a fixed argument of the calls under three of them. ∎

### The bound

A wallet's tests may still pass while its children fail Chk, for example because the history prover fails or never finishes, or because signing fails. Whether this happens may depend on the side. Let $`P_{\mathrm{ref}}`$ be its probability, and let $`P_{\mathrm{br}}`$ be that of the collision or zero preimage in Lemma 10.

**Statement 3 (privacy; a sketch).** Grant (Dec), (Fill) and H1–H3 for the event of a correct guess, with H3 on the larger slice. Whoever exhibits a machine with advantage $\mathrm{Adv}$ in $`\mathcal{G}'_0`$ can exhibit a last machine for which

```math
\mathrm{Adv}-2(\lambda_1+\lambda_2+\lambda_3+P_{\mathrm{br}})-2(\zeta+P_{\mathrm{ref}})\le 2Z(2\epsilon+\epsilon'+3Qp),
```

with $`P_{\mathrm{br}}`$, $`P_{\mathrm{ref}}`$, $\epsilon$, $\epsilon'$ and $Q$ taken for that machine.

*Proof sketch.* At levels 1 and 2 the wallets are just code, so the proof of Proposition 1 stands. Alternate it with H1 and H2. Then apply H3 and Lemmas 9–11, and drop the pairs of moves whose chains fail. ∎

The *proof terms* $`2(\lambda_1+\lambda_2+\lambda_3+P_{\mathrm{br}})`$ have 126.8 bits (Section 7), and $\zeta$ and $6ZQp$ do not move that figure for $u,Z\le 2^{100}$ and $Q\le 2^{128}$. The PRF term can be much larger, because the hybrid over keys multiplies it by $Z$. For illustration take $\epsilon=c/2^{128}$, as [the signer](../signing/stateless-hash-signer.md) does. Then $4Z\epsilon$ has $126-\log_2 Z$ bits, and the same value for $\epsilon'$ costs 0.6 more. With Lemma 11(b), fourteen times the number of honest hashes will do for $Z$, so $2^{39}$ hashes on each side leave 81.6 bits.

A further heuristic H6, worded like H5 for the ledger's BLAKE3 and cSHAKE256, would replace the right side by the random-oracle bound $2QZp$ of Corollary 3. There $Z$ is just the $2^{40}$ honest hashes and $Q$ also counts hash calls, so the bound reaches 1 only at $Q=2^{215}$.

That leaves $`P_{\mathrm{ref}}`$. Statement 1(a) of [the page on honest provers](honest-prover-completeness.md) sketches the bound $c\cdot 2^{-190.9}$ for the basic history prover, up to a preimage of 0 or all ones, which is negligible beside the proof terms. Its main assumptions are that devices approve, and that the programs test no more than the protocols, fill in their assignments and stop only as listed there. It also takes two more heuristics that assume their conclusions, for the hashes of the history proof and the signer. We grant neither these nor H6, and so we give no total.

The sketch does not use the soundness of history proofs, unforgeability, the secrecy of provers' seeds or the masks of the block proof. It leans hard on H3, since batch proofs prove the very calls that Sim programs. Without H3 we have Theorem 11 of [the page on hiding](../zero-knowledge/masked-proof-hiding.md), which hides only the choice of witness, and nothing that an item determines.

**What the game leaves out.** Its wallets are simpler than those of [the specification](tower-specification.md). They lack its keys for deriving randomness, its note seeds, one-time keys and checks on the device, and they do not deliver notes in memos, which reveal the number of outputs unless padded. There are no viewers, co-signers, co-payers or honest mints, and no transparent signatures, servers, upgrades or timing. Theorem 6 of [the base ledger](hash-signature-ledger.md) treats delegated proving and stolen keys, but we cannot carry it over, because it programs the hash that V and S compute. Cloned wallets would need H6 and a separate treatment of the prover's seed.

## 7. The sums, and upgrades

For each event we now add the losses of its levels and the last machine's probability of success. Each hash in which that machine might find a collision is charged the generic $c^2p/2$, and far smaller terms are omitted. The last column is $\log_2 c$, rounded down, where the sum of these ideal-model terms reaches 1, as [we compute it](../../code/systems/tower-design-end-to-end/sums.py).

| Row | Event | Sum | Bits |
| --- | --- | --- | --- |
| 1 | Inflation (E1) | $3c\cdot 2^{-132}+c\cdot 2^{-140}+3c^2p$ | 127.1 |
| 2 | Repeat, respend, twins (E2)–(E4) | Row 1 plus $c^2p/2$ for SHA-256 | 127.0 |
| 3 | Preemption (E5), false display (E8) | $3c\cdot 2^{-132}+2c^2p$ | 127.4 |
| 4 | Theft (E6), under H5 | Row 3 plus $c\cdot 2^{-126.999}$ | 126.4 |
| 5 | False value (E7), under H5 | Row 2 plus $c\cdot 2^{-126.999}$ | 126.2 |
| 6 | False value without H5, for one key fixed in advance | Row 2 plus $14.4c\cdot 2^{-128}+c^2p/2$ | 124.1 |
| 7 | The same, for any of $2^{30}$ keys | Row 2 plus $14.4c\cdot 2^{30}\cdot 2^{-128}+c^2p/2$ | 94.1 |
| 8 | Privacy, proof terms only | Twice row 3 | 126.8 |
| 9 | Privacy without $`P_{\mathrm{ref}}`$, at the illustrative $\epsilon=\epsilon'=c\cdot 2^{-128}$ | Row 8 plus $6Zc\cdot 2^{-128}$, with $Z=28\cdot 2^{39}$ | 81.6 |

Rows 1 to 5 lie a little below the 128.5 bits of one generic collision. The two low figures, in rows 7 and 9, come from reductions whose loss is multiplied by the number of keys, and owe almost nothing to the tower. SHA-256 appears because the transparent pool relies on it for N6⁺. If N6⁺ is simply granted, that term goes, and row 5 has 126.3 bits.

Rows 6 and 7 evaluate Theorem A and Lemma 7(a) of [the signer](../signing/stateless-hash-signer.md) at that page's generic values, those of a random function (its Fact 2). Row 6 is that theorem's term for one key, and row 7 lets the adversary choose the account as it goes. There $2^{30}$ bounds the number of devices times the most accounts opened on one of them, which devices do not enforce. These rows do not count the setup of that theorem's reductions, which would add $2^{-46}$ per key, or about $2^{-16}$ in row 7.

Nor do they count honest signing. At full load there are $2^{94}$ signatures, which take $2^{111.2}$ calls. The calls lie off the slices and are charged only to the last machine, so they do not move rows 1 to 5. But the reductions behind rows 6 and 7 sign for all the keys. That raises row 6 to $2^{-12.9}$ before the adversary does anything, and it passes $2^{-20}$ at about $2^{87}$ signatures in all. Row 7 is vacuous past $2^{77}$ signatures.

**With published coding bounds.** The round errors of Lemma 1 rest on our own theorems for Reed–Solomon codes. Published bounds give weaker guarantees for the same protocols, which Section 6 of [folded openings](../short-proofs/folded-tower-openings.md) computes. Wallet proofs get 37 to 39 bits per round in place of 132, if we analyze just one pair of the challenges that seed their multipliers. Lemma 6 there extends the analysis to several pairs, and gives 45 to 46. The bound of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056), with no charge for the size of the decoding lists, gives block proofs 108 bits, batch proofs 114, and the history proof its full 140. The wallet proofs' term $c\rho_3$ is in every row and then outweighs the rest, so rows 1 to 7 have 37 bits, or 45 with several pairs, and rows 8 and 9 have one fewer.

### Charging for time

The sums give every level the same $c$. In fact each reduction is larger than the machine that it runs, so each level faces more work than the one above. Theorem 5 of [graded towers](../recursion/graded-proof-towers.md), as Section 6 there applies it, sketches a bound on each size $t_i$, given $2^{159}$ bits of memory and a cap on honest work. We assume that decoding fits under that cap.

To turn gates into calls we need the price of a call, which we can only guess. Let a call cost $\mathcal{A}$ a share, 1/2 or 1/4, of the gates in the hash's textbook circuit, and count $t_0$ in BLAKE3 calls at that price. For a call off the slice, $\mathcal{B}$ pays either the same price or the higher one of an explicit in-place circuit (Section 7 of [the supplement on graded towers](../recursion/graded-proof-towers-proofs.md)). Each level is charged for the whole machine, and the bounds are added.

[We estimate](../../code/systems/tower-design-end-to-end/time_charged.py) that row 1 then reaches 1/2 between 1.9 and 8.8 bits before a generic collision search does. The first figure is for a share of 1/2 and equal prices, and the second for a share of 1/4 and in-place circuits. In these two cases the row has 126.9 and 119.9 bits. Without the cap on honest work, it has an estimated 113 to 115 (Appendix A of [the graded tower and the seal](../short-proofs/graded-tower-seal.md)).

Forgery is charged to the last machine, which has grown at every level removed. With an evaluation under H5 and a call of SHA-256 each priced as a BLAKE3 call, and with the cap, row 4 has 126.1 and 120.5 bits in the same two cases, and row 5 has 125.7 and 118.4.

### Several sets of circuits

The history proof has room for any four inputs up to 1,023 epochs old, and a chain that wants room for much older ones must change its circuits. Supply integrity concerns the whole chain from its first block, so the old circuits go on mattering. A union bound covers them all.

**Proposition 2 (several sets of circuit files).** Take $m$ sets of circuit files that are fixed independently of $\varphi$ and have distinct format constants. Let each satisfy Lemma 1, (Dec) and the inequalities of [the base ledger](hash-signature-ledger.md) that keep sums below $2^{64}$. Let all use the same hashes, tags, epochs, lag, range of values, trees, records and signer. Then Proposition 1 holds with $m\lambda_i$ in place of $\lambda_i$ at levels 2 to 4.

*Proof.* At level 1, Theorem 1 of [the short tower](../recursion/short-proof-tower.md) covers at once all circuit files that meet (i)–(iii). At the lower levels, the first claim of Theorem 5 of [the inner protocols](../short-proofs/tower-inner-protocols.md) is about one set of files and any log, so calls made for other sets are just calls. Take the union of the slices and of the $m$ bad events, and let $\mathcal{B}$ extract according to the format in use. ∎

Here is a sketch of why Sections 4 and 5 also stand. Each lemma in Section 5 of [the base ledger](hash-signature-ledger.md) uses the group size and bounds of just one version, and hashing lists of different lengths makes different calls. Statements 1 and 2 then need the heuristics granted anew for all the sets. As in Section 2, none of their circuits may interpret a program, and no circuit or interactive verifier may make a call on its own level's slice. Statement 2 needs one firmware across all branches.

With five sets, row 1 loses 0.9 bits where it reaches 1, and 1.9 bits at probability $2^{-20}$. Theorem 1 and Proposition 1 of [graded towers](../recursion/graded-proof-towers.md) remove the factor $m$ for circuit files that meet some further conditions. One of these is that each counter constant serves only one shape of history proof, and the mechanical check of Section 8 does not test it.

## 8. What remains open, Lean, tests and related work

### Open gaps

1. **The heuristics.** H2–H4, and H1 as worded, assume their level's conclusion, which for privacy includes the hiding of wallet proofs. Our formats leave wires uncommitted, like the protocols that [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) treat, so all four rest on the two properties of our circuit files in Section 2, which are not known to suffice. The first holds only by design, and at level 4 the second trusts a symbolic check outside Lean. Proposition 1 of [the short tower](../recursion/short-proof-tower.md) contrives a batch format that meets (i)–(iii) and is unsound on the real hash.
2. **A total for privacy.** The PRF terms carry the factor $Z$, and the game leaves out much of a real wallet. Lemma 10(b) is a sketch. With an unsalted history prover, we can bound $`P_{\mathrm{ref}}`$ only under two more heuristics. A salted history prover would need only terms for pseudorandomness, by the sketch in Statement 1(b) of [the page on honest provers](honest-prover-completeness.md).
3. **Correct circuits.** We assume (Dec) and (Fill). Lemma 5 of [the signer](../signing/stateless-hash-signer.md), Lemma 4 of [the history proof](../sets/pruned-epoch-nonspend.md) and the Lean below prove parts of them. That (C1)–(C9) are all the differences between the two ledgers rests on reading. That the circuits' own calls and the formats' digests stay off the slices rests on checks of the files by compiled code.
4. **The signer.** H5 is a further heuristic, and nothing enforces the limit of $2^{64}$ signatures per key.
5. **Upgrades.** Proposition 2 does not cover a change of hash, lag or signer.
6. **The transparent pool.** We take N6⁺ and the funding of deposits as given, and only the Lean below treats them. We say nothing about the safety of the public coins themselves.
7. **Time, and quantum attackers.** The estimates with time charged rest on guessed prices and on caps that nothing enforces, and we have none for privacy. [The short tower](../recursion/short-proof-tower.md) and [graded towers](../recursion/graded-proof-towers.md) have quantum bounds for removing a level. Section 6 and Appendix B of the first nest them down this tower, partly by sketches and with the reductions' time charged. Given quantum RAM, caps on checking, one block proof made per block and two guessed prices for a call, they estimate 55.9 to 62.3 bits for supply integrity at 100 payments per second, counting all the attacker's gates in Keccak calls. For an attacker who calls the ciphers inside the hashes, the bound is already $2^{-8}$ at the higher price and $2^{-3}$ at the lower when it spends next to nothing. Under that load the bound on theft is vacuous or nearly so unless every level is masked, and even then it is vacuous for such an attacker at the lower price. With relay rules in place of the caps, 32 attempts at a block proof per block and 6.7 payments per second, [the graded tower and the seal](../short-proofs/graded-tower-seal.md) finds from vacuous to 54 bits for supply integrity, and a vacuous bound on theft. [Chapter 12](../../12-quantum-proofs.md) says how far classical proofs lift.
8. **Losses that are no event.** A host may supply a false address, enrollment or change key. A screen may display less than we assume, notes may be stranded, one run may be mined on two forks, and a retry may pay twice. None of our events sees these. Nor do they see the faults in the rules for shared accounts (Section 19 of [the specification](tower-specification.md)). We also do not treat liveness (beyond the two remarks below), forks, finality, undoing blocks, validators that join late, light wallets or checks on memos.
9. **Other uses of secrets.** No rule ensures that a seed keys nothing beyond the uses in Section 5, or that the transparent pool derives $lz$ as Lemma (further uses) asks. Nor does any rule enforce what is asked of provers' seeds and of block provers.

We do have two pieces of liveness. Unless (E5) or (E6) holds, N4 blocks a waiting version only after a use of its $id$ or an approved spend of one of its inputs, at some displayed value, where corrupt seats count as approving. That holds up to the sum in row 4, under H1–H3 and H5. With (E7) in place of (E6) the value is the true one, up to the sum in row 5, under H1–H5 and N6⁺. Both leave aside expiry, upgrades and censorship. And Statement 2 of [the page on honest provers](honest-prover-completeness.md) sketches a bound on the failure of honest proving for admitted inputs, under the six rules of its Section 6, its heuristic (HS) and its assumptions (Rows) and (T).

### Lean

The results of this page are not in Lean, but several things near them are.

*Circuits.* [The tower's machine checks](proof-tower-machine-checks.md) derive condition (ii) at each level from one mechanical check of the circuit files ([Lean](../../lean/systems/proof-tower-machine-checks/)). The theorems take that check as a hypothesis. Our files pass it in [a compiled run](../../code/systems/proof-tower-machine-checks/), so for them the result trusts compiled code. The theorems give no sizes for the decoders, and at level 4 they merge (i) with (ii), with a list of assignments in place of the extractor. They concern Lean's own relations and long forms. We match these to the inner protocols, as the second sentence of (Dec) requires, only by reading, and Lean's batch protocol omits one refusal. Toward (Fill), they show only that Lean's relations for wallet and history proofs have a member for each true statement whose children pass Lean's own checks.

*Ledgers.* Given witnesses, Lean proves Theorems 1–5 of the base ledger, and it has an untimed variant of Theorem 7 ([Lean](../../lean/systems/hash-signature-ledger/)). For the tower's ledger, `Safe.bytesQuad` and `whole_N` come close to most of Lemmas 2–8, given witnesses and N6⁺ ([Lean](../../lean/shared/recursive-ledger/)). In the same folder, `lane_break` derives N6⁺ and the funding of deposits, up to a collision or a zero preimage of SHA-256. It assumes the transparent pool's own tests and the rules of issuance, and that both pools start empty. Short chains inside the first epoch meet the hypotheses on the shielded pool with the real hashes, at the recursive design's settings (`ledger_std`, `endQuad_std`). The other instances have toy settings or a model hash. Lemmas 5(a), 9, 10 and 11(b) have no counterpart for the tower's ledger.

*Levels.* Lean also bounds the loss at each level, with larger collision terms than ours at levels 2 and 3 (Section 9 of [the inner protocols](../short-proofs/tower-inner-protocols.md)). At those levels it models the whole cipher as ideal. For Keccak-f that suits only supply integrity, because once honest parties hash, the inner states of their sponge calls can be aimed at the slice. In place of H1–H4, `FinYBase` joins the top three levels by an untimed knowledge assumption on one program's log of calls. That assumption is false for a program that replays others' proofs or hashes privately, and we do not use it (Sections 5 and 8 of [the short tower](../recursion/short-proof-tower.md)).

### Tests

We ran [small tests](../../code/systems/tower-design-end-to-end/) on a model of the ledger with ideal primitives and toy sizes. Random walks with malicious moves raised no alarm with an anchor for each group (Lemma 3) or with mints (Lemma 5). Nor did they violate Lemma 7 with V1, V4, V7, V8, N3, N4 and N6 switched off. Each of eight weakened rules, tried as controls, did raise alarms. The walks do not count alarms on pruning, on liveness, or on two guarantees of accounting that Section 4 leaves behind (value in groups that no device saw, and Corollary 2). Those with mints also leave out two monitors of supply that know nothing of mints, and check instead that the pool covers all credited notes. The twin of Section 5 burns its 20 in this model once V8 is off.

To see what is lost by looking only at visible events, we replayed the attacks from Part 5 of [the ledger's supplement](hash-signature-ledger-games.md), each of which runs against the model with one rule weakened, or two. Monitors that read no witness catch 106 of the 118 cases. Of the other twelve, seven leave an honest wallet unable to spend a note that it credits. In three, a clause of D2 is missing and a signed range feeds a hidden output. In one, $cm$ omits $\kappa$ and the payee is swapped after approval. In the last, $mk$ omits $ak$ and a thief shows the nullifier on a fork, under its own key. The monitors miss that one only because they watch one chain; on the fork itself it is (E6).

In 51 small plays of the privacy game, the two sides always had the same distribution. So they did in 45 more where mining skips most of its checks, on which privacy should not depend. Only 16 of these 96 plays have more than one possible view. The adversary may mix groups across releases, as in Lemma 10(b), but does so in only a few of these plays. In a toy of Lemma 9 with short digests, a verifier on a new statement met a written point only after an event that $\lambda_3$ counts.

### Related work

The closest work is that of [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646), who also ask how to set parameters for hash-based recursion. They propose the conjecture that attacks on it are no better than attacks on an ideal scheme that is not succinct (their Section 2.3). That is one conjecture for any depth, where we take a heuristic for each level and keep the real proofs. Our wording follows [Rogaway](https://eprint.iacr.org/2006/281), who states theorems about unkeyed hashes as explicit reductions. H1 comes with such a reduction only for black-box machines, and H2–H5 come with none.

[Chiesa, Ojha and Spooner](https://eprint.iacr.org/2019/1076) build recursion on a real hash. [Hall-Andersen and Nielsen](https://eprint.iacr.org/2022/542), like [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728), show what stands in the way of doing so with a random oracle. Our boxes resemble the ideal functionality of [Chiesa and Fenzi](https://eprint.iacr.org/2024/724), who prove that the standard hash-based arguments are universally composable in the random-oracle model. [Abdolmaleki, Campanelli, Dao and Khoshakhlagh](https://eprint.iacr.org/2025/2037) study extraction beside simulated proofs under recursion, and [Fiore and Nitulescu](https://eprint.iacr.org/2016/112) study it beside a signing oracle.

The ledger's games descend from those that [Ben-Sasson et al.](https://eprint.iacr.org/2014/349) defined for Zerocash. Ledgers that rest on extraction through recursion have been designed by [Bowe et al.](https://eprint.iacr.org/2018/962), by [Chen, Chiesa, Dauterman and Ward](https://eprint.iacr.org/2020/1522), and by [Nick, Eagen and Linus](https://eprint.iacr.org/2025/068).
