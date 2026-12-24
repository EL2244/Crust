# The lattice-node design: Tachyon's architecture on lattice folding

In [Tachyon](../../01-tachyon.md), a payment's proof has a life of its own after it leaves the wallet. Anyone can merge it with other proofs, take it out again, move it to a newer state of the chain, or rerandomize it. All of this is done by folding commitments on elliptic curves. Curves also show that a payment balances, and let a validator check a signature without learning whose it is. Tachyon's documentation names two ideas for a post-quantum upgrade: folding over lattices, and checking signatures inside the proof. How much of the architecture can we keep if we follow them?

A large part survives, given one additional idea. With balance and signatures moved inside the proof, we break a payment into a few *facts*, each true or false independently of the rest. Every proof then holds one polynomial, with the hashes of the facts it vouches for as its roots. Merging two proofs means multiplying their polynomials. Removing a payment means dividing, and division calls for no safeguards, since what is left of a set of true facts is still true.

On this idea the *lattice-node design* builds a complete shielded ledger, placing a Module-SIS folding scheme at every node of its proof tree. The *reference payment*, which has two inputs, a payee and change, is proved by our [prototype](../../code/systems/lattice-node-design) in about 0.2 s on a single core. The wallet uploads a 286 kB proof, and the proof kept in a block is about 84 kB. Our [estimates](../../code/shared/tachyon-sizes) for Tachyon put everything the wallet uploads for such a payment at 7.0 kB and the proof of a merged block at 17.7 kB.

With the witnesses behind the accepted proofs in hand, we prove two things, for one chain with no upgrade. Creating value in the shielded pool or spending a note twice requires breaking the hash or a lattice commitment. Theft from an honestly made account requires one of those breaks, a forged signature, or stolen keys. The core of these proofs is formalized in Lean, for a model of the circuits with abstract signatures. We also prove that a witness, or a solution of a lattice problem, can be extracted from one interactive step of the fold, given that the circuit states the verifier's checks, which two programs test. That this extends to recursive proofs is an assumption, as is customary. A bound in bits also needs a cap on the depth of the recursion. The design's *ranked profile* imposes such a cap, restricting rerandomizing and unmerging at about the same proving time. Under it, granting the extraction assumption at a stated error and cost and two assumptions on the final proof, with ideal hashes, hard lattice problems and unforgeable signatures, our bound against classical attackers yields 107 bits for spend authority. For the supply it yields 78 bits if the attacker has $2^{30}$ roots on the chain, and 68 at $2^{40}$. The *default profile* leaves those operations unrestricted, assumes that extraction terminates, and comes with no such bound. On privacy, the central piece is in place: a proof that hides its witness under stated hypotheses. A theorem for the design as a whole is an open problem.

## Stamps as sets of facts

A Tachyon transaction is a *bundle* of *actions*, each of which spends a note or creates one. The values that an action publishes, such as nullifiers and note commitments, are its *tachygrams*. A *stamp* is a proof together with the actions and tachygrams that it covers. It is made at an *anchor*, a digest of the chain up to some block. Signatures and balance are checked outside the proof, on curve points.

We replace all of those points by one 32-byte hash per action. To see how, suppose that Alice spends notes worth 5 and 4 and pays Bob 6. She sets aside the remaining $w=3$ for her change and the fee, and allows a fee of at most 0.02. Her transaction has four *positions*: two spends, an output, and a *fee slot* that holds $w$. For each position it lists a *descriptor*

```math
a=H(\theta,\mathsf{id},\mathsf{au},v).
```

This commits to the value $v$, to an identifier $\mathsf{id}$ of the note, and to a digest $\mathsf{au}$ of the keys that must approve. The blinder $\theta$ hides all three. The list $(a_1,a_2,a_3,a_F)$ goes into the *sighash* $m$, the digest of the transaction that Alice signs.

Some things are left unsigned on purpose: each action's two tachygrams $`(\mathsf{tg}_0,\mathsf{tg}_1)`$, the exact fee, the commitment $`\mathsf{cm}_F`$ to the change note, and the height $x$ at which the transaction expires. Filling these in gives a *version* of the payment, and one signature can serve many versions. A version of Alice's payment has five roots: one for each of the three actions, one for the fee and one for the bundle.

```math
d_i=H(a_i,\mathsf{tg}_0,\mathsf{tg}_1,x),\qquad f=H(a_F,\mathsf{fee},\mathsf{cm}_F,x),\qquad b=H(m,D,\mathsf{vbal},4).
```

Here $D$ is a digest of the list and 4 is its length. The public balance $\mathsf{vbal}$ is the value that leaves the shielded pool besides this fee. Each use of $H$ has its own tag, and each root stands for a fact.

- The root $d_i$ says that $a_i$ is a valid spend or output with these tachygrams.
- The root $f$ says that the fee is within the signed cap, and that the change note holds $w$ less the fee. At a fee of 0.01, that is 2.99.
- The root $b$ says that every descriptor in the list opens, that the keys named in it have signed for it under $m$, and that the values balance: $5+4-6-3=\mathsf{vbal}=0$.

Our stamp is just an anchor and a polynomial, with a proof that every root stands for a fact that is true at that anchor. Alice's polynomial is

```math
(X-d_1)(X-d_2)(X-d_3)(X-f)(X-b).
```

A validator hashes the five roots from the transaction, multiplies them out in this way, and checks the proof against the result.

Why is it safe to prove the facts separately? Suppose that Alice tries to prove her first spend at its true value of 5, and the balance as if it were 50. Both facts open the same descriptor $a_1$, so she would have to open one hash in two ways. The descriptors are the only link that the facts need.

![One payment as five roots. The action roots, the fee root and the bundle root are proved separately and multiplied into a stamp. Stamps merge into an aggregate, any subset of which is again a stamp. The validator hashes the roots and checks one final proof.](figures/lattice-node-design-1.svg)

Much of Tachyon's workflow now comes with little further effort.

**Anyone can merge and unmerge.** A polynomial has room for 8,191 roots, or 1,638 reference payments. An aggregator can also keep any factor of it, which we call a *cut*, and so drop transactions that have been mined or have expired. It needs to know the roots, but needs no proof for the part that it drops. Once a merged stamp covers a transaction, the transaction is *stripped* of its own.

**Anyone can move a stamp forward.** Only spends depend on the anchor, and their facts stay true at later anchors. So anyone can *lift* a stamp to a newer anchor, where it can merge with the stamps made there.

**Signing and proving come apart.** The roots $d_i$ and $f$ never read a signature, so they can be proved before or after Alice signs. The root $b$ never reads an anchor, a tachygram or the fee, so one proof of $b$ serves every version, up to a deadline hidden in the descriptors. Joining the two halves is an ordinary merge, which even a *stranger* can do, someone who shares no secret with the wallet.

**Stamps carry no set of tachygrams.** The tachygrams are in the transactions already. Validators themselves make each block's note commitments and current nullifiers the roots of polynomials, and put lattice commitments to these under the anchor. A spend shows that its note is one of those roots.

**Several payers can share a bundle.** Each proves the part of $b$ that covers their own positions. A part would show its net value to whoever joins the parts. So each pair of payers uses a KEM to agree on a random *pair pad*, which one of them adds and the other subtracts. The proof keeps a tag for every pad added as a root of one polynomial, and a tag for every pad subtracted as a root of another. It can close only when the two polynomials are equal, so the pads cancel, and none of this reaches the chain. Theorem J2 of Appendix F shows that the pads hide the honest payers' values, up to their sum, from a coalition fixed in advance that does not prove or sync for them and holds none of their accounts' keys. It assumes that proofs hide their witnesses, that wallets keep the rules of Appendix B on sending, refusing and randomness, and that the users compare a digest of the session out of reach of whoever relays their messages. It makes further assumptions about the simulator and the session keys, and lists what else the coalition learns.

## The fold

Tachyon's proof system is called Ragu. In its place we use [a lattice merge proof](../recursion/lattice-proof-node.md), with several changes that Appendix A, Section 1 lists. We call the result *the fold*.

A Module-SIS commitment to a *column* $s$ of small integers is $As$, for a public *commitment key* $A$. This is linear, so a prover who has committed to many columns $s_j$ can answer for all of them at once. Given small random challenges $c_j$, it reveals $z=\sum_jc_js_j$. The verifier checks that $z$ is short, and that $Az$ is the same combination of the commitments. The next prover cuts $z$ into bytes, which are small again, and takes those among its own columns. So the norms do not grow with depth.

Each *recursive step* commits to 31 columns, proves with two sumchecks that they satisfy its circuit, and does one fold. That circuit checks up to two earlier proofs, called its *children*, and applies one of the design's 27 rules, for instance "multiply the children's polynomials". We also say "step" for one of these rules. Each step runs in about 50 ms. Our proofs are large because a step's proof must carry the $2^{17}$ entries of $z$.

The commitments and the circuit both work over the same field, the field modulo the smaller Pasta prime, which is 255 bits long. This lets the circuit operate on commitments directly, and one field element is enough to hold a hash value. We derive challenges and hash facts with the same $H$, a sponge over this field that uses the Poseidon permutation of [Grassi et al.](https://eprint.iacr.org/2019/458).

| In Ragu | Here |
|-|-|
| A merge step | A recursive step, whose rule has room for 1,432 constraints and 52 Poseidon permutations |
| Polynomials carried by a proof | Two with 4,096 coefficients each, or one with 8,192 |
| A Pedersen commitment to a set, and its hash | A Module-SIS commitment, and its *name*: a second SIS map shortens the commitment, and $H$ hashes that digest to one field element |
| Rerandomization | Two steps, described next |
| Compression | A hash-based final proof |

The vector $z$ gives away information about its columns, so a proof cannot leave the wallet as it is. To *release* it takes a pair of steps. The *blinding step* applies an ordinary rule under masks, and nobody but its maker sees the result. The *masking step* verifies that result, and hides its own $z$ by rejection sampling. Anyone can rerandomize a proof by releasing it again, with a rule that changes nothing.

A release has 497 kB. One more step, which is public and many of whose columns the receiver can recompute, brings it down to 286 kB. This *slim form* is the mergeable proof that travels. For a block, a fresh release is instead compressed into a BLAKE3-based *final proof* of 83 to 85 kB, which cannot be merged again.

Because hashing is inexpensive in this circuit and there is no curve arithmetic to prove, one step can carry out several jobs. The reference payment uses four steps. Step one proves both spends. Step two checks the signature, the output, the fee and the balance, and doubles as the blinding step. Step three masks, and step four produces the slim form. Fusing jobs in this way accounts for most of our speed.

### A refusal can leak

The blinding step cannot retry its challenges, because a challenge picked to suit its secrets would say something about them. So it first tests that the entries of its columns are spread evenly enough over the frequencies for $z$ to come out short, and it refuses to run if they are not.

The check itself opens an attack on the design. When a payment is made jointly, some of the entries are supplied by a co-payer's descriptors, and the co-payer is free to pick descriptors whose entries spike at a single frequency, driving the test right to its threshold. Whether the wallet refuses at that point hinges on its secrets, and the co-payer observes the result. Supplying 20 descriptors of this shape made the test refuse in [all 18 runs](../../code/systems/lattice-node-design/tests/steering.out) of our prototype. Scaled down to sit at the threshold, they made it refuse in about two thirds of 480 runs.

The repair is to use *column pads*: fresh random polynomials that are added to a step's columns before commitment, and subtracted again when the columns are read. With them, the same attack caused no refusal in 18. Theorem RF of Appendix C bounds the probability that a wallet's private data causes a refusal by about $2^{-136}$ per release, for up to 16 co-payers and the Poseidon variant of the signature, described next. Computational terms come on top of that figure. The theorem needs the hypotheses under which a release hides, a secret key for the pads, tests on the data that a wallet receives, and a model of floating-point rounding. For the private steps before the release, it also models the hash and the commitments as random. A second try with new pads still takes time, so the wallet must hide its timing too.

## Spend authority without a randomized key

A spend in Tachyon shows a randomized key and a signature under it. Ours shows neither. The *device*, which holds the user's seed, displays the payment. On the user's *approval* it signs the sighash, together with a mask that marks the positions it displayed. The *host*, the untrusted computer that drives the device, then proves that the signature verifies under the key committed in those descriptors. The release hides both the key and the signature.

We sign on the lattice of ML-DSA-87, and the lattice part of verification turns out to be cheap. Its range checks go into columns of bits that the recursion leaves idle. Our field has the roots of unity that turn a product of polynomials into 256 pointwise products, and it is wide enough to pack four rows of the verification equation into one. The equation has eight rows, so it takes $2\times256=512$ constraints. For this the public matrix must be a constant of the circuit. So all keys share one matrix seed, which departs from key generation in FIPS 204.

What remains is the hash that makes the signature's challenge. The *standard variant* keeps signing and verification exactly as in FIPS 204, and pays two more steps for SHAKE. The *Poseidon variant* makes the challenge with Poseidon, as [Policharla, Westerbaan, Faz-Hernández and Wood](https://eprint.iacr.org/2023/414) do in zkDilithium. Our circuits hold one variant or the other, and our figures are for the Poseidon variant unless we say otherwise.

| | Standard variant | Poseidon variant |
|-|-|-|
| Steps for a signature | 3, and 4 for each further signer | 1, which the balance check can share |
| Proving after approval | 0.34 s | 0.16 s |
| Each further signer adds | 0.19 s | 0.06 s |
| Permutations on the device, per approval | 40 Poseidon, about 250 Keccak | About 73 Poseidon, 170 Keccak |
| The device's reply | 4.6 kB | 4.6 kB |
| What we assume unforgeable | ML-DSA-87 with a shared seed | This variant, with the concrete hash |

The prototype [counts the permutations](../../code/systems/lattice-node-design/device_costs.out). For the standard variant, our [rough estimate](../../code/systems/lattice-node-design/signature_bounds.out) on a Cortex-M4 with the matrix held in flash is 23 to 38 million cycles per approval, counting a second pass over the signature as a fault check. We put the Poseidon variant at 27 to 45 million per pass, with 12 to 19 million more for a self-test that runs once per session. Missing from these figures, and from the permutation counts, is one KEM encapsulation.

A $t$-of-$`n`$ account simply provides $t$ independent signatures, under keys taken from a list of up to 16. No key ceremony takes place, every signer approves just once, and the chain carries no extra bytes. Each member contributes a secret to the account's record, so rebuilding the record takes all $n$ seeds, and the members have to back it up.

We lose part of [signing and proving in either order](../../goals.md#r6). A Tachyon signature just sits next to the proof, so all the proving can be done first. Here some of the proving has to wait for the approval, and be done by someone who sees the public key. A delegated prover could link every transaction that it serves, so the prover is normally one of the account's own hosts. After $b$ has been proved and released, a stranger can check it and join it to the other roots in 0.23 s.

## Old notes and stateless wallets

Tachyon lets validators [forget old nullifiers](../../05-sets.md). Time is cut into *epochs*, here of 4,096 blocks or 3.6 days, and nullifiers *evolve*: a note has a different one in each epoch. Validators check only a recent window, and the spender proves that none of the note's earlier nullifiers ever appeared. Extending that proof as epochs close is called *sync*.

In our design a version's epoch $e$ is read from its expiry $x$. A spend publishes the note's nullifiers for epochs $e$ and $e+1$, and proves that those from the note's birth through epoch $e-2$ never appeared. The validators' window covers the rest, so a *new* note, born in epoch $e-1$ or $e$, needs no sync. Since the epoch does not depend on the anchor, a stamp can be lifted across the end of an epoch.

A version can be mined only in the 128 blocks up to $x$, however it is lifted. To outlive $x$, the payment must be *renewed* with new action and fee roots. That needs no new signature, but it does need the openings of the descriptors, which the host keeps in a throwaway file. By default the approval outlives its first version by 128 blocks.

We aim at a [*stateless wallet*](../../goals.md#r39), whose files are only a cache and may be lost, copied or rolled back. Such a wallet cannot be relied on to notice repeats, so two rules give that job to consensus.

- A note is a commitment together with the epoch that created it. Consensus makes this pair unique, and the nullifiers are derived from the pair. So a payer cannot send two notes that share their nullifiers.
- An output's tachygrams are its commitment and a *pad*, which is a hash of $\theta$ and $\mathsf{au}$. The pad is also an input to the commitment. So nobody outside the account can block a pending payment by copying its output: only a bundle that the same account has approved can publish either value as a tachygram.

### Proving that a nullifier is absent

At 100 transactions per second, an epoch records over a hundred million values. Following Tachyon, *residue evidence* sorts them into buckets. A value $y$ goes left or right according to whether $y+R$ is a square, for an offset $R$ that changes at each level. The splitting continues until each bucket fits in one polynomial. To show that a nullifier is absent, we follow its path and show that the polynomial at the end does not vanish on it. An *evidence builder*, who can be anyone, proves once for everybody that the sorting is right.

Graeffe's identity gives each split a short proof. Suppose that every value $y_i$ on one side has $y_i+R=r_i^2$. Separate the even and odd powers in $`\prod_i(Y-r_i)=u(Y^2)+Y\,v(Y^2)`$. Then

```math
u(X+R)^2-(X+R)\,v(X+R)^2=\prod_i(y_i-X).
```

Conversely, if a polynomial of this form vanishes at $y$ and $y+R$ is not a square, then $u$ and $v$ both vanish at $y+R$, and $y$ is a double root. Barring a collision, the consensus rules keep a value from being recorded twice in one epoch, so there are no double roots. Exhibiting $u$ and $v$ therefore shows that no non-square has strayed onto this side. With a similar identity for the other side, one step can merge two buckets and prove both halves of their split. We [compute](../../code/systems/lattice-node-design/models/builder_network.out) that building the evidence costs about 1 ms per payment.

### Two ways to sync

In *mode W* a wallet downloads each epoch's whole *evidence file* and proves locally. In *mode C* it sends its nullifiers for closed epochs to a *sync service*, which returns a proof. Both modes use the same circuits, neither puts funds at risk, and a payment's bytes do not show which was used.

| At 100 transactions per second | Mode W | Mode C |
|-|-|-|
| Download | 4.2 GB per epoch | 0.3 MB per note and session |
| Proving per note, to catch up on a year | 3.7 s | Wallet 0.15 s, service 3.7 s |
| Proving per note, to stay current for a year | 12 s | Wallet 9.7 s, service 23 s |
| What servers learn, beyond the released versions | The times, ranges and mode of the wallet's sessions | Also the number and lifetimes of its notes, links between its sessions, links to its transactions after a dropped version, and whether it owns an address that they pay |

We [measured](../../code/systems/lattice-node-design/times/tables.out) the times over 103 epochs. To catch up in mode W, a wallet also spends 2.7 s per year on steps that all its notes share. The last row is a summary of Theorem E4 of Appendix E (windows and sync). The theorem assumes complete scans, one verifying key, chains that differ only in their last 128 blocks, secure PRFs, and binding hashes and commitments. Its other hypotheses are that no key of the wallet and no view of its provers is exposed, that releases hide and are efficiently simulable, that refusals are rare, that a restored or cloned wallet draws fresh randomness, and that the hashes of notes' secrets are jointly pseudorandom. It also caps the number of live notes, and payers can push a wallet beyond any cap. It is silent about timing, and we outline a fixed wait in mode W to handle that. A cap of 1,000 notes puts this wait at about 10 minutes for one epoch. Proving accounts for 4.7 of those minutes, and the others leave time for retries.

Here is how a dropped version gives mode C away. Alice releases a version that spends two notes. It is dropped, and she pays again at once with only the first. Later her wallet, which remembers none of this, asks the service about the second note's nullifier for that epoch. The service saw that nullifier in the mempool, beside the one that was then mined, and so it can tie her session to her transaction. [The barriers to stateless sync](../sets/memoryless-sync-barriers.md) prove this link, as their Theorem S, in a model where a stateless wallet looks up, in the background and in the clear, values that its versions also show.

Both modes share two further costs. The first is a wait. If evidence is late, only new notes can be spent, and any payment then reveals the age of its notes. So all wallets wait until the evidence has been served, whatever they spend. Builders have almost an epoch to supply it, but they are unpaid, and consensus does not enforce the wait.

The second is a scan. We take delivery from [the cell design](cell-design.md), a hash-based design of ours with static nullifiers. Each payment carries one KEM ciphertext and no lookup tag, so a wallet tries to decrypt every payment. At 100 transactions per second it reads 76 GB per epoch, beside which a sync service saves only the 4.2 GB.

### Evidence without a builder

One variant, *profile N*, has validators sort each closed epoch's values into a Merkle tree (the *epoch tree*). A proof of absence then amounts to a path to two neighbors. There is no builder to wait for, and upgrading the circuits does not mean proving evidence again. By [our computation](../../code/systems/lattice-node-design/sync_costs.out), a note costs 2.2 core-seconds a year at 100 transactions per second, paths included. One catch-up with residue evidence, by contrast, costs 3.7.

The burden passes to every validator. A load of 100 transactions per second costs each of them an extra 9 to 21 µs per payment, over and above 62 µs, along with 5 GB of extra state. Light wallets have no means of checking that the tree is correct. A locally proving wallet has to buffer 6 GB, or else download an epoch's values a second time. Restores and sync services cannot do without an unpaid archive, and that archive gains 0.4 TB a year. Setting aside a fixed allowance to bring the notes up to date would make a payment longer by the time of three steps.

*Profile N+* uses a hash tree to prove a note's inclusion as well. Doing so removes lattice commitments from the consensus state but imposes a cap near 3,300 transactions per second. The prototype implements [the steps](../../code/systems/lattice-node-design/node/steps_gaps.h) and both profiles' trees, and Appendix E outlines the wallet's schedule.

## Retries, release time and relay

The specification has three more rules, which Appendix F analyzes on paper and in models, and which the prototype does not implement.

### Paying once

A wallet that has lost its files may not know whether its last payment is still pending. If the user tries again with other notes, both payments are valid, and the payee is paid twice.

The pad makes a fix possible. Validators already reject a repeated pad for at least an epoch, and a pad can be published only with the account's approval. Accordingly, *rule TK* derives a payment's pad from a short *code* that the device displays. A retry names the same code and therefore gets the same pad. The code also designates a range of heights, and the device checks that the payment's deadline falls within that range. Hence every attempt expires while the validators still remember the pad.

If the devices are honest, a chain then executes at most one payment for any given account and code, regardless of what the hosts and their clones do. Theorem 1 of Appendix F (retries) states this. It holds given witnesses, in the absence of collisions and forgeries, and its argument about heights is proved in Lean (`code_once`). When the hosts are honest and hold the same notes, the guarantee can extend beyond the end of the code's range. In the reference payment, the rule adds 12 bytes. It also requires the circuit to keep the deadline within 2,047 blocks of the expiry. The prototype binds a retry to the inputs of the first attempt instead, and its default build allows two epochs. Under that range [one pad pays twice](../../code/systems/lattice-node-design/tests/deadline_range.out), and under the narrow range, which is a build option, it does not.

Rule TK protects a retry only if the retry knows its code. Any other retry can cause a double payment while the first attempt remains live. With default settings, that is 118 to 181 blocks after release, including the wallet's single renewal and provided that strangers cannot renew it. A clone that keeps renewing the first attempt keeps it alive until its deadline. That is at most 245 blocks after it was built, or 1,333 for a shared account, or 1,920 if the deadline was raised. [A simulation](../../code/systems/lattice-node-design/models/retry_rule.out) that wipes, clones and rolls back the hosts traces every double payment to a retry whose code was never named or had been lost, or, under one option of the rule, to an override.

The rule also has a price in privacy. If the first attempt's notes have meanwhile been spent elsewhere, repeating its pad links the retry to that other payment. The wallet must accept the link, or wait up to about 2,300 blocks. For a later attempt's notes the wait [can be longer](../../code/systems/lattice-node-design/waits.out): up to 2,357 blocks, 3,445 for a shared account, and 4,095 if the deadline was raised. Two hosts that retry on different notes, unaware of each other, are linked in the same way.

### Hiding how long a proof took

Some wallets have more to prove than others, and the age of a transaction's anchor on arrival could show it. So a wallet first proves everything that needs no anchor. It then begins a *round*: it picks its anchor, proves the rest, and sends the reference payment exactly 2 s after picking. If it overruns, it begins another round. This order costs one more step. A host too slow for 2 s must prove for two anchors.

An observer who knows only roughly when the payment began then learns little about the work from the anchor, the expiry and the sending time. Theorem 4 of Appendix F (retries) shows that the statistical distance is at most the expected absolute difference in delay divided by the length of the window the start may fall in. The theorem assumes that the start is uniform over that window even given the blocks, reads and requests that the observer sees, that the wallets' rounds have one length, that the work and its success depend neither on the start, nor on when blocks arrive, nor on the anchor, that wallets all see new blocks with the same lag, and that no earlier roots are reused. A payee at a till, a light server, a delegated prover or a co-payer, though, does know the start, and can pick out a threshold account from the delay.

So proving time is not latency. Proving before the approval makes the parties independent, but it does not get the payment out sooner. Roots proved early keep for at most 8 blocks anyway, because all wallets send at a common anchor, which moves every 8 blocks.

### Relay

Free cuts and merges are awkward for a mempool. If relays gave up single payments for an aggregate that covers them, a stranger could reshape their mempools at no cost. So under *rule SV*, relays gossip only single payments. Aggregates are just a cache, fetched by the *block prover*, who makes the block's final proof.

For one relay we show, with parts of the argument only sketched, that strangers can evict or delay a payment but cannot shut it out with a conflicting entry, or make the mempool accept the same entries again and again for free. Provided fetching is held to budgets, whose sizes we leave open, a relay lets in at most a few entries per mined position and a few per funded note every 64 blocks, setting aside deep reorganizations and restarts. A bound per fee paid that holds at every relay is open, as is any theorem on saturation or privacy.

The rule's main price is memory, [6 to 8 GB](../../code/systems/lattice-node-design/waits.out) per relay at about ten payments per second. Miners must also prove, or hire someone to. Our rule has only three fee levels, so a flood that fills blocks at the highest, four times the base fee, cannot be outbid. And gossiping single proofs stops scaling near 300 transactions per second.

## What it rests on

### Funds

The argument for *supply integrity* (no value is created) and *spend authority* (only approved spends pass) has four layers. Appendix B develops them.

**1. From witnesses to funds.** Suppose that every accepted stamp comes with the whole tree of steps behind it, witnesses included. Take one chain with no upgrade, and suppose that the run exhibits no hash collision, no preimage of zero, and no solution to either of our SIS problems. Then every root of every accepted version is true (Theorem F). It follows that no note is spent twice (Theorem D), and that the shielded pool's public total equals the value of its unspent notes (Theorem S). A spend from an honestly made $t$-of-$`n`$ account also carries valid signatures under $t$ of its keys (Theorem A). So unless the attacker holds $t$ keys, a device approved the spend or a signature was forged. To bound the total supply we also assume the rules of the transparent pool.

Theorems F, D, S and A are proved [in Lean](../../lean/systems/lattice-node-design) as `main_facts`, `Accepted.no_double_spend`, `main_supply` and `main_authority`, with four `authority_` theorems for the cases of Theorem A. The formalization uses a model of the steps with residue evidence. That model was matched against the code by reading, and it assumes that a name determines its set. Its signature scheme is abstract. Unforgeability, distinct keys in a policy and a sighash that binds the transaction are hypotheses. The hypotheses are jointly satisfiable: `pasta_instance` gives an instance over our field that includes Alice's payment, and `long_run` takes a joint payment through all but three of the model's rules that hers does not use.

**2. Extraction for one proof.** In Section 3 of Appendix G (slim form), we prove that an extractor exists for a single step with interactive challenges. The extraction error is at most about $2^{-134.6}$ plus the advantage of a single solver against the SIS problems. This result generalizes Theorem C″ of [the lattice merge proof](../recursion/lattice-proof-node.md) to cover all our modifications. It requires the circuit to express the verifier's checks, a property that two programs test on the prototype's tables. It also requires that no prime ideal above the modulus has a short nonzero element, which an exhaustive search checks. We analyze the final proof in the random-oracle model under two assumptions, one on how it fits our circuit and one on how it is compiled. Those tests and a reading of the code are all that tie either argument to the prototype.

**3. Through the recursion.** A step computes its children's challenges inside its circuit, which takes it out of the random-oracle model ([Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728); [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118)). The extractor above also reruns the prover, at a cost that grows exponentially with depth. So we assume that a step's witness can be extracted quickly, even from an attacker who can ask for signatures. This is *Assumption X*. What Theorem T adds to it is that a violation can be traced down single paths of the tree, so the bound pays for the tree's depth and not its size.

**4. Termination.** Those paths must end. A rerandomized proof has the same statement as its child, so nothing visible rules out an endless chain of them. The default profile assumes that extraction terminates, and so has no numerical bound. The ranked profile gives each proof a public *rank*, which must fall from parent to child wherever nothing else marks progress. [This provably limits the depth](../recursion/lattice-node-stamp-rule.md), to $2^{24.6}$ at our parameters. The price is that a proof on the network can be rerandomized or cut only as part of a lift, a larger merge or a block proof.

For the ranked profile we can [evaluate](../../code/systems/lattice-node-design/counts.py) Theorem T, granting Assumption X with an error of $2^{-134.6}$ per hash permutation and an extractor that costs $2^{14}$ permutations per step. We say that a bound gives $k$ *bits* if it reaches 1/2 at $2^k$ work. Spend authority gets 107 bits. The bound for supply integrity is much weaker, because it takes a union over the attacker's roots on the chain. It gives 78 bits at $2^{30}$ roots and 68 at $2^{40}$, and even for an idle attacker it never falls below $2^{-31}$ and $2^{-21}$. The work includes all honest work since setup, mining among it (Appendix B, Section 6).

These figures are what the argument guarantees with ideal hashes and hard lattice problems, and they are not the costs of attacks. They cover only the Poseidon variant with residue evidence. That variant asks one permutation to support both extraction and unforgeability, and we know of no model in which both can be proved.

Even without these losses, the generic bounds for our hashes and challenges would stop at about 125 bits for classical attackers, and near 62 for quantum ones. We have no extractor for quantum attackers. Our [stronger profile P2](../../conventions.md#security-bounds) would need digests longer than one field element.

### Privacy

A release hides its witness statistically. Theorem H″ of [the lattice merge proof](../recursion/lattice-proof-node.md) places it within about $2^{-130}$ of a distribution determined solely by the public statement. The theorem requires true randomness and applies to inputs admitted by the blinding step. It also assumes that the provers' claims hold, that their samplers are accurate and that nobody sees their timing. Clause B of Appendix G extends it to our fold with all twelve changes, given three facts about the circuit that a program tests. It does not cover a release of the standard variant's Keccak step, which the prover refuses to make. In the default profile a stamp's public statement consists only of its anchor and roots. Hence, refusals aside, a released proof hides the notes' age, the signing policy and any help from a sync service (Theorem P0 of Appendix B).

The rest of a transaction is mostly hashes and ciphertexts. We would like a theorem that two histories are indistinguishable if they agree on some list of leaks. Appendix B sketches a route to one, but our candidate list is too short. For example, a delegated prover of $b$ sees the keys from which the spent notes' nullifiers are derived. If that payment is dropped, the prover can still recognize any later spend of those notes. Finding the right list is Problem P of Appendix B. The route also needs an efficient simulator. Ours is handed short vectors in the kernel of the commitment key as advice, which it has no way to find for itself. We measure its success rate under a planted key, and assume it for the real one.

These arguments, like the ones about funds, are carried out for the prototype's retry rule and range of deadlines. A lemma in Appendix B transfers the results on funds, together with Theorem P0, to rule TK. The corresponding step for the route to Problem P and for Theorem J2 is open.

Some leaks we do know. The chain shows the number of positions, that the last position is change, any raised fee, and one bit of choice in the expiry. The mempool also sees renewals, rebuilt, edited and canceled payments, repeated pads and counts of payees. Co-payers see who owns which position. Appendix J lists the leaks that we have found.

### The hardness assumptions

| Assumption | What it protects | Instance |
|-|-|-|
| Module-SIS, for the commitment key | Supply integrity, spend authority | Our parameters: rank 4, degree 64, a 255-bit modulus, $2^{17}$ entries and norm $2^{30.39}$ |
| Ring-SIS, for the digests of commitments | The same | Degree 32, a 64-bit modulus and the infinity norm, as stated by [Dao et al.](https://eprint.iacr.org/2026/1983) for Akita |
| Unforgeability of the signature variant | Spend authority | The lattice instances of ML-DSA-87 |
| Security of the KEM | Who is paid, the contents of notes, private links, co-payers' values | One of three, below |
| Poseidon resists collisions, and is pseudorandom under secret inputs | Supply integrity, spend authority, privacy of transactions | Our instance, of width 5. Its 255-bit digests have generic collision bounds of 127 classical and 85 quantum bits |
| BLAKE3, BLAKE2b, SHA-256, SHAKE and a stream cipher | The final proof, identifiers, keys, seeded randomness | The final proof calls BLAKE3 under public keys, and we [assume](hash-modes.md) that these calls act as a random oracle |

The [core-SVP estimate](../../code/shared/lattice_size.py), extrapolated to our large modulus, gives the commitment key a BKZ block size of 779, against 638 for ML-DSA-65 and 909 for ML-DSA-87. That is before the losses of our reductions, which grow with each level of recursion. Switching to an ordinary modulus gives a lossy reduction, which guarantees 570. For the digest, Dao et al. estimate 556, so it has the lower estimate of our two SIS instances.

Appendix C also sketches a way to base the key on a Ring-LWE instance of [Jeudy and Sanders](https://eprint.iacr.org/2025/1225), assumed hard with $2^{11}$ ring samples. That approach works only with column pads and a *challenge cap* that bounds the norm of the fold's challenges. The cap barely changes the proving time, and we have it only for the Poseidon variant. The reduction's loss is about 18 bits in expected time. It handles one interactive step but does not extend to the recursion.

All three KEMs lack something. Wrapped ML-KEM-1024 rests on the standard, but with it an account's addresses fall into eight linkable groups. [Our diversified KEM](../delivery/lwe-diversified-addresses.md) makes addresses unlinkable. We count its bytes at our own parameters, which assume Module-LWE with any number of samples. One can instead base this KEM on the eight-sample instance of ML-DSA-87. Doing so adds 0.9 kB per payment.

## The prototype

Wallets, sync, merging, final proofs and validation all run in [the prototype](../../code/systems/lattice-node-design), on a test ledger whose epochs have their full length. Delivery, the device's rules and co-payer sessions execute within a single process, with constants scaled down. The prototype measures costs and subjects the circuits to scripted attacks, for which see Appendix H. Its witnesses are masked with a seed from the operating system, yet all parties share one process. The masks come from a stream cipher and the filters work in floating point, so the prototype does not meet the hypothesis on sampling under which a release hides. Its code does not run in constant time. It also omits the device's screens, the waits required for privacy, and three of the tests on received data that Theorem RF uses. AVX-512 is required. Appendix H, Section 5 and Appendix F (wallet prototype), Section 5 record the prototype's other deviations from the specification.

Except where noted, times refer to the Poseidon variant with the challenge cap, residue evidence and the default profile. Times under profile N+ and under the ranked profile differ little from these. Each of [the times](../../code/systems/lattice-node-design/times/tables.out) is a median, or a sum of medians, measured on a single core of an Intel Xeon Platinum 8375C (Ice Lake) with AVX-512 IFMA. Times move by about 10% from run to run. If IFMA is unavailable, a payment is slower by a factor of 1.3. These figures assume an already warm process. Setup needs 0.4 s, and the first payment 0.28 s.

The options do not all combine. Ranks and the challenge cap are specified only for the Poseidon variant, and ranks only with residue evidence. So the most conservative combination, with standard signatures, epoch trees and ranks, is not specified. The specification leaves the signature variant, the KEM and the challenge cap as choices.

## Features and costs compared

The cell design makes a useful contrast, because it gives up most of Tachyon's workflow and is cheaper for it. The first table shows what each design keeps.

| Feature | Tachyon | Lattice-node design | Cell design |
|-|-|-|-|
| Sign and prove in either order | Yes, with no further proving | In part: 3 steps follow the approval, or 6 in the standard variant | No |
| [Prove again](../../goals.md#r7) or change the fee, without signing | Yes | Up to a hidden deadline: 128 blocks past the expiry, or a day for shared accounts, for joint payments and on request | At a public price, for at most a day |
| [Thresholds](../../goals.md#r12) and co-payers | Invisible, we infer | Thresholds show in timing, to those who know the start. Co-payers show as extra change, or on retries | Can make the transaction larger |
| Lift by strangers | Yes | Up to 128 blocks | No |
| Unmerge | Yes | Any subset, in one step | A visible cut, with no proving |
| [Public rerandomization](../../goals.md#r18) | Yes | Yes, in the default profile | No |
| A dropped version becomes unlinkable to a later one | Yes, by evolving nullifiers | On chain, after two epochs, or three if a retry or a cancellation repeats its pad | Never |
| Pruning | Yes | Yes. Services or archives keep the evidence, which validators build in profile N | Off at first, and then needs a live index |
| Finding payments without a scan | Private retrieval by tags | No | No |

Those features have costs, which the second table lists. Our mergeable proofs are 5 times the size of the cell design's, merging is about 9 times slower, and the work a wallet does increases as its notes get older.

| Reference payment | Lattice-node design | Cell design |
|-|-|-|
| Wallet proving | About 0.2 s in 4 steps. Standard variant: 0.44 s in 8 | 0.07 s |
| Of that, after approval | 0.16 s. Standard variant: 0.34 s | All |
| Mergeable proof | 286 kB | 59 kB |
| Checking it | 29 ms | 0.75 ms |
| Merging, per payment | 81 ms with the check, and 55 ms more with a lift | 9 ms, in batches of 512 |
| Rerandomizing, without the check | 0.16 s | Not possible |
| Block proof | 83 to 85 kB for up to 1,638 payments | 60 kB |
| Checking it | 14 ms, and 0.05 ms per payment | 14 ms for 512 payments |
| Transaction without ciphertext and memo | 374 bytes, and 32 more to list it in a merged stamp | 146 bytes |
| With them, on the diversified KEM | 2,498 bytes | 2,250 bytes |
| With them, on ML-KEM-1024 | 2,626 bytes | 2,378 bytes |
| Catching up a year-old note, in mode C | Wallet 0.15 s, service 3.7 s | Nothing |
| Validator's window, at 100 transactions per second | 7.9 GB | 0.29 GB, once pruning is on |

The final row was obtained by calculation. Both of our sizes that include a ciphertext count those 32 bytes along with the 12 bytes of rule TK. Wallet timings exclude the extra step and the 2 s of a round. Full stamps were timed by merging a single payment with itself. The cell design's times come from [its prototype](../../code/shared/cell-prototype/times.out), on the same processor.

In full blocks, our on-chain bytes are close to Tachyon's until delivery is counted. In [a block of 910 payments](../../code/systems/lattice-folding-build/block_sizes.out), each takes 0.50 kB without its ciphertext and memo, against our estimate of 0.77 kB for Tachyon. In a block of 75, fewer payments share our larger proof, and the figures are 1.5 kB and 0.99 kB. Every payment here also carries a KEM ciphertext, which Tachyon sends only at first contact. With ML-KEM-1024 and a 528-byte memo, a payment in the larger block takes 2.7 kB, which we estimate at about twice Tachyon's at equal memo length. [A companion page](lattice-folding-build.md) sets these costs beside those of [the recursive design](recursive-design.md), whose proofs are hash-based.

[Computed totals](../../code/systems/lattice-node-design/times/totals.out) for 100 transactions per second show a relay taking in 29 MB each second, versus 6 MB for the cell design, and occupying 2.9 cores. A wallet reads roughly 22 GB daily, compared with 19 GB. At a rate of 50,000 per second, the design is infeasible for relays and for wallets.

## What is generic

Little of the design needs lattices. Facts and descriptors need only recursive steps with typed outputs, a hiding release, a container of facts that admits none unproved, hidden tests of membership and of multiset equality, and a signature check inside a circuit. Appendix I makes this precise.

[The hash-node design](hash-node-design.md) is a test of this claim. It proves the same statement with the cell design's hash-based prover, replacing polynomials with trees of facts and buckets with epoch trees. That page's Appendix C reports its times, taken on the same processor.

| | Lattice-node design | Hash-node design |
|-|-|-|
| A payment from new notes | About 0.2 s | About 0.2 s |
| A payment from old notes | 0.23 s | 0.59 s, including work that the lattice-node wallet does during sync |
| A 2-of-3 payment | 0.26 s | 0.39 s |
| A stranger joins $b$ to the other roots | 0.23 s | 0.60 s |
| A stranger joins two co-payers | 0.42 s | 1.4 s |
| Merging and lifting two small aggregates | 0.27 s | 0.50 s |
| Mergeable proof, and its check | 286 kB, 29 ms | 71 kB, 2.3 ms |
| Checking, merging and the block proof, per payment in blocks of 512 | 82 ms, as a sum of steps | 16 ms |
| Block proof, and its time for a lone payment | 84 kB, 0.45 s | 60 kB, 0.68 s |

Our first three times are 0.44, 0.43 and 0.62 s in the standard variant. The hash-node design uses a hash-based signature of 16 kB. Its runs use epochs of 32 blocks, and without GFNI instructions a payment takes nearly twice as long.

So hashes give smaller proofs and faster merging in bulk. What the lattice buys is cheap hidden recursion: joins, thresholds and small merges all cost less. It also hides without a *simulation trapdoor*. The hash-node circuit has one, in the manner of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010): a branch that accepts a preimage of a public constant. Nobody generates that preimage, but whoever found it could forge proofs. In both designs, public rerandomization comes at the price of assuming termination.

## Open problems

Besides Problem P, three weaknesses of our design are still unrepaired (Appendix J).

- **A co-signer can kill a pending payment** from a shared account, by getting one of its pads published under another approval.
- **Dust stalls sync.** Every live note costs work in every epoch, so payers can push a wallet past its cap by sending it many small notes.
- **A bad evidence file shows the sync mode on chain.** A builder who serves a good proof with a bad file stalls the wallets in mode W, but not those in mode C. After about 40 hours, and until someone rebuilds the file, every mined payment is known to come from mode C.

Upgrades are also unfinished. Our theorems do not cover them, and with residue evidence a change of circuits halts default wallets until all of history has been proved again, so it must be announced long ahead. Last, because nullifiers evolve, nobody can audit the chain for double spends from public data. That guarantee rests on the proofs.

## Related work

The architecture is Tachyon's. Pairs of tachygrams, evolving nullifiers, stamps, residue buckets and sync services all come from its documentation, which also names lattice folding and signature checks inside the proof as ideas for a post-quantum upgrade. Checking balance inside the proof goes back to Zerocash, by [Ben-Sasson et al.](https://eprint.iacr.org/2014/349) The value commitments, randomized keys and binding signatures that our descriptors replace are those of Sapling and Orchard.

Folding lattice commitments, and decomposing to keep their openings short, is the approach of Boneh and Chen's [LatticeFold](https://eprint.iacr.org/2024/257) and [LatticeFold+](https://eprint.iacr.org/2025/247), which [Nguyen and Setty](https://eprint.iacr.org/2025/294) take to small fields in Neo. [Our closed merge over Module-SIS](../recursion/module-sis-closed-merge.md) discusses more of this line of work.

Facts that are proved apart and gathered up a tree have relatives in Snarktor, where [Garoffolo, Kaidalov and Oliynykov](https://eprint.iacr.org/2024/099) let independent provers aggregate a blockchain's proofs, and in Mangrove, where [Nguyen et al.](https://eprint.iacr.org/2024/416) fold a computation that has been cut into uniform pieces. [Goyal](https://eprint.iacr.org/2024/737) studies batch arguments that can be mutated, for instance into a proof of a subset of their statements, as our cuts do.

Two other pages hide signatures inside proofs, and cover the literature on doing so: [one on standard signatures](../signing/hidden-stock-signatures.md), and [one on checking ML-DSA in a binary field](../signing/product-lane-signature-proof.md).

## Appendix A. Specification

This appendix specifies the design, and the other appendices take their definitions from it. [A script](../../code/systems/lattice-node-design/counts.py) recomputes its counts of bytes, blocks and steps.

A *word* is one element of the 255-bit field. A *cell* is four positions of a bundle, so the reference payment is one cell. A value is *recorded* in an epoch when consensus adds it to that epoch's set. A pair of figures written a / b is for 100 and for 50,000 transactions per second. Tables and formulas use these labels.

| Label | Meaning |
|-|-|
| P, S | The Poseidon and standard variants of the signature |
| N, N+ | The profiles with epoch trees in place of residue evidence |
| W, C | Sync from whole files, and through a sync service |
| Modes P, A, B | An ordinary step, which hides nothing; the blinding step; the masking step |
| $\mathrm{Rel}$ | A release: mode A, and then mode B |
| $\mathsf{vk}$ | The verifying key, a digest of the circuits and the SIS keys |
| DK | The delivery KEM. Its options are MK (wrapped ML-KEM-1024), L34 and D87 (the diversified KEM at our parameters and on ML-DSA-87's instance) and IV (a one-time invoice, with no KEM) |

Theorems C′, C″, H and H″ and Lemmas 5, I0, I0′, L, L1, M+, N, R, S, S6, U, Wh and Z about the fold are those of [the lattice merge proof](../recursion/lattice-proof-node.md). The challenge cap is part (c) of Lemma 45 of [the page on releasing and absorbing proofs](../recursion/release-then-absorb.md). Rule SR is [the stamp rule](../recursion/lattice-node-stamp-rule.md).

### Rules and costs

#### 0. The design in brief

1. Every proof is made by recursive steps of the fold. Only a release hides its witness (Sections 1 and 5).
2. A stamp is an anchor and one polynomial, and every root of that polynomial stands for a fact that is true by itself. A merge is a product, and a cut keeps any factor (Section 2).
3. A transaction lists one descriptor per position, and a version adds its tachygrams, fee, change commitment and expiry. No signing key or signature of a shielded account reaches the chain (Section 3).
4. Validators recompute the roots, check tachygrams against a recent window, and record each block's values under the anchor (Section 4).
5. The root $b$ proves spend authority, by $t$ hidden signatures, and balance, by a sum over the descriptors' openings. Co-payers prove separate parts of it (Sections 6 and 7).
6. Wallets keep old notes spendable in mode W or mode C, and all of them wait for the evidence (Section 8).
7. Keys, delivery and the device's duties are adapted from the cell design, with one KEM ciphertext per cell. Rule TK governs retries (Section 9).
8. Under rule SV, relays gossip only single versions (Section 10).

#### 1. The proof system

This section says what the rest of the specification may ask of the fold. The fold itself is constructed and analyzed in [the lattice merge proof](../recursion/lattice-proof-node.md).

The field is $\mathbb F=\mathbb F_p$, where $p$ is the smaller Pasta prime, just above $2^{254}$. An *object* consists of a header of 16 public words, two columns of 4,096 coefficients, a public *rank* $\mathsf{st}$, and a proof. The columns are read as one polynomial or as two, and a polynomial stands for the set of its roots.

A step verifies up to two child objects, enforces one of at most 40 registered rules, and outputs a new object. A rule may use 52 Poseidon permutations, 2,048 wires, [1,432 constraints](../../code/systems/lattice-node-design/end_to_end.out) and 1,408 range bits. It sees six columns, its children's and its own. It may state polynomial identities among them, which are checked at a challenge, and make 12 openings at points fixed before the challenges. It may also leave a column free, as a witness, or read a column's *name*, a one-word hash of its commitment (Section 4).

Steps run in three modes. Mode P hides nothing, so it serves for public data and for objects that stay private. A *blinding step* (mode A) followed by a *masking step* (mode B) is a release, $\mathrm{Rel}$, which hides statistically under the hypotheses of Section 11 (Theorem H″ of the lattice merge proof). A mergeable proof is a release followed by one public identity step, in the slim form of Appendix G.

$\mathrm{Dec}$ checks an object, using private randomness that is redrawn whenever the verifier is forked or restored. $\mathrm{Seal}$ makes a hash-based final proof that $\mathrm{Dec}$ accepts. Whoever accepts an object also runs *admission*, a test on the object's own entries and on any public set of more than 63 nonzero words. Admission must imply that an honest prover can fold the object and make a final proof from it.

We make twelve changes to that fold. They are column pads and the challenge cap (Appendix C), free bit columns and Keccak lanes (D), the norm relation (E), the slim form, empty slots, name links and caches (G), unlinked slots and room for 52 permutations (H), and pair pads (Section 7). The challenge cap is an option of the Poseidon variant only.

**Ranks.** An extractor walks from an object to its children, and something must make the walk end. The *default profile* assumes that it ends. There the rank is 0, as a constraint, admission and the final proof all enforce.

The *ranked profile* proves it for the Poseidon variant with residue evidence, by rule SR. The types of Section 5 are ordered: PCL < TREE < PAIR < SEG < NOTE < ACTS < STAMP, STRETCH < ACTS, and OK < open PART < closed PART < STAMP. From any parent but a masking step to its child, the type falls, or a bounded measure such as a tree's depth moves, or else the rank must fall. So every walk from a final proof ends within $2^{24.7}$ steps (Appendix B, Theorem R).

A rank could betray how its object was made. So while private steps take the least rank allowed, a rank that travels is fixed by public data, and the receiver tests it for equality. Below STAMP, a release, or public evidence in mode P, has rank 62 and its slim form 63, except that a PCL travels at $2^{13}-1$. For a stamp with root set $S$, the release and its slim form have $\mathsf{can}-1$ and $\mathsf{can}$, where

```math
\mathsf{can}=16\,(2^{13}s+\lvert S\rvert),\qquad s=\lceil (h-x+G+1)/8\rceil\in[1,G/8].
```

Here $h$ is the anchor's height, a multiple of 8, $x$ and $G$ are the expiry and lifetime of Section 2, and $s=0$ for a stamp with no anchor. Both ranks are 3 lower when one version's roots go point to point. The release under a final proof has rank $\mathsf{TOP}=(G/8+1)2^{17}+48$.

#### 2. Notes, descriptors and facts

The values that steps reason about form one chain of hashes. Keys make a policy, the policy an address, the address a note, the note a descriptor, and the descriptor a root of the stamp.

**Hashes and constants.** $H_g$ is a Poseidon sponge over $\mathbb F$ under the tag $g$, with width 5, rate 4, and 8 full and 56 partial rounds. These counts meet formula (1) of [Grassi, Khovratovich and Schofnegger](https://eprint.iacr.org/2023/323) for 128 bits. $\mathrm{B2}$ is personalized BLAKE2b-256, cut to its low 254 bits when used as a word. The PRF $\mathrm F$ and the hashes $\mathrm G$ and $\mathrm{H2}$, which no circuit computes, are those of [the cell design](cell-design.md), Section B.1. An epoch has $E=4{,}096$ blocks, a version lives for at most $G=128$, and a deadline lies fewer than $\Lambda=2{,}048$ blocks past expiry. The largest amount, $\mathsf{MAX}$, is below $2^{51}$.

**Accounts.** An account has $n\le16$ members, of whom $t$ must sign, $1\le t\le n$. A member's key digest is $`\mathsf{kd}=H_{\mathsf{kd}}(t_1)`$, over the ML-DSA public vector packed at 25 coefficients per word. The standard variant takes $`H_{\mathsf{ks}}`$ of that word and FIPS 204's key hash $\mathit{tr}$, recomputed from the public key at enrollment. The $n$ distinct digests, padded with zeros, are the leaves of a quaternary $`H_{\mathsf{kn}}`$ tree of depth 2 with root $\mathsf{kr}$. The account's policy, its owner word and an address key are

```math
\mathsf{ak}=H_{\mathsf{pol}}(\mathsf{alg},t,\mathsf{kr},\mathsf{uw}),\qquad \mathsf{ow}=H_{\mathsf{ow}}(\mathsf{ak},\mathsf{nk}),\qquad \mathsf{pk}=H_{\mathsf{pk}}(\mathsf{ow},\mathsf{bl}).
```

Here $\mathsf{alg}$ names the signature scheme, $\mathsf{nk}$ is the nullifier key and $\mathsf{bl}$ is the address's blinder. The *upgrade word* $\mathsf{uw}$ is reserved for a later change of signature scheme, and also blinds $\mathsf{ak}$.

**Notes.** A note is a pair $(\mathsf{cm},e_0)$: a commitment, and the epoch of the version or mint that created it. With value $v$, randomness $\mathsf{rcm}$ and a uniqueness word $\psi$,

```math
\mathsf{cm}=H_{\mathsf{cm}}(\mathsf{rcm},\mathsf{pk},v,\psi),\qquad \mathsf{mk}=H_{\mathsf{mk}}(\mathsf{rcm}+\mathsf{bl},\mathsf{nk},\mathsf{cm},e_0).
```

Its nullifier $`\mathsf{nf}_j`$ for epoch $j$ is word $j\bmod4$ of $`H_{\mathsf{nf}}(\mathsf{mk},j-(j\bmod4))`$, so one permutation serves four epochs.

**Descriptors.** A descriptor is $a=H_y(\theta,\mathsf{id},\mathsf{au},v)$, a hash of a blinder, the note, the policy that must approve, and the value. There are three kinds.

| Kind | Tag $y$ | Blinder | $\mathsf{id}$ | Value |
|-|-|-|-|-|
| Spend | $\mathsf{sp}$ | $`H_{\mathsf{th}}(\theta_0,\mathsf{dl})`$ | $\mathsf{mk}$ | The note's |
| Output | $\mathsf{ou}$ | $\theta$ | $\mathsf{cm}$ | The note's |
| Fee slot, $a_F$ | $\mathsf{fs}$ | $\theta_F$ | $`H_{\mathsf{fo}}(\mathsf{rcm},\mathsf{pk},\mathsf{cap},\mathsf{dl})`$ | $w$, change plus fee |

The hidden *deadline* $\mathsf{dl}$ is the last height at which the payment may be mined, and $\mathsf{cap}$ bounds the fee. In a spend, $\mathsf{au}$ is the note's $\mathsf{ak}$. Otherwise it is the $\mathsf{ak}$ of the approving account, or a throwaway one if the host has no device. An output's *pad* is $`H_{\mathsf{pad}}(\theta,\mathsf{au})`$.

**Bundles and versions.** A bundle of $c$ *cells* has $n_1=4c\le240$ *positions*, numbered from 0, and $L$ lists their descriptors with $a_F$ last. Its digest $D$ is the end of a chain that starts at $D_0=0$, where $D_k$ is $H_D$ of $`D_{k-1}`$ and the next three words, padded with zeros. A device signs $`\mathsf{msg}=H_{\mathsf{msg}}(m,\mathsf{mask},\mathsf{com},\mathsf{flo})`$. Here $m$ is the sighash, $\mathsf{mask}=\sum2^i$ over the positions $i$ that one screen approves, and the last two words serve co-payers (Section 7).

A version adds to the approved body an expiry height $x$, a pair of tachygrams $`(\mathsf{tg}_0,\mathsf{tg}_1)`$ for each position but the last, a fee, and the change commitment $`\mathsf{cm}_F`$. Its epoch is $e=\lfloor x/E\rfloor$, and its roots are

```math
d_i=H_{\mathsf{dg}}(a_i,\mathsf{tg}_{0,i},\mathsf{tg}_{1,i},x),\quad f=H_{\mathsf{fee}}(a_F,\mathsf{fee},\mathsf{cm}_F,x),\quad b=H_{\mathsf{bd}}(m,D,\mathsf{vbal},n_1),
```

where $\mathsf{vbal}$ is the public value that leaves the shielded pool besides $\mathsf{fee}$.

**Facts.** Each root asserts one of the following. Consensus records each epoch's values in *chunks*, and $`\mathsf{Base}_j`$ holds all those of epoch $j$ (rule K5).

- *Spend, at anchor $P$.* The values $a$, $\mathsf{mk}$, $\mathsf{cm}$, $\mathsf{pk}$ and $\mathsf{ow}$ open as above, with $\mathsf{ak}\ne0$, $v\le\mathsf{MAX}$, $`0\le\mathsf{dl}-x<\Lambda`$ and $e_0\le e$. The pair is $`(\mathsf{nf}_e,\mathsf{nf}_{e+1})`$, both nonzero. The commitment lies in a chunk of epoch $e_0$ recorded at or before $P$, and $`\mathsf{nf}_j\notin\mathsf{Base}_j`$ for $e_0\le j\le e-2$.
- *Output.* The descriptor opens to $(\theta,\mathsf{cm},\mathsf{au},v)$ with $v\le\mathsf{MAX}$. The pair is $\mathsf{cm}$ and the pad, and $\mathsf{cm}$ opens to the same $v$, with the pad as its $\psi$.
- *Fee.* The descriptor $a_F$ opens as in the table, with $0\le\mathsf{fee}\le\mathsf{cap}\le w\le\mathsf{MAX}$ and $`0\le\mathsf{dl}-x<\Lambda`$. For the same values, $`\mathsf{cm}_F=H_{\mathsf{cm}}(\mathsf{rcm},\mathsf{pk},w-\mathsf{fee},a_F)`$.
- *Bundle.* The list under $D$ splits into masks. Each position opens with a policy $\mathsf{au}\ne0$, and $t$ distinct leaves of that policy have signed the $\mathsf{msg}$ of its mask. Only the last position is a fee slot. The spends, less the outputs and $w$, sum to $\mathsf{vbal}$.

Only a spend depends on the anchor, and it stays true at later ones.

#### 3. Wire format and identifiers

A transaction separates its *effecting data*, which the device approves and the txid covers, from what may change between versions.

| Section | Fields | Bytes for one cell | Each further cell |
|-|-|-|-|
| Flag | Stamped or stripped | 1 | 0 |
| Effecting core | $\mathsf{vbal}$, $c$, $L$ | 137 | 128 |
| Effecting delivery slots | $\mathsf{ho}$, $\mathsf{hp}$, $\mathsf{ct}$, $\mathsf{out}$, $\mathsf{mem}$ | 604 and $\mathsf{ct}$ | The same |
| Mutable | $4c-1$ ordered pairs, $\mathsf{fee}$, $`\mathsf{cm}_F`$, $x$ | 236 | 256 |

A cell's *delivery slot* holds two 8-byte value headers $\mathsf{ho}$ and $\mathsf{hp}$, a KEM ciphertext $\mathsf{ct}$, the sender's 60-byte record $\mathsf{out}$ and a 528-byte memo. A stamped transaction ends with its stamp: an anchor, the sorted txids of the other transactions that it covers, and a mergeable proof, or in a block a final proof. Stripping drops the stamp and writes nothing in its place.

The txid and $m$ are $\mathrm{B2}$ trees over the effecting data, the transparent data and the *branch id*, with hash type ALL only. A branch is the set of consensus rules between two upgrades. Its id fixes the verifying key $\mathsf{vk}$, the KEM, $E$ and $G$. Transparent coins are under a post-quantum signature, and a transparent input is a prevout. A slot enters the txid as $\mathrm{B2}(\mathrm{B2}(\mathsf{ho}),\mathrm{B2}(\mathsf{hp},\mathrm{B2}(\mathsf{ct}),\mathsf{out},\mathsf{mem}))$, so it has two halves that can be read apart. Neither the txid nor $m$ hashes a proof.

**Positions.** Wallets lay out every cell $j$ alike. Position $4j+2$ is served by $\mathsf{hp}$, and can pay a payee or the wallet itself. Position $4j+3$ is served by $\mathsf{ho}$, and can hold an own note, or $a_F$ in the last cell. The *label positions* $4j$ and $4j+1$ hold spends or *dummies*, which are outputs of value 0. Spends fill these first, and then any other. So the reference payment is one cell, with 5 roots and 7 tachygrams.

Section 9 adds three kinds of zero output, *locks*, *holds* and *voids*, and uses the descriptors at label positions as nonces. A label position in use belongs to the mask that uses it, so a mask with a payment, lock, hold or $a_F$, but no spend at a label position, adds a dummy. Neither such a position nor position $4c-4$ holds a lock, hold or void.

With $s$ spends (counting those dummies, locks, holds and voids), $p$ payees and $o$ own notes besides the fee slot, the number of cells is

```math
c=\left\lceil\max\left(p,\ \frac{p+o+1}2,\ \frac{s+p+o+1}4\right)\right\rceil.
```

With one payee and change, one or two inputs take one cell, and three to six take two, at twice the fee and bytes. Each payee needs a cell, so there are at most 60, and a large $c$ suggests a batch payer.

#### 4. Consensus

A spend fact does not exclude an earlier spend in the last two epochs, so validators must catch recent double spends themselves. They must also record each epoch's values in a form that steps can read. Rules K0 to K8 do both, and the functions that they use follow them.

Epochs are numbered from 0 at genesis, and epoch $j$ closes at height $\mathsf{cl}(j)=(j+1)E-1$. No reorganization is deeper than 128 blocks, and undoing a block restores all the state below.

**Cover rule.** A transaction with $c\ge1$ is stamped or stripped, as its flag says. A stamped one *hosts* the txids listed in its stamp, its *guests*, and *covers* their versions and its own. In a block, the guests must be exactly the stripped transactions, each hosted by exactly one stamp. With K0 and K1, each version is then covered exactly once. [The prime design](prime-design-rules.md) has the same rule.

**K0 (identifiers and limits).** The wtxid is the txid together with $\mathrm{B2}$ of the flag, the mutable section, the transparent authorization and the stamp's $\mathrm{B2}$ hash. A version's id, $\mathsf{vid}$, is $\mathrm{B2}$ of the txid and the mutable section, and relays keep one valid transparent authorization for each. The txids in a block are distinct.

A block header commits to all wtxids, to the anchor after the previous block, and to the *stream*, the part of the block that a scan needs. The stream's digest is $\mathrm{B2}$ of two $\mathrm{B2}$ hashes, one over the mutable sections and mints, the other over the fields $a_F$, $`a_{4c-4}`$, $\mathsf{ho}$, $\mathsf{hp}$ and $\mathsf{ct}$. Each branch limits a block's stamps and its bytes, stamps included. In every branch that accepts epoch $j$, a block has at most $`\min(8{,}192,\ 4^{13}/(E_j+192))`$ of its chunks, where $E_j$ is the epoch's own length.

**K1 (format and proof).** Words are canonical and size prefixes minimal. A bundle has $1\le c\le60$, exactly $c$ slots of the branch's lengths, and no repeat in $L$; $c=0$ means no bundle. Further, $\lvert\mathsf{vbal}\rvert,\mathsf{fee}\le\mathsf{MAX}$, with $\mathsf{vbal}$ hashed as its residue, and $`0\le x<2^{32}-E`$. Guests rise strictly and the cover rule holds.

For each stamp the validator computes the monic polynomial with all the roots of the covered versions: at most 8,191 roots, or 1,638 reference payments. It checks the final proof against that polynomial and the header (STAMP, $\mathsf{anc}$, zeros). The object under the proof must have rank 0, or $\mathsf{TOP}$ in the ranked profile. It must be in mode B, since a final proof shows its last step's rule and messages.

**K2 (anchor).** The stamp's anchor $\mathsf{anc}$ ends one of the last $2E+G$ blocks, or is the first anchor.

**K3 (expiry).** At height $t$ a version needs $64\mid x+1$ and $`x-G<t\le x`$, and its branch id is that of $t$. So versions of epoch $j$ are accepted only at heights in $`[\mathsf{cl}(j-1)-G+2,\ \mathsf{cl}(j)]`$. Every branch that a device lists keeps $x\le\mathsf{dl}$, with $\mathsf{dl}$ a height.

**K4 (window).** Validators keep two sets, $\mathsf{Fwd}$ and $\mathsf{Bw}$. They go through a block version by version and position by position, with $`\mathsf{cm}_F`$ last in its version and mints last in the block. At each position they probe and then insert, before moving on.

- The probe requires that $`\mathsf{tg}_0`$, $`\mathsf{tg}_1`$ and $`\mathsf{cm}_F`$ are not in $\mathsf{Fwd}$, and that $`\mathsf{tg}_1`$ is not in $\mathsf{Bw}$.
- For a version of epoch $j$, $`\mathsf{tg}_1`$ and $`\mathsf{cm}_F`$ join $\mathsf{Fwd}$ through height $\mathsf{cl}(j+1)$, and $`\mathsf{tg}_0`$ joins $\mathsf{Bw}$ through $\mathsf{cl}(j-1)$. Entries are kept 128 blocks longer for undoing.

To see why, take a spend in epoch 7, which shows $`(\mathsf{nf}_7,\mathsf{nf}_8)`$. A second spend in epoch 7 or 8 shows $`\mathsf{nf}_8`$ again and meets $\mathsf{Fwd}$. Near the boundary one in epoch 6 could still be mined, but its $`\mathsf{nf}_7`$ meets $\mathsf{Bw}$. From epoch 9 on the spend fact is false, since $`\mathsf{nf}_7\in\mathsf{Base}_7`$ (Appendix B, Theorem D).

**K5 (recording).** For each block and epoch $j$, the $n$ values $`\mathsf{tg}_0`$, $`\mathsf{cm}_F`$ and mint commitments are sorted as integers and cut into $k'=\lceil n/3{,}712\rceil$ chunks, with chunk $i$ starting at place $\lfloor ni/k'\rfloor$. A chunk of 255 or more values that fails test CI is halved, smaller half first, recursively. K0's limit counts chunks after halving. $`\mathsf{Base}_j`$ consists of all chunks of epoch $j$. Only proved or recomputed values may enter it, since residue evidence needs it to have no repeats (Appendix B, Theorem F).

For each chunk the validator computes the name of its monic polynomial and the $\mathrm{B2}$ hash $\mathsf{lh}$ of its list. It updates a chain $`c_j\leftarrow H_{\mathsf{st}}(c_j,j,\mathsf{name},\mathsf{lh})`$, which starts at $`H_{\mathsf{op}}(j)`$. It also appends the name to a quaternary tree of depth 13 with root $r_j$, whose empty leaves have their own tag. The chain lets a step read every chunk, and the tree lets it find one. Block $\mathsf{cl}(j)$, whose hash as a $\mathrm{B2}$ word is $\mathsf{bk}$, closes the epoch with

```math
T_j=H_{\mathsf{ec}}(T_{j-1},j,c_j,H_{\mathsf{leaf}}(\mathsf{bk},r_j)).
```

Every block ends by updating the anchor, and block $\mathsf{cl}(j)$ does so after setting $T_j$. With $k$ the least epoch not closed and $\mathsf{pool}$ the counter of K6,

```math
\mathsf{anc}\leftarrow H_{\mathsf{ep}}(\mathsf{anc},k,T_{k-1},T_{k-2},r_{k-1},r_k,r_{k+1},\mathrm{B2}(c_k,c_{k+1},\mathsf{pool})).
```

For $`j<0`$, $`T_j=H_{\mathsf{gen}}(j)`$ and $r_j$ is the empty root. The first anchor has its own tag.

**K6 (transparent data and fees).** This rule is for every transaction but the coinbase, with sums over the integers. The transparent pool's rules hold, except that its inputs need not cover its outputs. Instead the *fixed fee* $\varphi$, which is $\mathsf{vbal}$ plus the transparent inputs less the transparent outputs, is at least 0. The miner gets $\varphi+\mathsf{fee}$.

- A transaction has an input and an output, and a bundle counts as both. If $c=0$, then $\mathsf{vbal}=\mathsf{fee}=0$.
- With no transparent input, $\mathsf{vbal}+\mathsf{fee}>0$, and the transparent lock time and expiry are 0.
- Every transparent signature digest covers the effecting digests, and if $c>0$ only hash type ALL verifies. These digests and $m$ cover all prevouts' amounts and scripts.
- The counter $\mathsf{pool}$ gains the mints and loses $\mathsf{vbal}+\mathsf{fee}$. It is at least 0 at the end of each block.

**K7 (mints).** A coinbase has $c=0$ and at most 16 *mints* $(\mathsf{pk},d,v)$, with $`\mathsf{pk}<p`$, $d$ the address's diversifier and $`0<v\le\mathsf{MAX}`$. They are effecting data and part of the stream, and count against the subsidy and fees. The validator hashes $\mathsf{rcm}$ and $\psi$ from the height, the mint's place in the list, $\mathsf{pk}$ and $v$. It computes the commitment, and treats it in K4 and K5 as a $`\mathsf{cm}_F`$ of that height's epoch.

**K8 (upgrades).** A note must outlive every upgrade, so whatever defines notes and their history is fixed forever. That is:

- the kind of evidence, chosen at genesis, and the epoch of every past height;
- $\Lambda=\Omega=2{,}048$, where $\Omega$ is the range of a code, and the derivations tok, lock and void (Section 9);
- $H$ itself, and its functions pad, pol, kn, kd, ks, ow, pk, cm, mk, nf, st, op, ec, leaf, node and empty, with no tag ever reassigned;
- the name function with its two keys, the depth of $r_j$, and test CI, whose threshold may rise only if Lemma R2 of Appendix C is redone;
- the step that verifies each $\mathsf{alg}$ ever listed.

$G$ may change to another multiple of 8 from 120 to 144, and after it falls to $G'$ wallets wait $G-G'$ blocks before building. Every branch has $E\ge\Lambda+\Omega$. $E$ may change to a multiple $E'$ of 64, under a new $\mathsf{vk}$, and only at the start $U=\mathsf{cl}(j_1-1)+1$ of an epoch $j_1$. From there $e=j_1+\lfloor(x-U)/E'\rfloor$ and $\mathsf{cl}(j)=U+(j-j_1+1)E'-1$ for $j\ge j_1-1$. K2 and K4 read the closing heights in force when they are tested.

The sighash names the branch, so pending versions die at an upgrade. A change of KEM invalidates addresses. The key $\mathsf{vk}$ does not hash the branch id, and so can survive an upgrade. A new one invalidates all TREE, SEG and NOTE objects, and must be published early enough for history to be proved again. With residue evidence that takes [about $3\times10^6$ core-seconds](../../code/systems/lattice-node-design/models/builder_network.out) per year of history at 100 transactions per second. Until it is done, old notes cannot be spent and the wait of Section 8 halts all default payments.

**Joining.** A validator keeps recent anchors, the chains $c_j$, the frontiers of the trees $r_j$, $\mathsf{Fwd}$, $\mathsf{Bw}$ and undo data. To join, it needs the headers, an opening of the anchor, 128 blocks of bodies and the transparent state. It also needs the mutable sections and mints from height $`\mathsf{cl}(k-2)-G^*+2`$, where $k$ is the epoch 128 blocks below the tip and $`G^*`$ is the largest $G$ in range. That is at most $2E+G+127$ blocks while the constants stay fixed. The anchor does not bind $\mathsf{Fwd}$, and a validator that lacked a spend's $`\mathsf{tg}_1`$ could accept a second spend in the next epoch.

**Tags.** $H_g$ starts from the state $(0,0,0,0,g)$, with the 16-byte tag read as a little-endian integer. It adds its arguments to words 0 to 3, four at a time and padded with zeros, and permutes after each group. It returns word 0, except that $`H_{\mathsf{nf}}`$ returns the first four words and $H_c$ the first two. A tag has one arity: 82 words for kd, 4 for ks, 36 for c and 11 for name. The exception is the sponge ch of SEG and NOTE, which adds epoch $j$'s value to word $j\bmod4$ and is compared only at equal lengths. Every use of $\mathrm{B2}$ has its own 16-byte personalization. The strings are fixed by K8 or by the branch. The theorems need only that they are distinct, keep their arities and are not used by the fold's transcript.

**Name function.** A column of 4,096 coefficients, without column pads, is named in three stages.

1. *Commit.* Each coefficient $x$ is put in Montgomery form, the residue of $2^{256}x$ in $[0,p)$, and cut into 32 centered bytes. These are the column's *entries* $s$. The commitment $As$ is stored as 256 NTT slots.
2. *Digest.* A slot with Montgomery form $w$ is written in 256 bits, as $w$ if $`w<2^{254}`$ and as $w-p+2^{255}$ otherwise. The 65,536 bits, slot by slot and low bit first, form 2,048 binary polynomials $x_i$ of degree below 32. The digest is $h=\sum_iB_ix_i$ in $\mathbb Z[X]/(X^{32}+1)$. The one digest key $B$ serves both columns and the fold's own digests, and has coefficients in $[0,q_0)$, $q_0=2^{64}-59$.
3. *Hash.* The name is $`H_{\mathsf{name}}`$ of the 11 words $`2^{-256}(h_{3j}+2^{81}h_{3j+1}+2^{162}h_{3j+2})`$, with $`j<11`$ and $`h_{32}=0`$. This takes three permutations.

A name computed in this way, outside the circuit, is *native*. Every column has one, and it binds the column (Lemmas N, Z and 5 of [the lattice merge proof](../recursion/lattice-proof-node.md)). Inside a proof a column has many names, so K5 records only native ones.

**Test CI.** Wallets will fold a chunk's column, so its entries must not concentrate their energy at one frequency. Let $\gamma_s$ be their negacyclic autocorrelation over $\mathbb Z$, taken in rows of 64, and let $\mathsf{cs}[i]$ be $2^{30}\cos(\pi i/64)$, rounded. The column fails if $`\lfloor\sum_s\gamma_s\,\mathsf{cs}[ws]/2^{30}\rfloor\ge6\cdot5461\cdot2^{17}`$ at some odd $w$. That is about six times the mean for $2^{17}$ uniform bytes.

**Keys.** $A$ and $B$ are expanded by SHA-256 from fixed strings that name their parameters. The key $\mathsf{vk}$ is 254 bits of SHA-256 over all constraint tables, the round constants, $A$ and $B$. The transcript's parameter word is 254 bits of SHA-256 over the fold's parameters.

**Final proof.** $\mathrm{Seal}$ is the protocol of Section G of [the hiding lattice release](../zero-knowledge/hiding-lattice-release.md), run on this fold. Its public input is $\mathsf{vk}$, the parameter word, the header, the rank and the set's 8,192 coefficients. It sends in the clear the fold's scalars, four digests as integers of 11 bytes per coefficient, and the message part of the fold's first stage G1. That part is G1's last 512 words, less the header, the rank, $\mathsf{vk}$ and the constant 1, which the verifier writes itself.

For the rest, the prover commits to a matrix of 11,264 rows of 64 entries, and runs a projection, two sumchecks over $\mathbb F$ and three levels of interleaved Reed–Solomon openings ([seal.h](../../code/systems/lattice-node-design/node/seal.h) has the layout). Challenges come from a SHA-256 chain, expanded by keyed BLAKE3, and the trees use BLAKE3. The verifier also tests that the mode is B, that the set is monic and that unused words are 0. Appendix B, Section 4 gives the parameters and the bound.

#### 5. Steps

The first word of a header is the object's *type*, and unused header words are 0. Each step takes children of given types, and three routes lead to a stamp: one for history and actions, one for signatures and balance, and one for lifts. An anchor of 0 means that there is no spend inside.

| Type | Contents | Purpose |
|-|-|-|
| PCL | $j$, $R_0$; each column's range of chunks, depth and classes | A parcel of an epoch's values on its way to the buckets |
| TREE, PAIR | $j$, $`T_{j-1}`$, $T_j$, $R_0$, depth, classes, roots | A tree of buckets; two trees of consecutive epochs |
| SEG | A range of epochs; the $T$ before it, its first and its last; a sponge state | A *segment*: one value per epoch, each missing from its bucket |
| NOTE | $\mathsf{cm}$, $\mathsf{mk}$, $e_0$, an epoch, a $T$, a flag ok, a pending segment | A note, and how far it is synced |
| ACTS | An anchor and six roots | Action and fee roots, not yet in a polynomial |
| KEC | Digests | Keccak runs of the standard variant |
| OK | $\mathsf{msg}$, up to four policies, signatures still needed, last signer | Signatures counted so far |
| PART | Section 7 | A partial balance |
| STRETCH | Start, end, a set of members; if ranked, a length | A run of anchors |
| STAMP | An anchor and a set $S$ | A stamp |

In the table of steps, children stand in parentheses and optional ones in brackets. Residue evidence sorts a value $y$ by its *classes*, which say whether each of $`y+R_0,\ y+R_0+1,\dots`$ is a square. Appendix E (residue evidence), Section 2 gives its relations in full.

| Steps | Relation |
|-|-|
| Ingest ([PCL]) | Names two chunks and advances $c_j$ over them, or multiplies one into a parcel |
| Route, RouteStore (PCL, [PCL]) | Multiplies two columns and splits the product by the next class. RouteStore also requires the range from $`H_{\mathsf{op}}(j)`$ to $T_j$, and names the two buckets |
| TJoin, Pair | Build the tree of buckets, indexed by classes; pair two trees |
| Seg ([SEG], TREE or PAIR) | Follows a value's classes to a named bucket that is nonzero at the value, and absorbs the value. No shifted value may be 0. A PAIR gives two epochs, and segments are never joined |
| NoteInit (SEG), Old (SEG, TREE) | Show $\mathsf{cm}$ as a root of a chunk, or of a bucket, under the segment's first $T$, which is $`T_{e_0}`$ |
| Bind (NOTE, [SEG]) | The sponge over the note's $`\mathsf{nf}_j`$ equals the segment's. NoteInit or Old covers the first 61 epochs, and each Bind 97 more |
| Act1 ([ACTS], [NOTE]), Act2 ([NOTE], [NOTE]) | Spend facts, opening the anchor directly. An *old* spend has a NOTE child with ok set. A *new* one has $e_0\ge e-1$, and shows its chunk's path to $`r_{e_0}`$ |
| ActOut | Output and fee facts, which Act, Flush and Join can also prove |
| Flush (ACTS, [STAMP]) | Moves roots into $S$ |
| Sig ([OK]), also fused with Join; or Kec, Kec and Alg | One signature (Section 6) |
| Join ([ACTS or STAMP], OK), for $n_1\le24$; Part, PMerge, PClose | The bundle fact (Section 7) |
| Merge | Multiplies two stamps whose anchors are equal or 0 |
| Unmerge (STAMP) | Keeps a factor, with the cofactor as a free witness |
| StretchExt ([STRETCH]), StretchJoin | Extend a stretch by up to 24 blocks, or join two, across epochs too. The members are any of the anchors passed |
| Lift (ACTS or STAMP, STRETCH) | Moves the anchor from the stretch's start, or a member, to its end |
| Id | Copies its child. Under $\mathrm{Rel}$ it rerandomizes |
| Drop | Discards the columns of a TREE, SEG, NOTE, ACTS or OK only |
| Unanchor (STAMP) | Takes one bundle root $b$, and nothing else, into a stamp with anchor 0 |

#### 6. Spend authority

These rules take the place of randomized keys and threshold signatures on curves. The device makes a lattice signature, and the host hides it by verifying it in a step. Appendix D has the circuits and theorems.

**Keys.** A key has ML-DSA-87's parameters and is derived from the seed, a path and the text that defines $\mathsf{alg}$. Key generation differs from FIPS 204 in one line: all keys share the matrix seed $\rho$. So a hardware module that imports only seeds cannot hold them. Each $\mathsf{alg}$ fixes its text, $\rho$, $`H_{\mathsf{kd}}`$, $`H_{\mathsf{kn}}`$, $H_c$ and the challenge map. Signing is hedged and keeps no state.

**The check.** In both variants 512 constraints check that, for ML-DSA's matrix $A$, challenge $c$ and response $z$,

```math
Az-2^{13}ct_1=2\gamma_2w_1+e+qK\quad\text{in }\mathbb Z[X]/(X^{256}+1).
```

Here $\gamma_2$ and $q$ are as in FIPS 204, $w_1$ is the high part of the left side after hints, $e$ is the small remainder, and $K$ is the carry modulo $q$. The witness holds $z$, $e$, $w_1$, $t_1$ and $K$ as bits, each within its exact range, with at most 75 hints. So few constraints suffice because a word packs four of the eight equations at radix $2^{54}$, and the negacyclic transform over $\mathbb F$ is only wiring. The variants differ in the challenge.

- In the *Poseidon variant*, $H_c(\mathsf{kd},\mathsf{msg},\mathsf{ak},w_1)$ picks $c$ from FIPS 204's set $`B_{60}`$, and the check is one step. The seed of the signer's masking vector also binds the firmware's digest, a self-test value, $\mathsf{kd}$, $\mathsf{ak}$ and $\mathsf{msg}$. Otherwise two builds of our signer with the same randomness could answer two challenges with one masking vector, which reveals the key, as in the fault attacks of [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355).
- The *standard variant* signs $`H_{\mathsf{ms}}(\mathsf{msg},\mathsf{ak})`$ in FIPS 204's pure mode, with a context string. Two Kec steps check 11 Keccak permutations and SampleInBall, and Alg checks the equation. A step of its own joins further signers. Kec keeps integers in the columns of its absent children, so the shortness checks of an empty slot are never switched off.

**Thresholds.** Sig opens the policy and counts down from $t$ over strictly rising leaf indices. It may open up to four policies on one $\mathsf{msg}$.

**Order.** The roots $d_i$ and $f$ never read $m$ or a signature, and $b$ never reads the anchor, $x$, the pairs or the fee. After approval the host runs Sig $t$ times, then Join and the masking step. Or it releases a stamp of $b$ alone with anchor 0, which we write $`\{b\}`$, and anyone can merge that with the rest. One $b$ serves every renewal and fee change.

#### 7. Balance and co-payers

These rules take the place of value commitments and the binding signature. For one payer, Join walks $L$ once and opens every position under one mask, with a hidden selector for its kind. It requires an OK child that is on the $\mathsf{msg}$ of $m$ and that mask and needs no more signatures, and each $\mathsf{au}$ to be nonzero and among that child's policies. It adds up the values with their signs. It ignores $\mathsf{com}$ and $\mathsf{flo}$. Join has room for $n_1\le24$, and a larger bundle uses Part and PClose, below.

Co-payers do the same in *parts*, one for each mask, and anyone can merge the parts. That raises two problems. First, a part's sum is its owner's net contribution, which should stay hidden. So each pair of parties shares a secret $r$, a *pair pad*, which one adds to its sum and the other subtracts. Each also records a tag of $r$ as a root, the first in a plus polynomial and the second in a minus polynomial. When the merged polynomials are equal, the pads have canceled.

Second, a device that approves a contribution cannot see the other parts, and one of them might pocket it. So the signed message names the positions $\mathsf{com}$ of the deal's common outputs, and sets a *floor*: no part but $\mathsf{com}$ may take out more than it spends, except that the fee payer may take up to $\mathsf{flo}-1$ more. The value $\mathsf{flo}=0$ turns the floor off.

**Steps.** A PART carries $`M=H_{\mathsf{sc}}(m,\mathsf{com},\mathsf{flo})`$, $D$, $n_1$, the sum $\mathsf{cov}$ of $2^i$ over the opened positions, their count $\mathsf{cnt}$, and a sum $z$. A bit $\mathsf{pd}$ says whether its columns $\mathsf{lo}$ and $\mathsf{hi}$ hold the plus and minus polynomials. Drop refuses this type.

- *Part* walks $L$ as Join does, and opens exactly the positions of its mask. Every such step recomputes $M$, with $`\mathsf{flo}<2^{52}`$. Until the walk ends the part is *open*, and $\mathsf{pd}=0$. It closes with $\mathsf{cov}=\mathsf{mask}$ and $\mathsf{cnt}\ne0$, and then drops its policies and mask.
- *The floor* is tested at closing, on the sum $\mathsf{val}$ before this step's pads. Unless $\mathsf{flo}=0$ or $\mathsf{mask}=\mathsf{com}$, it requires $\mathsf{val}\in[0,2^{64})$, after adding $\mathsf{flo}-1$ if this step opened $a_F$.
- *PMerge* takes one or two closed parts with equal $M$, $D$ and $n_1$, and adds their $\mathsf{cov}$, $\mathsf{cnt}$ and $z$. The count stays below 256.
- *Pads.* Either step may add three pads and subtract six. A pad with secrets $(s,r)$ has the tag $`g=H_{\mathsf{ed}}(s,r,M)`$, and one bit controls both the change of $z$ by $\pm r$ and the factor $X-g$. Let $A$ and $B$ be the new plus and minus factors, times the $\mathsf{lo}$ and $\mathsf{hi}$ of children with $\mathsf{pd}=1$. The output has either $\mathsf{pd}=1$ and $(\mathsf{lo},\mathsf{hi})=(A,B)$, or $\mathsf{pd}=0$ and $A=B$.
- *PClose* takes a closed part and requires $\mathsf{pd}=0$, $\mathsf{cnt}=n_1\le240$ and $\mathsf{cov}=2^{n_1}-1$. It opens $M$ and makes the root $b$, with $\mathsf{vbal}=z$.

**The joint session.** We follow the blind mode of [joint payments with session memory only](../wallets/session-memory-joint-payments.md), with descriptors and digests of slot halves in place of its cell digests. Its state lives in memory or a throwaway file. There are $k\le91$ parties, though the bound on refusals in Appendix C covers whoever joins the parts only for $k\le16$.

The *layout* $\mathsf{lay}$ lists $k$, $c$, each position's owner, $\mathsf{com}$ and its maker, $\mathsf{flo}$, $\mathsf{vbal}$, the transparent data, $\mathsf{dl}$, and a height $h_0$ with its block hash. The session id $\mathsf{sid}$ covers the layout, all hellos and the parameter text, which names the session's KEM. The context $\mathsf{ctx}$ covers $\mathsf{sid}$ and all drafts. A party sends four times, each a fixed time after its trigger, and any edit means a new Hello. Defaults, codes and the rules A5 and H1 to H5 are in Section 9.

1. *Hello* runs only on a user's act, for a stated net, and sends a nonce and an encapsulation key for this session. Before any private read, it tests that $h_0$ is one of the party's two newest default heights, and that $\mathsf{dl}$ is the default for it. It chooses inputs under the older height. It refuses unless the inputs lie under $h_0$, the party owns its label positions, positions $4c-4$ and $4c-1$ have one owner, and each own mask meets the floor. Whatever the inputs, the wait of Section 8 must be over for the epoch of $\mathsf{dl}$. Hello has one answer time, but it leaks whether the party can fund its net. The party's randomness $r_0$ is hedged with the layout, $\mathsf{com}$, the transparent data, its codes and its positions.
2. *Draft* sends the party's descriptors and digests, and an encapsulation to every peer. The users compare $\mathrm G(\mathsf{show};\mathsf{sid})$ away from the relay. The common outputs are built under the throwaway key $\mathrm F(r_0;\mathsf{com},\mathsf{sid})$ and opened to each party over a private link, whose host tests them by A5. Then the users approve. H1 to H5 run at Hello and again before approval, and no joint mask holds a void.
3. *The part* is released after the *Gate*, which checks the drafts and the party's own signatures. It needs block $h_0$ on the chain, and takes no input but the session and the drafts. Parties $p$ and $q$ derive a pair key $`k_{pq}`$, the $`\psi_{pq}`$ of the page on joint payments, from their two encapsulated keys and $\mathsf{ctx}$. It gives $s$ and $r$ as 254-bit words, and party $p$ adds $r$ if $`(q-p)\bmod k<k/2`$, or on a tie if $`p<q`$. A party merges all its masks, with $\mathsf{com}$ if it is the maker, and adds a pad for every peer. Only that object leaves, and a party that joins the parts uses the same one. Whoever receives a part tests that $\deg\mathsf{lo}+\deg\mathsf{hi}$ is the number of pads that the layout implies.
4. *The facts* follow once $`\{b\}`$ verifies, and no sooner: a party's pairs, slot halves and roots $d_i$. The owner of $a_F$ adds $f$, the fee, $`\mathsf{cm}_F`$ and transparent signatures, and the maker of $\mathsf{com}$ adds its roots. A party sends them only if none of its inputs has been spent meanwhile. The anchor is one of the party's two newest default heights $h\ge h_0$, with its default $x\le\mathsf{dl}$, and $x+64\le\mathsf{dl}$ the first time.

The joiner's last steps are a round (Section 9). It lifts to its own $h$, and asks for the fourth send again if $x$ is not that height's default. A renewal repeats that send for everyone.

#### 8. Sync

To spend an old note, a wallet must show that none of its past nullifiers was recorded. An *evidence builder* sorts each closed epoch into buckets, and publishes them as the *evidence file* with a TREE object. These rules say how a wallet turns that into a NOTE, and they aim to keep its reads and its timing from depending on which notes it holds. *Build* is the wallet's routine that lays out a payment for approval, and *Prove* makes a version of it.

**Reads.** No version that shows $`\mathsf{nf}_j`$ is mined after $\mathsf{cl}(j)$, and a default Build first needs epoch $j$ when $x+64$ reaches epoch $j+2$, which is $E-117=3{,}979$ blocks later. No evidence for it is read or requested before $`\mathsf{rd}(j)=\mathsf{cl}(j)+E_{j+1}/2`$. Every wallet reads headers, whole bodies, all chunk names and each TREE, as a function of its range of heights and its mode. It may read the stream in place of bodies, but then its memo fetches show. It proves a note's inclusion by NoteInit, from the chunk that it saw in the stream.

The shift $R_0$ is $H(T_j)$, or the hash of a seed that the builder keeps secret, with its PCL objects, until the epoch closes. A wallet accepts a foreign object only if it passes $\mathrm{Dec}$ and admission, and its public part equals what the wallet computes from the chain and its request. For a TREE this includes $R_0$, depth 0 and a flag that no bucket is missing.

**Mode W (whole files)** is the default. The wallet reads all of file $j$, as coefficients and commitments, or as a class label for each value that it buffered from the stream. A flaw that affected only some notes could single them out, so the wallet accepts the file only if all of it passes these tests.

- Every class string has a bucket within Seg's path length, and each bucket sits at one place.
- Every bucket is monic, canonically encoded and under the size cap, and passes test CI.
- The buckets partition $`\mathsf{Base}_j`$, by a comparison of products at $\mathrm F(\mathsf{hk};\mathsf{net},j)$ or at a fresh, cached point. Here $\mathsf{hk}$ is the host's secret hedge key.
- The commitments pass a linear test, drawn from fresh randomness, $\mathsf{hk}$, $\mathsf{vk}$, $T_j$ and the file's digest, and their names give the tree's root.

The wallet keeps the *exclusion path*, a bucket with its path, of each note unspent at $\mathsf{rd}(j)-128$, and runs Seg and Bind itself. Scans start at $\mathsf{cl}(j-1)-G+2$ for an epoch $j$ with $\mathsf{cl}(j-1)$ more than $\Lambda+\Omega+G$ below the wallet's birthday, and earlier files stay unread.

**Mode C (sync service)** is optional. For each note unspent 128 blocks below the tip, the wallet sends a service the nullifiers of the epochs read, and gets back a SEG over a secret, authenticated link. It does the same for decoy notes, derived as $\mathrm F(\mathsf{vs};\mathsf{virt},\dots)$ from its view seed, the network, the account version, a fixed text for their distribution and a counter. No branch id, KEM id or $\mathsf{vk}$ enters, or an upgrade would unmask every decoy. The wallet gives one *verdict*: it accepts all the returned segments, real and decoy, or none of them. The service runs test CI on its buckets, and Theorem E4(C) of Appendix E (windows and sync) says what the service learns.

**The wait.** A wallet with only new notes needs no evidence, but by paying while others wait it would show their age. So all wallets wait alike. Let $e$ be the epoch of $x+64$, or for a renewal that of its own $x$. Build and every Prove wait until the TREE and the file are served for all $j\le e-2$, and in mode C also for the verdict. In mode W they wait until both are accepted, and then, after reading $k>0$ epochs, for a further time

```math
M\nu\,(\lceil k/2\rceil+\lceil k/B\rceil+2).
```

Here $M$ notes and a step time $\nu$ are branch constants, and $B$ is the number of epochs per Bind. Spare tries are added as in Appendix F (retries), Section 4. Then the wallet draws its anchor and expiry. If epoch $e-2$ is now unread, it reads it and repeats the wait, whatever its inputs.

In that time Seg and Bind run for the first $M$ live notes, ordered by value and then position, and notes under the dust floor are not live. Later notes keep their exclusion paths, in that order, under a fixed quota, or else wait for a rescan by the user, which shows. The *cache height*, up to which the wallet counts itself synced, advances only at the fixed time. A note is spendable exactly when it is synced to $e-2$. If proving overruns, the wait is not extended, and the note is just not yet spendable. Payers can push a wallet past $M$ with small gifts. We leave $M$, $\nu$, the dust floor and the quota unset. With $M=1{,}000$ and $\nu=70$ ms, the time of the slowest sync step, one epoch takes 4,000 steps or 4.7 minutes, and about 10 minutes with spare tries. A five-year restore waits about 5.2 hours before spare tries.

**Restores.** NOTE and SEG objects and exclusion paths are caches, named by $T$ and $\mathsf{vk}$. A note that the scan did not find, or a new $\mathsf{vk}$, resets the range to the scan's start. A restore reads all bodies from there, about 8 TB per year at 100 transactions per second, so funds after a loss rest on unpaid archives. Appendix E (windows and sync), Section 4 explores other modes.

**Profile N.** If this profile is chosen at genesis, validators make the evidence themselves, as a sorted *epoch tree*. There is then no builder, no file test, and no PCL, TREE, PAIR, $c_j$ or $R_0$. Rules K0, K5 and K8 change as follows.

- The list $`V_j=(v_0,\dots,v_{N-1})`$ holds, in rising order, the distinct values of $`\mathsf{Base}_j`$ and the sentinels $0$, $2^{253}$, $2^{254}$ and $p-1$. It is continued by $p-1$. Leaf $`i<\lceil(N-1)/3\rceil`$ is $`H_{\mathsf{gap}}(v_{3i},\dots,v_{3i+3})`$. Each level is padded to a multiple of 4 with $`H_{\mathsf{empty}}(0)`$ and hashed by $`H_{\mathsf{node}}`$, up to a root $s_j$. The word $`\mathsf{lf}_j`$ is $\mathrm{B2}$ of the $N$ values, in 32 little-endian bytes each.
- The header of block $`\mathsf{fl}(j)=\mathsf{cl}(j)+E_{j+1}/4`$ carries $`(s_j,\mathsf{lf}_j)`$, which validators recompute. Before its anchor that block sets $`T_j=H_{\mathsf{fil}}(T_{j-1},j,s_j,H_{\mathsf{leaf}}(\mathsf{lf}_j,r_j))`$, which is undo data. Until then $`T_j=H_{\mathsf{empty}}(1)`$. The anchor's last word is $\mathrm{B2}$ of each chunk's epoch and $\mathsf{lh}$, and of $\mathsf{pool}$.
- K0 has $5.5\times10^7$ in place of $4^{13}$. K8 fixes gap, fil, gen, the sentinels and the definition of $`\mathsf{lf}_j`$ in place of st, op and ec. A joining validator opens the anchors at the tip and 128 blocks below, and tests old trees as wallets do.

A value is now excluded by showing its two neighbors in a leaf. A new step, Ext ([NOTE]), does so for a note's nullifiers in three epochs, or two above depth 14. In both modes a wallet reads one fixed level of each tree whole. Before Build or Prove it checks that this level has exactly the size implied by its own count of the streamed values, and hashes to $s_j$. It also waits $4c-1$ more step times. It never sends a service a commitment. Light wallets and joining validators cannot check $s_j$ itself. Appendix E (profile N) gives the steps, the wallet's schedule and the costs.

**Profile N+** also names chunks by hash trees, so that columns, test CI and the name function leave consensus. K5 then has 1,024 for 3,712 and no halving. A chunk's name is the root of an $`H_{\mathsf{node}}`$ tree of depth 5, with unused leaves $`H_{\mathsf{empty}}(0)`$, and $r_j$ has depth 11 over empty subtrees, also for $`j<0`$. These three constants are fixed forever. They allow $\lfloor4^{11}/(E_j+192)\rfloor=978$ chunks per block, or about 3,300 transactions per second at our $E$. A mode C wallet keeps its commitment's path. Profiles N and N+ are specified for the default profile and the Poseidon variant only.

#### 9. Keys, delivery, device and wallet

These rules lie outside consensus. They let a wallet find its notes from keys and the chain alone, let a device that holds only a seed show what a payment costs, and keep a retry from paying twice. Where we say nothing, the rules are those of [the cell design](cell-design.md), Sections B.2 to B.8 and B.10. Appendix F has the proofs.

**Keys.** A member consists of $\mathsf{kd}$, which replaces the cell design's pair of key digest and upgrade word in all its rules, and some view bytes. Both are derived from the seed and a path. Keys also hash the text of the account version $\mathsf{ver}$, which fixes forever the signature scheme, key tree, tags and derivations. In a shared account the view bytes also hash $t$ and every member's $\mathsf{kd}$. The account's record $Z$ lists its network $\mathsf{net}$, version, kind, index, threshold and members, and hashes to the view seed $\mathsf{vs}$. The upgrade word is an $\mathrm{H2}$ hash of $\mathrm{H2}(\mathsf{vs})$ and the member list, so $\mathsf{ak}$ binds all of $Z$.

The nullifier key is $\mathsf{nk}=\mathrm{H2}(\mathrm F(\mathsf{vs};\mathsf{nk}),\mathsf{ak},\mathsf{uw})$. From $\mathsf{vr}=\mathrm F(\mathsf{vs};\mathsf{vr})$, the PRF gives the incoming, change and outgoing keys $\mathsf{iv}$, $\mathsf{chg}$ and $\mathsf{ovk}$. Own notes go to the one internal key $`\mathsf{pk}_0=H_{\mathsf{pk}}(\mathsf{ow},\mathrm F(\mathsf{chg};\mathsf{bl},\mathsf{ow}))`$.

Capabilities descend from the seed to $\mathsf{sak}$, which is $Z$ with the members' public keys, and then to the full viewing key $\mathsf{fvk}=(\mathsf{ak},\mathsf{nk},\mathsf{vr})$. That gives the proving key $\mathsf{pak}=(\mathsf{ak},\mathsf{nk})$, $\mathsf{ovk}$, $(\mathsf{chg},\mathsf{ow})$ and the incoming viewing key $\mathsf{ivk}$, which gives addresses and the detection key $\mathsf{dtk}$. The device can export each level below the seed, and the hedge key $\mathsf{hk}$ goes with $\mathsf{sak}$. At enrollment it releases $\mathsf{kd}$, with the public key in the standard variant, before the view bytes. A signature's randomness hashes the key, the firmware build, $\mathsf{msg}$, $\mathsf{ak}$ and 256 bits from the device.

**Codes (rule TK).** K4 already refuses a repeated pad, so two attempts that share a pad exclude each other while it stays in the window. We therefore derive the pad of each *line*, a payment on the device's screen, from a *code* $\mathsf{rid}=(\mathsf{xp},\mathsf{id})$ shown beside it:

```math
\theta=\mathrm F(\mathsf{ovk};\mathsf{tok},\mathsf{rid}),\qquad \mathsf{pad}=H_{\mathsf{pad}}(\theta,\mathsf{ak}).
```

Nothing else enters, so the pad survives an edit of the address, value or text. The height $\mathsf{xp}$ has $64\mid\mathsf{xp}+1\le2^{31}$, and the device keeps a paying line's deadline within $\Omega=2{,}048$ blocks below it. A *drawn* code has an 8-byte $\mathsf{id}$, not 0, from Build's randomness, and $\mathsf{xp}=x+\Omega$ for the first Build's default $x$. By a setting that is off by default, a code may instead come from a *payee reference*, an $\mathsf{xp}$ and 16 bytes at the start of the memo's text. Its $\mathsf{id}$ is then a 32-byte $\mathrm{H2}$ hash of the address and the reference, used under a tag of its own.

Three kinds of zero output exist only to carry a pad. A *lock* gives a code to a transparent output or a joint deal. A *hold* repeats the pad of an earlier code for the same debt. A *void* uses up a code without paying.

**Delivery.** Each branch has one option in the cell design's KEM slot, DK (sizes are in Appendix F (keys and delivery), Section 2).

- Wrapped ML-KEM-1024 (MK) puts an account's addresses in 8 linkable classes, so it lacks [unlimited unlinkable addresses](../../goals.md#z4).
- [Our diversified KEM](../delivery/lwe-diversified-addresses.md) has a Gaussian set (L34) and an eight-sample set, on ML-DSA-87's instance (D87).
- A one-time invoice (IV) sends the diversifier in the clear, so a second payment to it is linked on chain.

Encryption is bound to a label $\mathsf{ad}$ that only an approval can put on chain: $\mathrm{B2}$ of the position's pad, or for the fee slot $`\mathrm{B2}(a_{4c-4})`$ under another personalization. Since a retry repeats the pad, the sender's KEM seed $\mu_s$ also hashes the descriptor $a_l$ at an own label position $l$. The note key $k$ gives $\mathsf{rcm}=\mathrm F(k;\mathsf{pk},v,\psi)$, or $`\mathrm F(k;\mathsf{pk}_0,w)`$ for the fee slot. The blinders of dummies and own notes are $\mathrm{B2}$ hashes of fresh randomness. That randomness, which also gives $\theta_0$, $\theta_F$ and filler, is hedged with the cell design's *intent* $V$, a hash of the whole plan. Here $V$ covers the input notes, masks, $\mathsf{com}$, $\mathsf{flo}$, codes, $\mathsf{cap}$, $\mathsf{dl}$, $c$, $E$ and $G$.

The record $\mathsf{out}$ holds, masked, the address's short form, the 8-byte $\mathsf{id}$ or 0, $\lfloor\mathsf{xp}/64\rfloor$ in 25 bits, and $2\lfloor l/4\rfloor+(l\bmod4)$ in 7 bits. A payer who wants no record sets a secret $\mathsf{fs}\ne0$. But $\theta$ does not hash $\mathsf{fs}$, so a holder of $\mathsf{fvk}$ who has the code, or searches its 8 bytes, still reads the value, though not the address.

The fee slot is the change, and $w$ travels in the last $\mathsf{ho}$. With several accounts, $w$ is the lesser of the change and its account's input, and the rest fills one own note per other account, up to that account's input. Idle positions $4j+2$ and $4j+3$ are own notes of value 0, which are never synced.

A scan tries each $\mathsf{hp}$ both as a receipt (In) and as an own note (Own), and each $\mathsf{ho}$ as an own note. It credits by $(\mathsf{cm},e_0)$, and a memo that fails its tag loses only its text. The trial Sent opens $\mathsf{out}$ and checks both $\mathsf{cm}$ and the pad. Poseidon trials are unconditional, or gated and paced so that they delay no read.

**Approval.** Spend keys sign only in the device's calls APPROVE and ATTEST. Transparent keys sign elsewhere only at $c=0$, where the signing code computes the empty digests itself.

APPROVE names either one shared account or up to four single accounts of this seed, and gives the transaction, $\mathsf{mask}$, $\mathsf{com}$, $\mathsf{flo}$, $\mathsf{dl}$ and the openings. The device recomputes every descriptor that it signs for, and sorts the value into what comes *in*, what is *kept*, and what goes to *named* payees. Whatever it cannot place, it shows as *rest*. Let $u=4c-1$ be the last position.

- **A1 (frame).** The accounts share a network, and the branch id, $\mathsf{ver}$ and $\mathsf{alg}$ are in the device's table. Also $1\le c\le60$, $`0<\mathsf{mask}<2^{4c}`$, $`\mathsf{com}<2^{4c}`$ and $`\mathsf{dl}<2^{32}`$, and $\mathsf{flo}=0$ implies $\mathsf{com}=0$. Every value, $\mathsf{cap}$, $\mathsf{flo}$ and the running sums of transparent inputs and of outputs are at most $\mathsf{MAX}$. A shared account has $n\ge2$ and an index of at least 64. Keys come from the seed hashed with the network, $\mathsf{ver}$, $\mathsf{alg}$, kind, index, $t$ and $n$. The device recomputes $m$ from $\mathsf{vbal}$, $L$ and all transparent data. It reads whole, at its index, each slot half that serves a pay, own or fee position of $\mathsf{mask}$ or $\mathsf{com}$, and the others as digests.
- **A2 (positions).** Each position $i$ of the mask has a declared type and account, and every account occurs. The device recomputes the descriptor under that account's $\mathsf{ak}$ and compares it with $L$. The host supplies $\theta_0$, $\theta_F$, randomness, codes, $\psi$, $\mathsf{fs}$ and the $\mathsf{id}$ of spends and dummies.
  - A *spend* has the blinder $`H_{\mathsf{th}}(\theta_0,\mathsf{dl})`$, and its value counts as in. A *dummy* has a $\mathrm{B2}$ blinder and value 0.
  - A *pay* line sits at $4j+2$, with a payable address and at most 510 bytes of text. The device derives $\theta$ from the code, and then $\mathsf{ad}=\mathrm{B2}(\psi)$ (a proof forces the host's $\psi$ to be the pad), $\mu_s$, $\mathsf{ct}$, $k$, $\mathsf{rcm}$, $\mathsf{cm}$, $\mathsf{hp}$, $\mathsf{out}$ and $\mathsf{mem}$. Encryption must succeed, and the value is named. Its code has a 32-byte $\mathsf{id}$ only for a declared payee reference, which the device reads from the text, with $\mathsf{fs}=0$.
  - An *own* note sits at $4j+2$ or $4j+3$. The device derives its $\mathrm{B2}$ blinder, $k$, $\mathsf{rcm}$, $\mathsf{cm}$ and header, and the value is kept.
  - The *fee* slot sits at $u$, where nothing else may, with $\mathsf{cap}\le w$ and a spend or dummy of the mask at $u-3$. The device derives $k$, $\mathsf{rcm}$, $\mathsf{id}$ and $\mathsf{ho}$, and $w-\mathsf{cap}$ is kept. If $u$ is not in the mask, $\mathsf{cap}=0$. Here and for own notes, only values at or above the dust floor count as kept.
  - A *lock*, *hold* or *void* has $\theta$ from its code, and is a note of value 0 to $`\mathsf{pk}_0`$. Its $\mathsf{rcm}$ is $\mathrm F(\mathsf{ovk};\mathsf{lock},\psi,a_l)$, or $\mathrm F(\mathsf{ovk};\mathsf{void},\psi)$ for a void. There is one lock for each named transparent output, under $u$'s account, one more if $\mathsf{flo}\ne0$, and no other. A hold names a pay line or lock of the mask.
  - Every $l$ is a label position with a spend or dummy of the mask. Every code has $64\mid\mathsf{xp}+1\le2^{31}$ and $\mathsf{xp}-\Omega\le\mathsf{dl}$, and an $\mathsf{id}$ of 32 bytes or a nonzero one of 8. Pay lines and locks also have $\mathsf{dl}\le\mathsf{xp}$. An account with a code has a spend in the mask, or is $u$'s account and has transparent inputs.
- **A3 (transparent data).** If $u$ is in the mask, the lock time and expiry are 0, and every transparent output has an address script and is named. Transparent inputs are allowed only if $u$'s account is single and all are single-key inputs under its index. They count as in, are shown apart, and are signed. The fixed fee $\varphi\ge0$ is shown, and anything else is refused. If $u$ is not in the mask, transparent data is neither counted nor signed, and $\varphi$ counts as 0. If rest is then positive, $\mathsf{vbal}$ and all transparent outputs are shown, marked "not only for you".
- **A4 (several accounts).** If there are several accounts, none keeps more than it puts in.
- **A5 (floor).** If $\mathsf{flo}\ne0$, there is no transparent input, $\mathsf{mask}$ and $\mathsf{com}$ are disjoint, and the mask's net meets the floor. Each position of $\mathsf{com}$ is some $4j+2$. It is recomputed as a pay line, but for $\mathsf{out}$, from a given address, canonical $\mu_s$ (0 for an invoice), $\theta$, $\mathsf{au}$, $\psi$, value and text, and is shown as "made, not only for you". Every transparent output has an address script and is shown, with $\mathsf{vbal}$ less their sum as $\varphi$. The screen says that rest goes only to these lines, these outputs, $\varphi$ and, up to $\mathsf{flo}-1$, the fee payer.
- **A6 (screen).** Each account gets its *banner*, the text that identifies it, with the sums in and kept and the number of kept notes. Under it stand its named lines, each with the payee's full fingerprint or transparent address, the value, the text, and "no sent record" if $\mathsf{fs}\ne0$. Every code appears under its own account's banner: those of lines and of the deal, holds as "replaces code", and voids as "cancels code". A code is marked "late: check elsewhere that it is unpaid" if $\mathsf{dl}>\mathsf{xp}$, and a payee reference "once only, record kept". Then come $\varphi$, "fee up to" $\mathsf{cap}$ more, and rest, which is in less kept, named, $\mathsf{cap}$ and, if $u$ is in the mask, $\varphi$. The part of rest that is own dust is shown apart. Last come the branch id, "valid to height $\mathsf{dl}$" with a date, the lines of $\mathsf{com}$, $\mathsf{flo}-1$, $m$ and $\mathsf{msg}$. A mask with neither a spend nor $u$ shows "no deadline".
- **A7 (reply).** Paging, the approval, the single draw of randomness and the double run follow rule D6 of the cell design. The device releases one signature on $\mathsf{msg}$ and $\mathsf{ak}$ per account, and one per transparent input of A3.

**The user's duties** are U0 to U4 of the cell design, with $\mathsf{dl}$ as the deadline. Duty U1 is to approve only a screen that is acceptable on its own, never netting two, and to expect that it may pay until its deadline is 128 blocks deep in a view of the chain other than the host's. The user refuses a deadline more than $G+1{,}216$ blocks above the tip of such a view, or $\Omega$ on a retry or their own request.

A new approval for a debt is safe if each earlier paying approval either has run out unpaid, with its deadline 128 blocks deep in such a view (duty U1), or has its code on the new screen, unmarked and under the same banner as before (Appendix F (retries), Theorem 1). Two approvals of one $m$ can both run unless they share a code. With the floor off, rest is lost, and the user accepts it only as dust. With the floor on, they accept it only if the lines of $\mathsf{com}$ together are this deal, there is no transparent output, and $\varphi$ and $\mathsf{flo}-1$ are the agreed fees. They accept more kept notes than accounts only if they asked for them.

By A3, a device that signs for $a_F$ refuses transparent inputs under keys of another seed. A payment with such inputs needs $a_F$ under a host's key, and a transparent expiry equal to $\mathsf{dl}$. That shows the deadline, so it is then always $x+1{,}216$, and payee references that would move it are refused.

**Attestations.** The call ATTEST lets an account prove something to a verifier with the same steps, on a pretend bundle $L'$. The device signs it under a full mask, with $\mathsf{com}=\mathsf{flo}=0$ and the host's blinders for added descriptors. In place of a sighash it uses $m'$, a $\mathrm{B2}$ hash under the tag attest of the branch id, the kind, the subject, a nonce $\nu$, $L'$ and a text.

- PAYER has the subject $(\mathsf{txid},i,a_i)$. The device recomputes $a_i$ as the account's pay line with $\mathsf{fs}=0$, without A2's tests on deadlines and spends, and shows it. $L'$ is $a_i$, a spend of equal value and a zero fee slot, the last two with $\mathsf{id}=0$, and $\mathsf{vbal}=0$. The verifier checks the root $b'$, and that $L'$ starts with the descriptor of the mined position where it found its own note. This shows control of that position's $\mathsf{au}$, not who funded it. For a line of $\mathsf{com}$ only the maker has that, as A5's screen says, so a joint payment's terms of refund and delivery go in that line's text and outrank PAYER.
- ADDR has an address's fingerprint as its subject. $L'$ spends a pretend note $`\mathsf{cm}^*`$ of value 1 at that address, with $(\mathsf{rcm},\psi)=\mathrm G(\nu,\text{subject},\text{text})$, beside a fee slot with $w=\mathsf{cap}=\mathsf{fee}=0$, and $\mathsf{vbal}=1$. With $U$ and $j_1$ as in K8, both 0 until $E$ changes, $x=\mathsf{dl}=U$. The anchor has $k=j_1$, an $r_k$ over the one chunk $`\{\mathsf{cm}^*\}`$, and other words $\mathrm G(\nu,i)$. The verifier checks all three roots.

**Views.** A renewal or a change of fee needs the blinder $\theta_F$. The building host, co-signers' hosts and the prover of the *closing step*, the fused Sig and Join that also proves the fee, hold it, and can raise the fee up to $\mathsf{cap}$. The hosts also have the witnesses of the spends, and so can renew up to $\mathsf{dl}$. The prover of the closing step sees $m$ and the openings of all descriptors, but those are not enough to prove a spend again. Spend provers, earlier Sig provers and viewers do not get $\theta_F$ if the host's randomness is fresh or $\mathsf{hk}$ is hidden, and we assume that they then cannot renew (Appendix B, Theorem V(ii)). A Sig prover sees the key, $\mathsf{ak}$, $\mathsf{uw}$, $t$ and $m$, and links every txid that it serves. Whoever saw a coded line's $\theta$ and $\mathsf{ak}$, even in a build never released, finds every build that carries its pad, and can test its value.

**Defaults.** A visible choice could mark a wallet, so all wallets share these defaults.

- *Anchor and expiry.* The anchor is that of block $h=8\lfloor(\mathsf{tip}-10)/8\rfloor$, and $x$ is the greatest legal value up to $h+G$.
- *Deadline.* Build fixes $\mathsf{dl}=x+64+\mathsf{sg}$, where $\mathsf{sg}$ allows 64 blocks for signing. It may be any multiple of 64 up to 1,152 for shared accounts or on request, and is exactly 1,152 in joint sessions. H3 may raise the deadline. The first release needs $x+64\le\mathsf{dl}$ and a tip at most $\mathsf{sg}$ above Build's, or else the wallet builds again.
- *Payee references.* One is taken exactly if $x+64\le\mathsf{xp}\le x+128+\Omega$, tested before any private read, and the deadline is cut to its $\mathsf{xp}$. A joint session refuses it if $`\mathsf{xp}<\mathsf{dl}`$. Two with no common deadline go in separate builds.
- *Fees.* The fixed fee is $`\varphi=(4c+\text{transparent actions})\,b_{\min}`$. The branch fixes how actions are counted from transparent sizes, and the price $`b_{\min}`$, which we leave unset and which replaces the cell design's moving price $b(h)$. The $\mathsf{fee}$ starts at 0 and has the *rungs* $0$, $\varphi$ and $3\varphi$, and $\mathsf{cap}$ is the highest rung up to $w$.
- *Bumps.* A bump is a user's act, and shows. It takes the next rung and keeps $x$, at the newest multiple of 8 up to the default $h$ whose default expiry is $x$. With fewer than 24 blocks left it follows the renewal instead.
- *Renewal.* The host that released renews once, on the same rung, with expiry $x+64$ and the anchor of block $x-23$. It proves ahead, again if that block changes, and sends a time $\Delta$ (below) after the tip reaches $x-11+(\mathrm F(\theta_F;x)\bmod5)$. No default release has an expiry more than 64 above the least one proved or read for its txid. Further renewals are a user's act and show, as does a release by a copy of the session that has read nothing.
- *Resending.* An evicted version is offered again every 8 blocks. A rebuild or cancel that meets a live relay record (Section 10) is proved ahead, and sent at no lower rung when the earlier version has 15 blocks left.

So on honest defaults, a retry that names no code can pay twice for 118 to 181 blocks from the first release, and until $\mathsf{dl}$ if another holder of $\theta_F$ keeps the session.

**Host rules.** The device makes one code safe within its range of deadlines. The host's part is to carry a debt from one range to the next. A drawn code has *eras* $`\mathsf{rid}_k=(\mathsf{xp}+k\Omega,\mathsf{id})`$, each with its own pad, and $k(y)$ is the least $k\ge0$ with $y\le\mathsf{xp}+k\Omega$. With $T$ the host's tip and $\mathsf{fin}=128$, era $k$ is *live* while $\mathsf{xp}+k\Omega+\mathsf{fin}>T$. A payee reference has era 0 only. The pad varies with the account, so a code belongs to one account, and paying from another is a change of code, even with the same $\mathsf{id}$.

Each signer's host keeps a *log*, as advice, of each debt's codes and each build's inputs and pads. A drawn code taken from a screen or from $\mathsf{out}$ is logged from $\mathsf{xp}-\Omega$. A pad counts as *recorded* once a mined version shows it, although it never enters $`\mathsf{Base}_j`$. Before APPROVE the host applies five rules.

- **H1 (inputs).** Inputs are prevouts or held, unspent notes, with $\mathsf{mk}$ recomputed, and $\mathsf{dl}\le T+\Omega-\mathsf{fin}$. The host reads its *own* versions, those with a held note's nullifier or an own transparent input, from height $\mathsf{xp}-\Omega-\Lambda-G$ of the first code. No pad of the mask may be recorded already. No descriptor but a void's is reused across bodies. A co-signer can still kill a pending version, by replaying the pad of its dummy or own note under another approval. The retry then keeps its code.
- **H2 (status).** Look up every recorded pad of every era of the debt's codes. It belongs to a void if the $`\mathsf{tg}_0`$ beside it is that era's void commitment. If one does not, stop and show it. The user may call it *foreign*, another debt's, only if Sent opens that position, or if the transparent data is shown and every position $4j+2$ of the version reads as an own spend, own note, lock or Sent line. Wait until voids and foreign pads are $\mathsf{fin}$ deep, unless canceling. Their eras are *closed*.
- **H3 (eras).** Raise $\mathsf{dl}$ until $k(\mathsf{dl})$ is closed for no drawn code, and is below no logged, read or typed era. Wait instead while H1 bars that, and always where the deadline shows: in joint sessions and with transparent keys of another seed. If a payee reference bars it, ask for a new request. Pay under era $k(\mathsf{dl})$. Hold era $k(\mathsf{dl})-1$, and both these eras of the debt's earlier codes (era 0 of a reference), wherever they are live and not closed. Do not refuse a plan for a higher deadline that these rules allow, with its holds, or for a further hold of an unrecorded era of the debt.
  - To *cancel*, void all those eras, with any input. The debt is canceled when the voids of the cancel's own version, and every pad not waited for, are $\mathsf{fin}$ deep, and H2 shows nothing else. A later approval under the code pays again.
  - An account that must hold but has no note or prevout is funded first. Or, after H2, it is dropped once each logged or read build under it has an input spent $\mathsf{fin}$ deep or has $\mathsf{dl}+\mathsf{fin}\le T$. A shared one is canceled apart and dropped. Either way of dropping can pay twice against a clone.
- **H4 (privacy).** For each logged or read build whose pad is repeated, also spend one of its inputs, the least by position. Suppose that one has none left, or that the code was typed and has no such build. Then wait until that era is not live, or go on at the user's act, which is safe but links payments (leak L1 of Appendix F (retries)). For a payee reference, the setting counts as that act.
- **H5 (advice).** Refuse a plan under an $\mathsf{id}$ logged for another debt, or a logged debt under another $\mathsf{id}$ or account without H3's holds, unless the user drops its codes and so risks paying twice. First show any logged, read or mined payment to the address within $\Omega$ blocks. Skip the inputs of other live versions until they expire, if funds allow. A new build drops the debt's older sessions.
  - Show own versions that are admitted or mined, and let the user name one by its $\mathsf{out}$, checked as in Sent. One with no readable code is named by its inputs, which excludes that version only. Every later build must then spend one of them, until one is spent $\mathsf{fin}$ deep or $x+\Lambda+\mathsf{fin}\le T$, and stops if that version is mined.

Prove stops if an input is spent, a pad is recorded, Build's branch has ended or $x>\mathsf{dl}$. Option I of Appendix F (retries) is off. Exclusion across eras (Theorems 2 and 3 there) assumes that an account's hosts hold the same notes, and that the user says "foreign" truly. Sections 0 and 3 there list the cases not covered and the leaks.

**Release rules.** These say what may leave a party, and when.

- Only mergeable proofs leave, except that miners and disclosures send a final proof of a release, and evidence over public data may travel in mode P. Wallets never merge their own versions or make final proofs of them. Roots $d_i$ travel only under the default anchor, or a bump's.
- NOTE, whose header shows $\mathsf{mk}$, and KEC, ACTS, OK and open PART stay among the account's hosts and provers, on secret, authenticated links.
- Named columns enter only steps in mode P. They never reach a blinding step: either its slot is unlinked, or a Drop in mode P runs for every payment. Unmerge, Lift and steps that output a set of more than 63 nonzero words also run in mode P, followed by $\mathrm{Rel}$ on Id. Lift tests its stretch as a received set.
- The prover's randomness binds its key, its random tape, its program, $\mathsf{vk}$, and the step with its witness, children and free columns. Blinding and private steps use column pads from the first try, under the key $\mathrm F(\mathsf{hk};\mathsf{node})$ on a host, and elsewhere under fresh randomness hedged with any secret held. A release that fails, or has no slim form, is made again from the same private inputs with a counter in the tape.
- If the *session file* of openings and signatures or $`\{b\}`$ is lost, the wallet builds again.

An anchor's age could show how long proving took. So the steps that need no anchor end first: caches, signatures, parts and $b$. Then comes a *round*. The wallet draws the default $(h,x)$ and proves under a fresh tape, and may use earlier roots with that $h$ and $x$. It sends exactly $\Delta=2c$ seconds after the draw, or starts a new round. A slow host may prove for both $h$ and $h+8$, testing the epoch and deadline at each, and send the one that was the default $\Delta$ earlier. Tips are polled at a fixed rate. After a wait that a block ends, the start is drawn over 8 blocks, except for the sends proved ahead above.

Rounds with fresh roots hide the work from observers who know the start only roughly, up to a statistical distance of the mean absolute difference in delay divided by the width of their uncertainty, under the hypotheses of Theorem 4 of Appendix F (retries). A payee at a till, a light server, provers and peers do know it. They see the work of the threshold and the signature variant, blurred only by the time that approval takes.

The ranked profile adds further rules, mostly to keep a private object's rank below the one at which it must travel.

- The stamp $`\{b\}`$ is made only by Join, PClose or the fused Sig and Join, with no ACTS or STAMP child, and goes to every holder of $\theta_F$. That costs 286 kB, and one more such step with its release. Hosts never use Unanchor.
- A step over a foreign STAMP counts as foreign. An own part of a stamp takes at most one cut and one lift on each path, and restarts from the uncut, unlifted object. Its other STAMP steps add roots, and at anchor 0 none of its sets is larger than the one released.
- A received ACTS is flushed or joined, never extended or lifted. Provers hand over OK or an open PART, and pair pads go on own parts only. A stamp that a delegated prover finishes travels point to point and is rerandomized once, with room for one retry.
- Caches are kept before Drop. A received NOTE, SEG or OK is forwarded as it is, so the account's next host sees where it came from.
- A bump is released at the first default height after the request if its default expiry is still $x$, and otherwise after the renewal. $\Delta$ must allow for the added steps.

#### 10. Relay and aggregation

Anyone can merge or cut a stamp without paying a fee. A relay that let an aggregate replace the versions in its mempool, or *pool* for short, would therefore let strangers rearrange that pool for free. So under *rule SV* only single versions are gossiped, and no aggregate, cut or final proof changes a pool. The rest of the rule limits the traffic that a spender or a peer can cause. It is policy rather than consensus, and Appendix F (relay) analyzes it in a model.

A message consists of a version's body, a height $h$ with its block hash, and an object: a mergeable proof with exactly the version's roots, at the anchor of block $h$. The clauses use these terms.

- A version's *keys* are $a_F$, every $`\mathsf{tg}_0`$ and $`\mathsf{tg}_1`$, and every transparent input. Versions that share a key compete for one place in the pool.
- Its *base fee* $\varphi_0$ is $`b_{\min}`$ for each of its $4c$ positions and each of its transparent actions, a count in the manner of ZIP 317. Its size is $`\mathsf{cells}=\varphi_0/(4b_{\min})`$. It is on *rung* $`r\in\{0,1,2\}`$ if $\mathsf{fee}=(2^r-1)\varphi_0$, so that with the base fee it pays $2^r\varphi_0$ in all.
- Its last usable height $`x^*`$ is the lesser of $x$ and the last height of the branch, and $`\mathsf{left}=x^*-\text{tip}`$.
- A relay has peers that it has *chosen*, and *inbound* peers that chose it. To *charge* a peer is to end the link. To *park* an offer is to set it aside until a later tip.

For blocks of $B$ cells, the pool holds $N=16B$ versions, the rate in S5 is $\rho=2B$ cells per block interval (75 s), and a relay has 8 chosen peers.

**S1 (shape).** These tests read only the message and the chain up to $h$. A message is dropped, with no charge, unless all of the following hold.

- The branch is known, and the transparent data meets the standardness rules.
- The fixed fee $\varphi$ is at least $\varphi_0$, the version is on a rung, and $\mathsf{cells}\le64$.
- The height $h$ is a multiple of 8, and $x$ is the default for $h$ under its branch's $G$.
- The prevouts are mature, they and the lock time lie at or below $h$, and the transparent expiry is 0 or at least $x$.
- The offer was no better than the body, in rung or in cells.

Those tests and S2 run first. The peer is then charged if the message fails K1, K6, the transparent authorization (under the consensus script flags only), $\mathrm{Dec}$, admission (in its integer form only), or the ranked profile's tests on ranks. It is also charged if one stage of S5 contradicts an earlier one, or if the object is not the canonical slim form of a child in mode B. Each branch fixes that form as one deterministic function. An object that has been swapped for another counts as "not found".

**S2 (time).** These tests are never charged. The offer is parked unless block $h$ is on the chain and $\text{tip}-h\ge8$. It is dropped unless K3 and K4 would hold in the next block, its transparent inputs are unspent, no block above $h$ shows $a_F$, and $\mathsf{left}\ge24$. So nothing enters relays in the last 24 blocks of a branch. A block prover asks only $\mathsf{left}\ge2$ of versions from its chosen peers.

**S3 (records).** A version that enters the pool leaves a *record* under each of its keys. A new version $V$ *passes* the record of $W$ on a shared key in exactly two cases.

- (a) It is a fee bump: it has the same txid, $`x^*_V\ge x^*_W`$ and a higher rung.
- (b) It is a successor: $`x^*_V>x^*_W`$ and $`\mathsf{left}_W<16`$, or $`\mathsf{left}_W<12`$ if the txid is the same. If $W$ is pooled or has the same txid, $V$ must also be on no lower rung.

A version must pass all the records on its keys, or it is parked. The pooled versions that it passes leave the pool and keep their records. A record ends, and its version leaves, when the tip reaches $`x^*`$, when a connected block shows one of its keys, or when a reorganization drops its block $h$ or makes it fail K3 or K4. Such a reorganization also ends the unpooled records of its txid.

**S4 (cap).** An entry that overfills the pool evicts one other version, drawn with private randomness and with weight $2^{-r}$ on rung $r$. An evicted version keeps its record, and may enter once more, 8 or more tips later. No other version with a record enters again.

**S5 (fetching).** An object is large, so a relay fetches in four stages and can stop at each. They are the *offer* ($\mathsf{vid}$, $h$, its block hash, $x$, rung and cells), the *head* (txid, mutable section, $a_F$ and transparent inputs), the body and the object. The tests of S2 to S4 run at each stage and before $\mathrm{Dec}$. The pool and the records change only after the last check, and no failure is remembered by $\mathsf{vid}$.

- *Intakes.* Chosen and inbound peers form two *intakes*, each of which admits $\rho$ cells per block interval. An intake has byte budgets, whose sizes are open, for offers, heads, bodies and wasted objects. A request reserves its size, which is refunded on entry, as are unsent bytes. A chosen peer has an eighth of each budget, and an inbound slot has at least one object's worth.
- *Draws.* Each peer's next offer is drawn with weight $2^r/\mathsf{cells}$, and then a peer is drawn with weight $1/\mathsf{cells}$ of that offer. An inbound peer has one request at a time, and a chosen peer $B/100$. A peer is asked for a $\mathsf{vid}$ once per tip, and a repeat is parked.
- *Rival offers.* An offer is *open* from its head until it is served, fails, or is canceled or parked. Its object falls due at a time fixed on arrival, or sooner once the older open offers on its keys have ended. For a chosen peer the delay is $2m$ seconds, where $m$ counts the other chosen peers with such offers, plus 1 if an inbound request is among those offers. For an inbound peer it is $2(1+\lceil\log_2(m+1)\rceil)$ seconds, where $m$ counts all peers with such offers. An inbound offer is never due in under 2 s, even if the older ones have ended.
- *When due.* The object waits once, until any request on its keys that is under 2 s old has reached that age (for an inbound offer, a request to a chosen peer), and then goes ahead of new draws. An entry cancels its rivals, and $\mathrm{Dec}$ runs on one object per key at a time.
- *Failures.* "Busy" and "not found" are legal answers. Failed requests and drops spend what they used from the peer's own budget of bytes and time, and the peer is not drawn while that is empty. Canceled requests spend nothing. Open heads are capped at 18 seconds' worth of $\rho$ for a chosen peer, and at one for an inbound peer. A request fails after 10 s, and 10 s of silence ends the link.
- *Parking.* A parked offer keeps one record or height that bars it, and wakes as a new offer at the tip where that bar ends or yields. A peer has at most $2N$ parked offers.

**S6 (serving).** A relay announces each entry to all its peers after a random delay. Of the versions in its pool, it serves a peer those that it announced to that peer, and those that it pooled before the previous tip. It lists the latter on connection, and every 8 blocks to the peers that chose it. Uploads from these lists share one cap, and come after fresh ones. It serves for 10 s what it has announced and then lost. Over budget, it answers "busy".

**S7 (reorganization).** When a block mines pooled versions, their objects are kept for 10 blocks. If the block is disconnected, they enter again by S2 to S4, needing only $\mathsf{left}\ge1$. The relay asks its peers once for the block's other versions.

**S8 (transparent transactions).** Transactions with $c=0$ have a relay policy and a mempool of their own. One that pays $\varphi_0$ from mined prevouts bars versions on its inputs while it is pooled, and displaces a version with $`\mathsf{left}<16`$, whose record stays. Any other yields to a version. Until its $\mathsf{left}$ falls below 16, a pooled version bars both kinds.

**Blocks.** For each block template, the block prover draws a lottery among its pooled versions. Each gets the *sort key* $\mathrm{Exp}(1)\cdot\mathsf{cells}/2^r$, with the exponential variable derived from a private seed, the $\mathsf{vid}$ and the template's number. Transactions with $c=0$ draw alike. The prover retests S2, apart from $\mathsf{left}$, and fills the block from the least key up, whatever aggregates it holds.

It then merges at equal anchors, cuts by Unmerge, lifts to height $`h^*=8\lfloor(\text{parent's height}-8)/8\rfloor`$, releases, and makes the final proof. It uses one stamp while the roots fit, carried by the transaction with the least txid. While it proves, it mines a cut of its last template. A miner that proves nothing hires a block prover, sends it a list or a fresh seed at each tip, and compares the result.

**Aggregates are caches.** Anyone may make one, from gossip or from other aggregates. The inner merges are steps in mode P that stay with their maker, and whatever leaves is released first. A block prover pulls aggregates over one hop, under a separate budget, and keeps the single versions too. An offer names an anchor at or below $`h^*`$, the $\mathsf{vid}$ of each version and any further roots. It is taken exactly if it saves at least 8 steps, net of its cut and lift.

Other objects go point to point, and can be rerandomized on the way: parts of a version, such as $`\{b\}`$, $`\{f\}`$ or the spends' roots, and a TREE (after Drop, released and in slim form). A wallet offers an unmined version again every 8 blocks, over a fresh link.

**In the ranked profile,** an aggregate has one expiry $x$, and $\lvert S\rvert$ counts all its roots. At a fixed anchor it allows no Id, cut or Unanchor that does not raise $\mathsf{can}$. So whoever pulls it cuts under a later anchor or under $\mathsf{TOP}$, and a template is cut from its step below $\mathsf{TOP}$. Foreign stamps enter last, in the order cut, lift, balanced merges, release, slim form. Merges of parcels are balanced too, and a received PCL is split or stored.

#### 11. What it rests on

These are the instances whose hardness we assume.

| Instance | Used for | Source |
|-|-|-|
| Module-SIS for the commitment key $A$: modulus $p$, degree 64, rank 4, $2^{17}$ entries | Supply integrity, spend authority; chunks' names, except in profile N+ | Our parameters: Appendix C (lattice instance), Section 1. With column pads and the challenge cap, a sketch there rests one interactive step on a Ring-LWE instance of [Jeudy and Sanders](https://eprint.iacr.org/2025/1225), assumed hard with $2^{11}$ ring samples |
| Ring-SIS for the digest key $B$, in the infinity norm | The same | Table 6, row 2 of [Dao et al.](https://eprint.iacr.org/2026/1983): Appendix C (lattice instance), Section 2 |
| Module-LWE with $(k,\ell,\eta)=(8,7,2)$, and SelfTargetMSIS with $\zeta=769{,}537$ | Spend authority | ML-DSA-87, in FIPS 204 |
| The KEM's Module-LWE instance | Secrecy of notes, anonymity of payees, private links, co-payers' values | ML-KEM-1024 for MK, ML-DSA-87 for D87, and [our parameters](../delivery/lwe-diversified-addresses.md), with arbitrarily many samples, for L34 |
| The Poseidon sponge $H$ | Collision resistance, for funds; the challenges of the fold and of the Poseidon variant | Section 2 |
| BLAKE2b, BLAKE3, SHA-256, SHAKE and a stream cipher | Identifiers (hashed in trees, as in ZIP 244), seeded randomness, the standard variant; the final proof, which treats its hashes as random oracles | Sections 2, 4 and 6 |

The theorems also make the following named assumptions.

| Assumption | Used for | Stated in |
|-|-|-|
| X1: one step can be extracted quickly, over a random setup of the fixed constants | Supply integrity, spend authority | Appendix B, Section 4 |
| X2: extraction terminates | The same, in the default profile | Appendix B, Section 4 |
| X beside releases | That strangers cannot renew a payment, and so the 118 to 181 blocks of Section 9; the input-tied retry rule | Appendix B, Theorem V(ii) and (iii) |
| SP, and a hypothesis on compilation | The error of the final proof | Appendix B, Section 4 |
| Unforgeability with a shared, hashed matrix seed; in the Poseidon variant, with the concrete hash | Spend authority | Appendix D |
| The rules of the transparent pool, under a post-quantum signature | Total supply (Theorem S′), shielding and unshielding | Rules K6 and A3 |
| Condition (T): the tables state the verifier's checks | Extraction of one interactive step | Appendix G (slim form), Section 3 |
| Assumption (samplers), completeness of the provers, and three facts about the tables | Hiding of releases | [The lattice merge proof](../recursion/lattice-proof-node.md), Part 4; clause B of Appendix G |
| NM and NJ | That ranks cause refusals only at the receipt tests, in the flows that NJ names (Theorem R(c)) | [The stamp rule](../recursion/lattice-node-stamp-rule.md), Section 3 |
| FP: a model of floating-point rounding | The bound on refusals (Theorem RF) | Appendix C (column pads), Section 3 |
| $H$ is a multi-key PRF, with four words per call and under known shifts of the key | Privacy of transactions | Appendix B, Section 5; for the shifts, Appendix F (keys and delivery) |
| JP: the hashes of notes' secrets are jointly pseudorandom, for all notes and keys at once | Privacy of sync, healing | Appendix E (windows and sync) |
| The rate of Sim | Simulating releases, in Theorem E4 of Appendix E (windows and sync) and Theorem J2 | Appendix B, Section 5 |
| Session keys | Hiding co-payers' values (Theorem J2) | Appendix F (keys and delivery), Section 5 |

For a release to hide statistically, it also needs true randomness, unobserved timing and admissible inputs: children that $\mathrm{Dec}$ accepts, and a true step, other than Kec, of shape (a) or (b) in Appendix C (column pads), Section 1. Appendix B, Section 5 gives the bound.

#### 12. Further costs

Costs of an ordinary payment appear in the main text, and those of the other jobs in Appendix H, Section 3. These times exclude the waits described in Sections 8 and 9. Those waits do not hide the signature work that precedes a round. In the standard variant every signer [adds 0.19 s](../../code/systems/lattice-node-design/times/tables.out) to that work, roughly 3.1 s when there are 16 signers.

Appendix D estimates the device's work, Appendix F gives the size of a transaction and the cost of a scan under each KEM, and Appendix H, Section 3 computes totals for a whole network. With L34, a wallet that reads whole bodies and evidence files [downloads](../../code/systems/lattice-node-design/times/totals.out) 0.2 GB per day at one transaction per second, 22 GB at 100, and 11 TB at 50,000.

## Appendix B. Theorems

### Composition

The setting is one chain without an upgrade, using residue evidence and either signature variant. Names in code font are theorems of [the Lean development](../../lean/systems/lattice-node-design), and this appendix closes with a section describing its model. The steps are those of the prototype. As in its default build, they permit a deadline nearly two epochs beyond the expiry: $`0\le\mathsf{dl}-x<2E`$. The specification tightens this range to $\Lambda=2{,}048$ and imposes rule TK. A transfer lemma at the end of Section 4 extends the results on funds to the specification.

#### 0. The argument

Suppose first that every accepted stamp comes with the whole tree of steps behind it, witnesses included. Then nothing is left to chance. Either the run exhibits a failure of a hash or a commitment, or every root stands for a true fact (Section 2). Each descriptor then has only one opening, so the separately proved facts of a bundle speak of the same notes and values. It follows that no note is spent twice, that no value is created, and that theft takes a forged signature or leaked keys (Section 3).

A real attacker hands over no tree. Worse, the tree behind a block can be enormous, since it takes in the evidence for the closed epochs that the block's notes have lived through. But we do not need all of it. If a step's constraints hold and its conclusion is false, then, barring a collision, some child's conclusion is false too, and we can arrange to know which. So an extractor can chase a violation down single paths: at most three for a theft, and $2n_1+1$ for each of the attacker's versions if value was created. Section 4 derives the resulting bound, assuming that one step can be extracted quickly, that the paths end, and that the final proof fits our circuit and is compiled as its analysis requires. In the ranked profile, with the Poseidon variant, we prove that they end.

#### 1. The model

We use that $p>2^{254}$, that each hash tag has one arity, and that no tag is shared with the fold's transcript. The sponge $\mathsf{ch}$ is compared only at equal lengths, and the four output words of $`H_{\mathsf{nf}}`$ count as four tags. By K3, a version of epoch $j\ge0$ is accepted only at heights in

```math
I_j=[\mathsf{cl}(j-1)-G+2,\ \mathsf{cl}(j)],\qquad\text{where }G\le E.
```

Validators compute the names of chunks outside the circuit, and a mint's commitment counts as a $`\mathsf{cm}_F`$. It matters that K4 probes and inserts position by position. If it probed a whole version first, one bundle could spend a note twice. It does not matter here that a version's roots share one stamp.

**Facts.** We split the spend fact of Appendix A, Section 2, into three parts.

- Its *shape* is what needs no chain: all the openings, $\mathsf{ak}\ne0$, the pair of nonzero nullifiers, $v\le\mathsf{MAX}$, $x\le\mathsf{dl}$ and $e_0\le e$.
- *Inclusion* at an anchor $P$ says that $\mathsf{cm}$ lies in a chunk of epoch $e_0$ recorded by $P$.
- *Exclusion* says that $`\mathsf{nf}_j\notin\mathsf{Base}_j`$ for $e_0\le j\le e-2$.

The other facts are all shape. The output and fee facts include that the descriptor opens, at the value that the rest of the fact uses. The bundle fact says that masks partition the $n_1$ positions, that each position opens with a policy $\mathsf{au}$ that is met on its mask's $\mathsf{msg}$, that exactly the last position is a fee slot, and that the spends, less the outputs and $w$, sum to $\mathsf{vbal}$ in $\mathbb F$. A policy $\mathsf{ak}$ with threshold $t\ge1$ is *met* on $\mathsf{msg}$ if $t$ nonzero leaves of its tree, at distinct indices, are digests of keys with a valid signature on $(\mathsf{msg},\mathsf{ak})$.

**Derivations.** A *derivation* is a finite tree of steps with their witnesses, in which every constraint holds, and every polynomial identity holds exactly in $\mathbb F[X]$. A type is produced only by its own steps, and a fused step counts as its parts in sequence. A root is *true at* $P$ if it opens to a fact that holds at $P$, and steps of the derivation evaluate every hash in that fact.

**The bad event.** Call a hash input *evaluated* if a validator, an honest party or a step of a derivation hashes it. The event $\mathsf{Col}$ is that the run exhibits any of the following.

- Two different evaluated pairs of a tag and an input have the same output under $H$.
- An evaluated input gives 0 under the tag $\mathsf{node}$, $\mathsf{name}$ or $\mathsf{ec}$. This lets the words $T_j$ and $r_j$ for $`j<0`$ be either 0 or the starting words of Appendix A, Section 4.
- One name has two contents, one commitment has two openings, or there is any other solution of Module-SIS for $A$ or of Ring-SIS for $B$.
- $\mathrm{B2}$ has a collision on its low 254 bits, within or across personalizations, or the $\mathrm{B2}$ value that serves as a mint's $\psi$ equals an evaluated output of $H$.

Across tags, the proofs need to exclude collisions only among the three kinds of root, the three kinds of descriptor, the kinds of tachygram ($\mathsf{cm}$, $\mathsf{pad}$ and the four $\mathsf{nf}$ words), the sources of $\psi$ (pad, fee slot and mint), and the sets $`\{\mathsf{ep},\mathsf{ec},\mathsf{gen},\text{the first anchor's tag}\}`$, $`\{\mathsf{st},\mathsf{op}\}`$ and $`\{\mathsf{name},\mathsf{node},\mathsf{empty}\}`$.

**Canonical words.** Validators keep three kinds of hash chain: the anchors, a chain $c_j$ over the chunks of each epoch $j$, and the chain $T_0,T_1,\dots$ of closed epochs. A word is *canonical* if it really lies on the chain that it is meant for.

**What the steps must check.** Every step checks the types and number of its children. It reads the column of an absent child, or of an *unlinked* slot (one not tied to the child's column), only under a selector that is 0, or as a declared free witness. Besides these, the proofs use the following checks.

- **O1 (anchors).** The anchor is nonzero wherever a spend is added, and at the end of a lift. Children's anchors are equal or 0.
- **O2 (ranges).** The splits $x=eE+r$ and $e=4g+r'$ are range-checked, as are $\mathsf{dl}-x$, $e-e_0$, $\mathsf{te}+1-e$, depths and values. Here $\mathsf{te}$ is the first epoch that a NOTE's sync does not cover. The epochs that a step binds to a note form a prefix of its groups of four, and it outputs $\mathsf{ok}=1$ only if they end where the segment ends and the two digests are equal (Appendix E (residue evidence), Section 2).
- **O3 (birth).** A commitment is shown under $\mathsf{mid}$, the first $T$ of the note's first segment.
- **O4 (columns).** Drop applies only to TREE, SEG, NOTE, ACTS and OK. A parcel's column over an empty range of chunks is 1, and a column is read only with its own header words.
- **O5 (parts).** Join and Part open a fee slot at the last position and nowhere else. A part closes with $\mathsf{cov}=\mathsf{mask}$ and $`\mathsf{pos}-n_1\in\{0,1,2\}`$, where $\mathsf{pos}$ counts the words of $L$ that it has read, three at a time. PClose checks $n_1\le240$. Only closed parts with equal $(m,D,n_1)$ merge, and after a merge $`\mathsf{cnt}<256`$.
- **O6 (signers).** A signer's leaf is nonzero, and its index is at least $\mathsf{last}$, which is one more than the previous signer's. A new policy opens only when $\mathsf{need}$, the number of signatures still needed, is 0. Every opened position has $\mathsf{au}\ne0$.
- **O7 (pair pads).** Parts carry $`H_{\mathsf{sc}}(m,\mathsf{com},\mathsf{flo})`$ in place of $m$. A pad's tag joins $\mathsf{lo}$ if the pad is added, and $\mathsf{hi}$ if it is subtracted. These columns are read only at $\mathsf{pd}=1$, and a step outputs $\mathsf{pd}=0$ only if its plus and minus polynomials are equal. Open parts and PClose have $\mathsf{pd}=0$, and a part closes with $\mathsf{cnt}\ge1$.
- **O8 (spends).** The policy and both nullifiers are nonzero. Let $k$ be the least open epoch at the anchor. For a new note, a one-hot choice among $`r_{k-1}`$, $r_k$ and $`r_{k+1}`$ fixes $e_0$, and $e-e_0\le1$. A second spend shares the chunk only beside a first that is new. For an old note, the NOTE has $\mathsf{ok}=1$, and $`k-\mathsf{te}\in\{0,1\}`$ picks one of the anchor's two words $T$.
- **O9 (unlinked slots).** A slot is unlinked only if no relation or opening reads it, or if its selector is 0. The selector is $\mathsf{pd}$, or the bit that says whether the child is a STAMP (clause U of Appendix G (slim form), Section 3).

#### 2. Every root is a true fact

A step sees only hashes, and cannot tell whether they are the chain's. A prover is free to invent a history and prove true things about it. So every statement about history has the form "if the last word is canonical, then the rest is real". The validator supplies that condition once, by checking the stamp's anchor, and it spreads backward link by link.

**Lemma W (walking back).** Barring $\mathsf{Col}$, if a step evaluates a link of one of these chains and the output is canonical, then it is that chain's own link, with the same inputs. Likewise, a path of $`H_{\mathsf{node}}`$ links from a validator's root $r_j$ down to a name ends at a name recorded in epoch $j$.

*In Lean:* `Chain.back`, `Chain.sback` and `Chain.tback`, one for each kind of chain, and `MPath.sound`.

*Proof.* The validators computed the same output. They computed it by a link, because chains start under other tags, and a $T_j$ with $`j<0`$ is no output of $`H_{\mathsf{ec}}`$. So the inputs are equal. For a path, the validators evaluated every node of the tree, so the path follows it node by node. A name is neither a node nor an empty leaf, so both stop together. ∎

The parts of a bundle must cover each position exactly once. A part reports only $\mathsf{cov}$, the sum of $2^i$ over its positions, and their number $\mathsf{cnt}$. Merging adds both. With four positions, $\mathsf{cov}$ must reach 15. A cheat can get there by using position 0 three times and skipping position 1, as $1+1+1+4+8$, but then the count is 5.

**Lemma M (masks).** Let $n_1\le240$. If $n_1$ powers $2^i$ with $`i<n_1+2`$ sum to $2^{n_1}-1$ in $\mathbb F$, then they are $2^0,\dots,2^{n_1-1}$.

*In Lean:* `mask_field`.

*Proof.* The sum is below $`2^{250}<p`$, so the equality holds in $\mathbb Z$. Joining two equal powers lowers the count, and repeating this ends in the binary expansion, which has $n_1$ terms. So no two were equal. ∎

The bounds matter. At $n_1=246$ the lemma is false, because $2^{246}-1+p$ is a sum of 174 allowed powers, which can be split into 246 (`wrap246`). And without the range check of O5, the count itself could wrap around $p$.

Now we say what an object of each type guarantees. One phrase recurs. Residue routing is reliable only for a value that occurs once, since a double root can go to the wrong side. So for now the evidence shows only that a nullifier does *not occur exactly once*, and Theorem F will turn this into absence. We write $S$ for an object's polynomial, and $T'$ and $T$ for the words before and at the end of the epochs that it covers.

**Lemma I (invariants).** Barring $\mathsf{Col}$, every object in a derivation satisfies the following.

- **(0) Ranges.** An epoch satisfies $`0\le j<2^{20}`$. A SEG covers the epochs $`e_0\le j<e_1`$, with $e_1>e_0$, and a NOTE born in epoch $e_0$ has $\mathsf{te}>e_0\ge0$. A string of classes, read as a number, is below $2^{\text{depth}}$. A STRETCH or STAMP has $S\ne0$, and words 2 to 15 of a STAMP's header are 0. A NOTE with $\mathsf{ok}=1$ has 0 in the words for its pending segment and sponge. Further, $`\mathsf{cnt},\mathsf{pos}<256`$, $`\mathsf{need}<16`$ and $t\ge1$, and a closed part has $\mathsf{cnt}\ge1$. The $T$ of a TREE, SEG or NOTE is an output of $`H_{\mathsf{ec}}`$.
- **STRETCH.** If its end is canonical, then its start and all the roots of $S$ are anchors at or before the end.
- **PCL.** Take a column with epoch $j$, offset $R_0$, a string of classes, and a range $(\mathsf{prev},\mathsf{end}]$ of chunks. If $\mathsf{end}$ is canonical, then $\mathsf{prev}$ lies on $c_j$ too. Let $M$ list the values in the range. Then (i) $S$ divides $`\prod_{y\in M}(X-y)`$, and (ii) $S(y)=0$ whenever $y$ occurs once in $M$, and its shifts $y+R_0+k$ down to the column's depth are nonzero and have the column's classes.
- **TREE and PAIR.** Let the $T$ of a TREE for epoch $j$ be canonical. Then $T=T_j$ and $`T'=T_{j-1}`$, and any path to a name ends at a PCL column over the whole of $c_j$, whose string of classes is a prefix of that path. A PAIR with canonical $T$ holds two such trees, which meet at $\mathsf{mid}=T_j$.
- **SEG.** Its sponge has absorbed one value $x_j$ for each epoch $`e_0\le j<e_1`$. If $T$ is canonical, then $`T=T_{e_1-1}`$, $`T'=T_{e_0-1}`$ and $`\mathsf{mid}=T_{e_0}`$, and no $x_j$ occurs exactly once in $`\mathsf{Base}_j`$.
- **NOTE.** Let $T$ be canonical. Then $`\mathsf{cm}\in\mathsf{Base}_{e_0}`$. If $\mathsf{ok}=1$, then $`T=T_{\mathsf{te}-1}`$, and for $`e_0\le j<\mathsf{te}`$ the nullifier $`\mathsf{nf}_j`$ of $\mathsf{mk}$ does not occur exactly once in $`\mathsf{Base}_j`$. If $\mathsf{ok}=0$, the same holds with some $j_0$ in place of $\mathsf{te}$, except that $T$ ends a pending SEG that starts at $j_0$. The header then holds that segment's digest and end, and a sponge that has absorbed $`\mathsf{nf}_j`$ for $`j_0\le j<e`$, where the header's epoch $e$ is a multiple of 4.
- **KEC.** Its words are digests of true runs of Keccak.
- **OK.** Its nonzero policies after the first are met on its $\mathsf{msg}$. The first has $t-\mathsf{need}$ signers, at rising indices below $\mathsf{last}$.
- **PART.** An open part holds $2^{\mathsf{pos}}$ and the chain $D$ over the first $\mathsf{pos}$ words. Its $\mathsf{cov}$, $\mathsf{cnt}$ and sum of values run over the positions below $\mathsf{pos}$ that it has opened. Each of their $\mathsf{au}$ is among the policies of one OK, with $\mathsf{need}=0$, on the $\mathsf{msg}$ of its mask. A closed part holds the same sums over a multiset of finished passes. If $\mathsf{pd}=1$, then $\mathsf{lo}$ and $\mathsf{hi}$ have tags as their roots, and the sum is shifted up by the pads tagged in $\mathsf{lo}$ and down by those in $\mathsf{hi}$.
- **ACTS and STAMP.** Each nonzero root word of an ACTS, and each root of a STAMP, has the shape of a fact. At anchor 0, none is a spend. At a canonical anchor, each spend satisfies inclusion, and satisfies exclusion with "does not occur exactly once" in place of absence.

*In Lean:* `Stretch.sound`, `Col.sound`, `Tree.sound`, `Seg.sound`, `NoteD.sound`, `OKd_inv`, `PP_inv`, `Acts.sound` and `Stamp.sound`, with `join_fact` and `pad_close_fact` for the bundle fact. Lean has no clause (0), PAIR or KEC, and its shapes leave out the words that must be nonzero and the place of the fee slot, which Section 3 does not use. It states the clause on parcels for epochs that close, and binds a note's epochs one at a time, not in groups of four.

*Proof.* By induction on the derivation. By O9, an unlinked column enters nothing. Clause (0) is read off the constraints, and so are KEC (Lemmas KR and SB of Appendix D), OK (Lemma CS and Theorem ST there) and PART. When a part sets $\mathsf{pd}=0$, its plus and minus polynomials are equal, so they hold the same multiset of tags. A tag fixes its pad, so the pads cancel.

*Stretches.* Lemma W walks back from the end. In StretchJoin we treat the right child first, which makes the end of the left child canonical.

*Parcels.* At Ingest, Lemma W shows that the names are those of the real chunks, and a name has one content. Multiplying columns over adjacent ranges multiplies the two sides of (i), and keeps (ii) because $y$ lies in one of the ranges. A split keeps (i), since the product of its outputs $O_0$ and $O_1$ is the column being split.

For (ii), put $m_0=1$, $m_1=5$ and $R=R_0+\text{depth}$. A value $y$ has class $b$ if $m_b(y+R)$ is a nonzero square. Since 5 is not a square, it has only one class. The step checks, for each side and some constant $k_b\ne0$, that

```math
k_bO_b=u_b^2-m_b(X+R)\,v_b^2.
```

Suppose that $y$ has class $b$, but is a root of the other side. Then $`u_{1-b}(y)^2=m_{1-b}(y+R)\,v_{1-b}(y)^2`$. The factor $`m_{1-b}(y+R)`$ is not a square, so both polynomials vanish at $y$, and $(X-y)^2$ divides $`O_{1-b}`$. If $y$ occurs once, this contradicts (i). So $O_b(y)=0$.

*Trees.* Lemma W, applied to $`H_{\mathsf{ec}}`$, makes the end of the range the real end of $c_j$, and the range starts at $`H_{\mathsf{op}}(j)`$. Each join places a child by its last class. A path and the tree agree node by node, and the tags make both stop at the same depth.

*Segments.* The step shows a polynomial that is nonzero at $x_j$, with the name that lies at the end of $x_j$'s path of classes. Equal names have equal contents, so (ii) applies.

*Notes.* By O2, the note's sponge and the segment's absorb the same groups of four under the same masks (`prefix_row`, `prefix_test`, `Lazy.digest`). Their digests are equal, so $`x_j=\mathsf{nf}_j`$. By O3, $\mathsf{cm}$ is shown under $`T_{e_0}`$. So it lies in $`\mathsf{Base}_{e_0}`$, by (i) if it is shown in a bucket, and by the path to $`r_{e_0}`$ if it is shown in a chunk.

*Spends.* For an old note, Lemma W on the anchor's link $`H_{\mathsf{ep}}`$ makes the NOTE's $T$ canonical. It has $\mathsf{ok}=1$ by O8, and $\mathsf{te}\ge e-1$ takes exclusion as far as $e-2$. For a new note, Lemma W gives the real $`r_{e_0}`$, the path gives a recorded name, and there is nothing to exclude.

*Bundles.* Join opens the whole list itself. At PClose, all the passes have read one list, because chains $D$ with equal lengths and equal ends agree. By Lemma M they cover each position once. Either way the bundle fact holds.

*Stamps.* Lift uses the clause on stretches and O1, since a true spend stays true at later anchors. At Merge, Flush and Join, every root is a root of a factor. Unmerge checks $S_1=S_3S_2$, so a root of the output $S_3$ is a root of the child's $S_1$, whatever the cofactor $S_2$ is. Unanchor opens its root under $`H_{\mathsf{bd}}`$, so that root is no spend. ∎

**Theorem F (facts).** Suppose that every accepted stamp has a derivation, and that $\mathsf{Col}$ does not occur. Then no $`\mathsf{Base}_j`$ has a repeated value, and every root of every accepted version is true at its anchor, on the arguments that the validator hashed.

*In Lean:* `main_facts`, from `Ledger.uniq` and `fact_root`. For a position with a pair, `main_action` writes the fact out on the validator's arguments. `Ledger.feeR` and `Ledger.bunR` match the arguments of the other two roots.

*Proof.* By Lemma I each root has the shape of a fact. The validator's hash has the same output, so it has the same tag and arguments.

The shapes alone show that $`\mathsf{Base}_j`$ has no repeat, so the argument is not circular. Each recorded value is a nullifier or a commitment. Two equal nullifiers in epoch $j$ have equal $\mathsf{mk}$, and so equal $`\mathsf{tg}_1`$. Two equal commitments have equal $\psi$, so either they have equal pads or both are a $`\mathsf{cm}_F`$. In each case the first puts a value into $\mathsf{Fwd}$ that bars the second throughout $I_j$. So a value that does not occur exactly once is absent, and Lemma I gives inclusion and exclusion. ∎

Nothing here depends on which roots share a stamp, so any union or subset of stamps is as safe as the stamps were. Two versions of one sighash can mix their action and fee roots only if they have the same expiry, since those roots hash it.

#### 3. Funds, given witnesses

Every result in this section has the two hypotheses of Theorem F.

A spend in epoch $e$ proves that the note's nullifiers through $e-2$ are absent, and publishes those for $e$ and $e+1$. So the proof rules out a spend in a distant epoch, and two spends in nearby epochs show a common value. Near the end of an epoch both it and the next are open, so the later spend may have the earlier epoch. That is the case for which validators keep $\mathsf{Bw}$.

**Theorem D (single spend).** No two accepted positions are spends of one note $(\mathsf{cm},e_0)$.

*In Lean:* `Accepted.no_double_spend`.

*Proof.* The openings of $\mathsf{cm}$, $\mathsf{pk}$ and $\mathsf{ow}$ fix $\mathsf{rcm}$, $\mathsf{bl}$ and $\mathsf{nk}$, so two such spends have the same $\mathsf{mk}$. Let them have epochs $e_1$ and $e_2$ and heights $t_1\le t_2$, in the order of K4. There are five cases.

- If $e_2\ge e_1+2$, then $`\mathsf{nf}_{e_1}\in\mathsf{Base}_{e_1}`$, against the second spend's exclusion.
- If $e_2=e_1+1$, the second's $`\mathsf{tg}_0`$ is the first's $`\mathsf{tg}_1`$. That is still in $\mathsf{Fwd}$, since $t_2\le\mathsf{cl}(e_1+1)$.
- If $e_2=e_1$, they have the same $`\mathsf{tg}_1`$, which is in $\mathsf{Fwd}$.
- If $e_2=e_1-1$, the second's $`\mathsf{tg}_1`$ is the first's $`\mathsf{tg}_0`$. That is still in $\mathsf{Bw}$, since $t_2\le\mathsf{cl}(e_1-1)$.
- If $e_2\le e_1-2$, then $`t_2\le\mathsf{cl}(e_1-2)<\mathsf{cl}(e_1-1)-G+2\le t_1`$, against the order. ∎

**Theorem S (supply).** After any prefix of the chain, the value minted, less the sum of $\mathsf{vbal}+\mathsf{fee}$ over the accepted versions, equals the value of the created notes that no accepted spend names.

*In Lean:* `main_supply`, from `Ledger.supply`.

*Proof.* The root $b$ opens each descriptor in the same way as its $d_i$ or $f$ does. There are at most 241 terms, each at most $\mathsf{MAX}$ in size, so the balance holds in $\mathbb Z$:

```math
\mathsf{vbal}+\mathsf{fee}=\sum\text{spends}-\sum\text{outputs}-(w-\mathsf{fee}).
```

By inclusion, each spend names an earlier member of $`\mathsf{Base}_{e_0}`$. That member is an output of $`H_{\mathsf{cm}}`$, so it is the commitment of an output, a fee slot or a mint, with the same value. It is unique by Theorem F, and named only once by Theorem D. Now sum over the versions. ∎

The left side of Theorem S is the *pool counter* of K6. To bound the whole supply we add the transparent coins.

**Theorem S′ (total supply).** Assume the rules of the transparent pool. Then the value of the transparent coins and the unspent notes together rises by at most the subsidy in each block.

*In Lean:* `total_supply`, with the sums of K6 and K7 as hypotheses.

*Proof.* By K6, a transaction other than the coinbase changes the transparent value by $\mathsf{vbal}-\varphi$, and the pool counter by $-(\mathsf{vbal}+\mathsf{fee})$. These sums are over $\mathbb Z$, with $\mathsf{vbal}=\mathsf{fee}=0$ if $c=0$. By K7, the coinbase's outputs and mints come to at most the subsidy plus the sum of $\varphi+\mathsf{fee}$. Add these, and apply Theorem S. ∎

Theorem F has two more direct consequences. In the first, the pairs are distinct because each created commitment is recorded in the $\mathsf{Base}$ of its own epoch (K5), which has no repeated value. The claim on nullifiers then follows because, outside $\mathsf{Col}$, a nullifier of any epoch fixes the $\mathsf{mk}$ that it hashes, and $\mathsf{mk}$ fixes the pair $(\mathsf{cm},e_0)$ that it hashes. The second puts K3 together with the shape of the facts.

**Theorem U (unique notes).** The created notes have distinct pairs $(\mathsf{cm},e_0)$. So no nullifier that the run evaluates from a note's opening belongs to two of them.

**Theorem Y (deadline).** A spend or a fee slot is accepted only at a height $t\le x\le\mathsf{dl}$, and a fee slot only with $\mathsf{fee}\le\mathsf{cap}$. The descriptor fixes $\mathsf{dl}$ and $\mathsf{cap}$.

*In Lean:* `Ledger.uniq` and `main_nf_disjoint` for Theorem U, and `Ledger.deadline` and `Ledger.fee_cap` for Theorem Y.

Spend authority protects against more than theft. An attacker who could publish a note's nullifier would *burn* the note without gaining it. One who could publish a pending output's tachygrams would *block* the payment. And one who could *transplant* an approved descriptor into another bundle would change what the approval pays for. All of these need the account's signatures.

Call a policy *honest* if its members' keys are distinct and its other leaves are 0. An honest device signs only after recomputing $m$, and every position of the mask under an account that it shows. A *forgery* is one of the scheme that the step verifies, with its shared matrix seed and, in the Poseidon variant, its challenge $H_c$.

**Theorem A (spend authority).** Let $\mathsf{ak}$ be an honest policy with threshold $t$. If position $i$ of an accepted version opens with $\mathsf{au}=\mathsf{ak}$, then $t$ distinct members have valid signatures on $`(H_{\mathsf{msg}}(m,\mathsf{mask},\mathsf{com},\mathsf{flo}),\mathsf{ak})`$, where $m$ is the version's sighash and the mask holds $i$. Such a position exists whenever the version shows one of these evaluated values:

- (a) among its pairs or as $`\mathsf{cm}_F`$, a nullifier of a note under $\mathsf{ak}$;
- (b) in the same places, the commitment or pad of an output, or the $`\mathsf{cm}_F`$ of a fee slot, made with $\mathsf{au}=\mathsf{ak}$;
- (c) in $L$, a descriptor with $\mathsf{au}=\mathsf{ak}$.

Count a key as *leaked* unless an honest device made it and only honest devices hold it. If fewer than $t$ keys are leaked, then either one of these signatures is a forgery, or an honest device recomputed this sighash and showed this mask and its openings.

*In Lean:* `Ledger.authority` and `approved_pol` for the signatures, `authority_nullifier` for (a), `authority_output` and `authority_change` for (b), and `authority_descriptor` for (c). The last four conclude that a member whose key is not leaked signed a screen with the version's own body, a mask that holds $i$, and the opening of the descriptor there. For a spent note, `main_authority` adds that this opening names the note and its value.

*Proof.* The bundle fact gives the signatures, since $`H_{\mathsf{pol}}`$, $`H_{\mathsf{kn}}`$ and $`H_{\mathsf{kd}}`$ fix $t$ and the keys. In case (a) the value is no commitment or pad, so its position is a spend with the same $\mathsf{mk}$, and hence the same $\mathsf{cm}$, $\mathsf{pk}$, $\mathsf{ow}$ and $\mathsf{ak}$. In case (b), equal commitments have equal $\psi$. That is either a pad, which fixes $(\theta,\mathsf{au})$, or $a_F$ itself. In case (c), a descriptor has one opening. Last, $\mathsf{msg}$ fixes $m$ and the mask, and $m$ fixes $L$ through $\mathrm{B2}$. ∎

The signing keys are the only secrets the proof uses, and the attacker can hold any other signatures. Theorem AP of Appendix F (keys and delivery) bounds how much the account can lose through one approval.

**Conjecture (upgrades).** Theorems F, D and S hold across upgrades that obey K8, if every branch keeps K3 to K5, the facts and Lemma I, at old anchors too, and $\mathsf{Col}$ is taken over all branches. Here $G\le144$, every epoch length is at least 144, and after a change of length O2 splits $x-U$.

The evidence for it is [a model of Theorem D](../../code/systems/lattice-node-design/models/ledger_model.out), which we ran through the changes of epoch length in Appendix E (windows and sync).

#### 4. Through the recursion

It remains to get witnesses out of an attacker. In this section $t$ is a running time and $D$ a depth.

Rewinding is enough for one step whose challenges are uniform and interactive. The extractor from the theorem of Appendix G (slim form), Section 3 runs the prover 33 times on average, or 99 times as part of a reduction. Given Condition (T) there, that the circuit states the verifier's checks, and a fact about prime ideals that an exhaustive search confirms, its error is at most about $2^{-134.6}$, plus the probability that the reduction solves Module-SIS for the commitment key $A$ or Ring-SIS for the digest key $B$.

Each level of recursion, though, reruns the extractor for the level above. Depth $D$ means $33^D$ runs, even on one path. A total of $2^{128}$ runs reaches depth 25 at most, or 19 inside a reduction. [Our counts](../../code/systems/lattice-node-design/counts.py) put a lone payment at depth 6 and a full stamp near 20. At a rate of 100 transactions per second, a path down into the evidence is some 55 steps long for a note two epochs old, and 110 to 160 steps for one a year old. Depth 1 is already heuristic once the circuit hashes its own challenges. We assume, then, an extractor whose time adds from level to level.

Denote by $`\mathcal R^*_H`$ the objects that are valid with challenges hashed by $H$ and with loose openings. An opening is *loose* if it may be off by a short multiplier, as openings obtained by rewinding are. An object's *witness* is as in the same theorem, namely its step, its children (themselves in $`\mathcal R^*_H`$), and loose openings of its 31 columns. An object comes with openings of whichever of its set columns its parent links, and its own witness opens both.

**Assumption X (extraction to depth $D$).** Let $\mathcal A$ be a uniform algorithm, with no advice, that may call a signing oracle $\mathrm{Sign}$ and the random oracles of the final proof. $\mathrm{Sign}$ holds the seeds of all honest devices, and $\mathcal A$ sees only its answers. It hands out the devices' public keys and the keys below the seed that sign nothing, signs as the devices do, and gives up a signing key on request, which leaks that key. The time $t$ of $\mathcal A$ includes the length of its code and all honest work since setup.

- **X1 (one step).** Suppose that $\mathcal A$ outputs a valid final proof or an object in $`\mathcal R^*_H`$. Except with probability $\kappa(t)$, for a nondecreasing $\kappa$, an extension of $\mathcal A$ then outputs either the witness, or a solution of Module-SIS for $A$ or of Ring-SIS for $B$. The extension keeps the randomness of $\mathcal A$ and the oracles' answers, makes no new call to $\mathrm{Sign}$, and takes time $\tau$ more, which also covers the rule of Lemma Aim.
- **X2 (termination).** The aimed walks of Lemma Aim, below, end within $D$ steps.

We exclude advice, since no bound could survive it. An attacker who is handed short vectors in the kernel of $A$ already holds a Module-SIS solution, and the simulator of Section 5 forges objects from them. The signing oracle must stay, because a reduction to unforgeability has no signing key. And letting the extractor output a solution keeps the Module-SIS advantage out of $\kappa$, where $D$ would multiply it.

Counting the code does not by itself exclude advice, for the reason that [Rogaway](https://eprint.iacr.org/2006/281) gives for hashes without keys. The design fixes $H$ and $\mathrm{B2}$, and expands $A$ and $B$ from fixed strings (Appendix A, Section 4). A collision of either hash is a few words long. And $B$ has a ternary solution on 76 of its polynomials, even over $\mathbb Z$, since each of the 32 coefficients of a digest then takes fewer than $2^{76}$ values, while the binary inputs number $2^{76\cdot32}$. A program that prints the solution would make X1 true, and one that prints either would make the bounds below void. So the probabilities in this section are also over a setup that draws $A$, $B$, the round constants of $H$, the personalizations of $\mathrm{B2}$ and the signatures' matrix seed $\rho^\ast$ after $\mathcal A$ and its extensions are fixed. For $A$ and $B$ this takes SHA-256 as a random oracle at those strings, which a reduction sets to its challenge. All work on these constants since they were published counts in $t$.

In the Poseidon variant, Assumption X and unforgeability rest on one permutation, and we have no model that proves both. The standard variant moves unforgeability to FIPS 204, apart from the shared seed.

**The final proof.** A walk starts from a final proof, which commits to its witness with a Reed–Solomon code. The committed word need not be a codeword, and its *list* consists of the messages whose codewords lie near it. Three results of [the hiding lattice release](../zero-knowledge/hiding-lattice-release.md) bound the error of the protocol as written there, and give the query counts behind the 84 kB.

1. Proposition 10 takes a committed word whose list holds no witness to a linear claim that is false for every member of the list. The claim is over the cubic extension of the field with $2^{64}-2^{32}+1$ elements.
2. Lemma 11 bounds the list, and the error of the rounds that follow, by the theorem and Lemmas 10 and 11 of [our proof of correlated agreement up to the Johnson radius](../short-proofs/johnson-correlated-agreement.md). The three levels of the code have dimensions $n_i$ of 22,528, 1,408 and 176, on $N_i=2^{19}$, $2^{18}$ and $2^{18}$ points. Each has 20 bits of grinding and $\lceil108/\log_2(1/(1.005\sqrt{n_i/N_i}))\rceil$ queries, which makes 48, 29 and 21. At agreement $\lceil1.005\sqrt{n_0N_0}\rceil=109{,}223$, the first list has at most 381 members.
3. By Corollary 12, the error after Fiat–Shamir is at most $`\varepsilon_{\mathrm{Seal}}=Q2^{-128}+Q^2/2^{257}`$, where $Q$ counts the classical queries of the attacker and the verifier to the oracles other than $H$. It has a hypothesis on how the proof is compiled, which we assume.

These results also need the final proof to fit our circuit. As in the lattice merge proof, G1, $U_Y$ and G3 are the three messages of which a step sends digests. Write $`(U^*,V^*)`$ for its folded commitment and evaluation.

**Assumption SP (the final proof fits this fold).** Call the unsent words of G1, together with $U_Y$, G3 and $`(U^*,V^*)`$, *hidden*. Take the constraints that check a child in slot 0: its verifier, sponge, challenge bits, fold and fixed words.

- (i) No hash input depends on a hidden value.
- (ii) Once the wires that constraints define are substituted, every constraint has degree at most 2 in the hidden values, and each slot of $`U^*`$ occurs in only one constraint, as its output.
- (iii) The degrees of all challenges over $\mathbb F$ sum to at most $2^{11}$.
- (iv) The final proof's checks together state this fold's relation $`\mathcal R^*_H(0,\{26,27\})`$ (Appendix G (slim form), Section 3), for an object in mode B with exact openings and the given header, rank and set. These checks are the public constraints; the hidden constraints, with the wiring and key claims evaluated by the verifier on the tables; the links from commitments to entries, bits, digests and the set; the value of $z$ at $r$; the sums for the norm, the bits and the top bits; and the tests of Appendix A, Section 4.

The prototype's setup checks (i) and (ii) mechanically.

**Proposition (Seal).** Assume SP. If no member of the list, together with the data sent, is such a witness, then every round of $\mathrm{Seal}$ errs with probability at most $2^{-128}$, counting the grinding.

*Proof.* The committed matrix has the shape of Proposition 10, whose proof reads the circuit only through (i) to (iv). Item 2 is that proposition's first hypothesis, as its bound of $2^{10}$ applies only to the first list. One clause differs, because our digests are integers. Once the entries are bits, a true coefficient has size below $2^{80}$ and a sent one below $2^{88}$, so the identity checked modulo $p$ holds over $\mathbb Z$. ∎

Since counting alone shows that short vectors $z$ exist, the substance of this result is that the witness can be found. Finding it calls for list decoding, which takes polynomial time and whose concrete cost we have not counted. For final proofs, X1 includes it, and Section 6 says how much time the bounds leave for it.

**Termination.** X1 does not give X2. A rerandomized object has the same statement as its child, and so does a merge followed by a cut, so an extractor might go on finding new children forever. [Chakraborty et al.](https://eprint.iacr.org/2025/311) meet the same difficulty in their malleable SNARKs, and resolve it with a new primitive, adversarial one-way functions.

The default profile simply assumes X2. It fixes the rank at 0, by a constraint, by admission and in the final proof. Otherwise a raised rank would survive merges, cuts and releases, marking an object and keeping it out of any final proof.

The ranked profile uses [rule SR](../recursion/lattice-node-stamp-rule.md), a special case of Theorem 46 in [the page on releasing and absorbing proofs](../recursion/release-then-absorb.md). Even without ranks, most edges of a walk make headway, by reaching a lower type or by changing a bounded measure like the number of epochs covered. Only edges that do neither call for a rank. This leads us to arrange the types in *strata*, as in Appendix A, Section 1, with every other header placed in a bottom stratum. Except for a masking step's copy, each edge belongs to one of three classes, and the parent's constraints alone decide which.

- **X.** The child is in a lower stratum.
- **M.** The child is in the same stratum, and a walk whose other edges keep the measure has at most $m$ such edges.
- **C.** The child has the same stratum and measure. The parent's rank $\mathsf{st}$ lies in one fixed set of $c$ integers in $[0,2^{32})$, and $`\mathsf{st}-\mathsf{st}_J-1\in[0,2^{32})`$ for the child's rank $`\mathsf{st}_J`$.

Every verifier of a final proof tests that its rank is $\mathsf{TOP}=(G/8+1)2^{17}+48$.

| Stratum | Measure | $m$ | $c$ |
|-|-|-|-|
| STAMP | None | 0 | $\mathsf{TOP}+1$ |
| ACTS | None | 0 | 64 |
| NOTE; SEG | The epoch reached | $2^{20}$ | 4 |
| PAIR | None | 0 | 4 |
| TREE | Depth | 32 | 4 |
| PCL | Depth | 32 | $2^{13}$ |
| STRETCH | Length | $2^{16}$ | 4 |
| Closed PART | $\mathsf{cnt}$ | 255 | 64 |
| Open PART | $\mathsf{pos}$ | 86 | 4 |
| OK | The last nonzero policy, and $\mathsf{need}$ | 68 | 4 |

**Theorem R (ranks).** Take the ranked profile, with the Poseidon variant and residue evidence. For (b) and (c), let honest parties follow the ranked rules of Appendix A, Sections 1, 9 and 10.

- (a) From an object of rank at most $\mathsf{TOP}$, every walk of extracted steps ends within $D=2\left(\mathsf{TOP}+67+10(2^{20}+1)+170+33(2^{13}+1)\right)$ steps. So X2 holds, with $D=2^{24.63}$ at $G=128$ and $2^{24.66}$ at $G=144$.
- (b) Barring $\mathsf{Col}$, the rank of an object that an honest party releases is a function of the rest of its public part, the chain, the request and the channel. So Theorem P0 keeps its error, given W1 of Section 5 and the hypotheses of rule SR's Lemma NH, by which Theorem H″ survives the added constraints.
- (c) Assume NM and NJ, which say that honest flows have the shapes for which the rule leaves room. Barring $\mathsf{Col}$, and for valid requests, ranks then cause refusals only at the receipt tests of W1, in the flows of wallets, provers and co-payers that NJ names.

*Proof.* (a) Masking steps only copy the header and the rank, so set them aside, except for one that ends the walk. No two of them are adjacent, so at least half of the steps remain. Edges of class X descend, so the walk visits one chain of strata. Within a stratum, the M edges cut it into at most $m+1$ runs of C edges. The parents of two consecutive C edges both have ranks in $[0,2^{32})$, so the test on their difference holds in $\mathbb Z$, and the rank falls inside a set of size $c$. So the walk has at most $2\sum(m+1)(c+1)$ steps, summed over the chain.

A step with a STAMP child outputs a STAMP, so the walk is in that stratum only at its start. As $m=0$ there, its ranks stay in $[0,\mathsf{TOP}]$. Elsewhere Id and Drop, the only steps that make unclassified headers, have ranks from 60 to 63. Each measure is an integer that is range-checked at its M edge and carried unchanged to the next, as Theorem 1 on the rule's page checks step by step. The longest chain is STAMP, ACTS, NOTE, SEG, PAIR, TREE, PCL, which gives $D$.

(b) and (c) are parts (i) and (ii) of Theorem 2 on that page. A released rank is a constant, or is fixed by $(h,x,\lvert S\rvert)$. Theorem P0 only applies Theorem H″ to each release in turn, which Lemma NH allows. Foreign objects below STAMP enter by X or M edges, which ignore their ranks. A stamp that a party builds itself, with at most $n$ roots at every step, has rank at most $2n+2$ before its release, which leaves room for the merges above it. And either $\mathsf{can}$ rises, or the job is the one further release that takes a stamp from a private link to the network. ∎

Ranks that count single blocks rather than groups of eight, as the prototype's do, give $2^{25.72}$ and $2^{25.83}$ in (a). Assumption NJ leaves out fee bumps, renewals without a kept $`\{b\}`$, reorganizations, changes of $G$, and the retry of a release that has no slim form. The theorem does not cover the standard variant, which would need two more constraints, or the steps of profile N.

Termination has a price. A stamp from the network can no longer be just rerandomized, cut or given another fee root, and then passed on at the same anchor. Nor can it be unanchored. Nothing can be built on rank $\mathsf{TOP}$, and a forwarded NOTE, SEG or OK shows its provenance to the next host. We also chose, without being forced to, that a pooled stamp has one expiry, and that a received ACTS, closed PART or PCL takes no C edge.

**Aimed walks.** Suppose that a merged stamp has a false root $r$. We extract the merge, evaluate both children's polynomials at $r$, and go on into a child where it vanishes. If we reach a spend whose nullifier was recorded after all, we turn to its NOTE, then to the segment that covers that epoch, and then to the bucket that should have held the value. What we carry down the path is an *aim*, which we can test from the chain, the steps above, the honest policies and the list of leaked keys. A *search* asks for something, and a step *discharges* it by supplying that. A *fault* is a clause of Lemma I that fails at the object in hand.

From here on, an input is also evaluated if an extracted step or the rule below hashes it, and an input of the sponge $\mathsf{ch}$ may be spread over the steps of a walk. A *chain word* is a $T_j$ of a closed epoch, or one of the starting words $`T_{-1}`$ and $`T_{-2}`$. An object that carries an aim meets the condition stated with it. The searches are these.

- **Root.** A root $r$ of an accepted version, with the tag and arguments that the validator hashed. It is a root of a STAMP's $S$ or a nonzero root word of an ACTS. Unless $r$ is a $b$, the object's anchor is 0, or is canonical and at or before the anchor of the accepted stamp.
- **History.** A NOTE with $\mathsf{ok}=1$ whose $T$ is the chain word $`T_{\mathsf{te}-1}`$, or a NOTE further down the same run of binding steps.
- **Value.** A SEG whose $T$ is a chain word and which has no header fault, an epoch $j$ that it covers, and a value $y$ that occurs exactly once in $`\mathsf{Base}_j`$. The steps above hold a sponge input with the digest of the segment that the NOTE took, and with $y$ in the place of epoch $j$. Below the step that reads epoch $j$, the aim goes on down the same segment.
- **Bucket.** A TREE for epoch $j$ whose $T$ is a chain word and which has no header fault, at a place on a path of $`H_{\mathsf{node}}`$ links to a name, together with a column $O$ that has that name. Either $O$ has a root outside $`\mathsf{Base}_j`$, or $O(y)\ne0$ for a $y$ that occurs there once. In the second case the path follows the classes of $y$ for the tree's $R_0$, and the tree's string spells them down to its depth.
- **Position and sum.** A PART below a PClose, for a list of length $n_1\le240$. If it is closed, it is *tight*: $`\mathsf{cov}<2^{n_1}`$, and $\mathsf{cnt}\ge1$ is the number of ones in $\mathsf{cov}$. The aim is one position $i$ in $\mathsf{cov}$, or all of them with their sum. An open part carries the aim of the closed part above it in the same pass.
- **Signer.** An OK with a place that holds an honest policy $\mathsf{ak}$, of which fewer than $t$ keys are leaked. At the first place, $\mathsf{need}$ is the number $q$ of distinct leaked seats met so far, and if $q>0$, then $\mathsf{last}$ is the lowest of them less a number in $[0,16)$, in $\mathbb F$. At a later place $q=0$. In the standard variant there is one more form: an OK with $\mathsf{new}=1$ and $\mathsf{ak}$ at the first place, where $\mathsf{last}-1$ is not a leaked seat.

The faults are these.

- **Zero.** One of words 2 to 15 of a STAMP, or a word for the pending segment or the sponge of a NOTE with $\mathsf{ok}=1$, is not 0.
- **Stretch.** The end is canonical, and a word $a$ that is the start or a root of $S$ is not an anchor at or before the end.
- **Header.** The $T$ of a TREE, PAIR or SEG is a chain word, but the epochs and the words $T'$, $\mathsf{mid}$ and $T$ are not as Lemma I states, with $`0\le e_0<e_1`$ for a SEG and $j\ge0$ otherwise.
- **String.** A TREE or a column of a PCL has a depth $d$ outside $[0,32]$, or a string outside $[0,2^d)$.
- **Range.** The end of a column's range lies on $c_j$, counting $`H_{\mathsf{op}}(j)`$, but its start does not lie on $c_j$ at or before the end.
- **Stray, double, missing.** The range of a column $S$ ends on $c_j$ and has no fault, and $M$ lists the values in it. Either $S(y)=0$ with $y\notin M$; or $(X-y)^2$ divides $S$ and $y$ occurs at most once in $M$; or $S(y)\ne0$, while $y$ occurs once in $M$ and its shifts down to the column's depth are nonzero and spell its string.
- **Count.** A closed part has $\mathsf{cnt}\notin[1,255]$ or $`\mathsf{cnt}<\mu(\mathsf{cov})`$. Here $\mu(\mathsf{cov})$ is the least number of powers $2^i$ with $`i<n_1+2`$ that sum to $\mathsf{cov}$ in $\mathbb F$, taken as infinite above 255. An open part carries this fault too, down its pass.
- **Keccak.** The words of a KEC are not those of the true run on the blocks that the Alg step above has hashed.

**Lemma Aim (aims).** At each extracted step, an efficient rule discharges the aim, passes an aim to one child, or exhibits $\mathsf{Col}$. A fault is never discharged. The one exception is the sum of a bundle made of parts, which takes up to $n_1$ walks. A walk from a root of an accepted version that ends without $\mathsf{Col}$ outputs the following.

- (i) For $d_i$ or $f$: the shape of a fact, on the validator's arguments. A walk that goes on from a spend into its history ends without $\mathsf{Col}$ only if inclusion holds at the stamp's anchor, and no $`\mathsf{nf}_j`$ with $e_0\le j\le e-2$ occurs exactly once in $`\mathsf{Base}_j`$.
- (ii) For $b$ and a position $i$: an opening of $a_i$, with a policy $\mathsf{au}$, and a mask that holds $i$. If $\mathsf{au}$ is honest with fewer than $t$ leaked keys, also a valid signature on $`(H_{\mathsf{msg}}(m,\mathsf{mask},\mathsf{com},\mathsf{flo}),\mathsf{au})`$ under a member's key that is not leaked.
- (iii) For $b$ and the sum: openings of all $n_1$ descriptors, with a fee slot exactly at the last, whose signed values sum to $\mathsf{vbal}$ in $\mathbb F$.

*Proof.* We read the proof of Lemma I backward, one step at a time, with the checks O1 to O9 and the steps as Appendices A, D and E state them. An extracted step satisfies its constraints and its identities exactly, reads the header of an absent child as 0, and shares with a child each column that it reads there (clauses M to Q of the theorem in Appendix G (slim form), Section 3, and the duties of a rule there). Two views of one commitment give a solution, by Lemma L1 of the lattice merge proof. We say that a case *closes* if the step's constraints either rule it out or exhibit $\mathsf{Col}$. Lemma W serves in this form, since its proof compares one link of the step with one of the validators'. It also shows that the words on each chain are distinct, so "at or before" has a meaning. By Lemma 5 there, two extracted columns with one name, or one of them and a recorded chunk, are equal or exhibit $\mathsf{Col}$.

*Copies.* Id and the masking step pass on every aim, since the child has the same header and columns. So does Drop, since the aims at its types read no column of the object. Below we treat the other steps. A fused step is its parts in sequence, and costs no further extraction.

*Roots.* Unanchor opens its one root under $`H_{\mathsf{bd}}`$. That closes the case unless $r$ is a $b$, and then $r$ is a root of the child. At Unmerge, $S_1(r)=0$. At Merge, Flush, Join and PClose, $S$ is a product of children's polynomials and factors $X-r'$, so one of them vanishes at $r$, even if $S=0$. Either the step makes $r'$, or it is a nonzero word from the header of a child. If that child is an ACTS we follow it, and if it is a STAMP it has a zero fault. The Act steps fill their root words in the same two ways. In all these steps but Unanchor, the child's anchor is the parent's or 0. At Lift the end of the stretch is the output's anchor, which is not 0, and so is canonical unless $r$ is a $b$. The lifted child's anchor is 0, the start or a member. For $d_i$ and $f$ we look it up, and if it is neither 0 nor an anchor at or before the end, the stretch has a fault. Otherwise the root passes to the lifted child.

At the step that makes $r$, the tag and arguments are the validator's, or we have $\mathsf{Col}$. For $d_i$ and $f$ the step's constraints give the shape. There $e_0$ is the integer in $(e-2^{20},e]$ that O2 allows, and inclusion is false if it is negative. A spend is added at a nonzero anchor $P$, by O1, so $P$ is canonical, and Lemma W makes the words under it the chain's own. For a new note, O8 picks the true $`r_{e_0}`$. The path ends at a name recorded by $P$, the column is that chunk, and $\mathsf{cm}$ is a root of it. A second spend that shares the chunk has the $e_0$ of the first, which is new by O8, and its $\mathsf{cm}$ is a root of the same column. There is nothing to exclude, so the aim is discharged. For an old note, O8 gives a NOTE with the spend's $\mathsf{cm}$, $\mathsf{mk}$ and $e_0$, with $\mathsf{ok}=1$, and with $`T=T_{\mathsf{te}-1}`$, where $e-1\le\mathsf{te}\le k$. All epochs below $\mathsf{te}$ closed by $P$. So (i) follows if the history aim is discharged only when $`0\le e_0<\mathsf{te}`$, $`\mathsf{cm}\in\mathsf{Base}_{e_0}`$, and no $`\mathsf{nf}_j`$ with $`e_0\le j<\mathsf{te}`$ occurs exactly once.

*Zero faults.* Lift copies the type and the root words of its child, and passes the fault on. Every other step that makes a STAMP, or a NOTE with $\mathsf{ok}=1$, sets these words to 0.

*Stretch faults.* At StretchExt, Lemma W walks back from the end over the step's links, so the new members and the word that the links start from are anchors at or before the end. That word is the start if there is no child, which closes the case. Otherwise it is the child's end, and $a$ is the child's start or a root of its $S$. At StretchJoin we look up the right child's start. If it is not an anchor at or before the end, it is a fault of the right child. Otherwise both ends are anchors at or before the end. They are the step's only new members, so $a$ is the left start or a root of a child's $S$.

*History.* We walk down the binding steps to the first that takes a segment, and keep the groups of nullifiers that they absorb. As we read a step we look up each $`\mathsf{nf}_j`$ that it absorbs in $`\mathsf{Base}_j`$, and note the first that occurs exactly once. The words $\mathsf{cm}$, $\mathsf{mk}$, $e_0$ and $T$ are copied on the way, and so are the digest and end of the pending segment. At the top of the run the marked epochs end at $\mathsf{te}$, and each lower step marks all its epochs up to the $e$ of the step above. Every $e$ is below $2^{20}$, so these are equations in $\mathbb Z$. At a Bind that takes a segment we test the words for the pending segment and the sponge in its NOTE child, which has $\mathsf{ok}=1$, and follow a zero fault if there is one. Otherwise, and at NoteInit and Old, the sponge starts from its first state, and the segment has our $T$, ends at $\mathsf{te}$, and starts at the step's own epoch $j_0$. If it has a header fault we follow that. If not, $`0\le j_0<\mathsf{te}`$, and the run has absorbed exactly the $`\mathsf{nf}_j`$ with $`j_0\le j<\mathsf{te}`$, ending in the segment's digest. If we noted one, it starts a value aim at the segment. Otherwise, at Bind, the NOTE child has the epoch $j_0$ and the word $`T'=T_{j_0-1}`$, and the history aim passes to it.

At NoteInit and Old, $j_0=e_0$, and $`\mathsf{mid}=T_{e_0}`$. If $`\mathsf{cm}\in\mathsf{Base}_{e_0}`$, the aim is discharged, since the runs above have covered every epoch from $e_0$ to the first $\mathsf{te}$. Suppose not. At NoteInit, Lemma W and the inputs of $`H_{\mathsf{leaf}}`$ give $`r_{e_0}`$, and the case closes as for a new note. At Old, the tree has depth 0 and $T=\mathsf{mid}$. It gets a header fault, or a bucket aim with a column $O$ such that $O(\mathsf{cm})=0$.

*Header faults.* RouteStore evaluates $T$ as $`H_{\mathsf{ec}}(T',j,\cdot,\cdot)`$, so Lemma W closes the case, and a starting word as output is $\mathsf{Col}$. TJoin copies $j$, $T'$ and $T$ from its first child. At Pair we test the right child, which has the same $T$. If it has no fault, then $\mathsf{mid}$ is the chain word before $T$, and the fault is the left child's. At Seg we test the TREE or PAIR, which has the same $T$. If it has no fault, its $T'$ is the chain word before its first epoch $e\ge0$. With no SEG child the header is then right. Otherwise the child ends at $e$ and at that word, and has the same $e_0$, $T'$ and $\mathsf{mid}$, so it has the fault.

*Values.* At each Seg step we test both children for a header fault, as above, and keep the values absorbed. If the step does not read epoch $j$, then $`e_0\le j<e`$, so it has a SEG child, which covers $j$. If it reads $x_j\ne y$, we go on down to the first step of the segment, where the sponge starts from its first state. We then hold two inputs of $\mathsf{ch}$ over the same groups of four epochs, with zeros outside $[e_0,e_1)$. They differ at $j$ and have the same digest, which is $\mathsf{Col}$. If $x_j=y$, the step shows a column $O$ with $O(y)\ne0$, and a path to its name whose bits $b_0,b_1,\dots$ are the classes of $y$. A Pair hands the root and the offset $R_0$ for epoch $j$ to one child, of depth 0, whose header is right because the pair's is. That tree has a string fault unless its string is 0, and otherwise it gets a bucket aim.

*Buckets.* Let the path have the words $w_0,\dots,w_\ell$, where $w_0$ is the root, $w_\ell$ is the name, and $`w_{k+1}`$ is input $`2b_{2k}+b_{2k+1}`$ of the link that outputs $w_k$. A tree with this aim holds $w_k$ at depth $2k$, and inputs $`2b_{2k}`$ and $`2b_{2k}+1`$ of that link at depth $2k+1$. A step at even depth evaluates $w_k$ under $`H_{\mathsf{node}}`$. So $`k<\ell`$ and the inputs are the path's, or we have $\mathsf{Col}$. At TJoin we go to the side $b_d$. Both children have the parent's $j$, $T'$, $T$ and $R_0$ and the depth $d+1$, and that side has the string $2\pi+b_d$. If that child is absent, then $`w_{k+1}`$ is the empty word, though the path has it as a node or a name, which is $\mathsf{Col}$. At RouteStore, $`w_{k+1}`$ is the name of $`O_{b_d}`$, or of $O_1$ without a split. So $k+1=\ell$, and that output is $O$. Lemma W puts the end of the range at the end of $c_j$, and the range starts at $`H_{\mathsf{op}}(j)`$. So $O$ is an output of a Route over $`M=\mathsf{Base}_j`$, with a stray root $\mathsf{cm}$ or a missing value $y$, and we go on as for Route. Every step on parcels ties $j$ and $R_0$ to those of its children.

*String faults.* At Ingest a new column has depth 0 and string 0, and an extended one keeps those of the child's column. Route and RouteStore check $`d<32`$, and keep the string $\pi$ or output $2\pi+b$ at depth $d+1$. TJoin checks $`d<32`$ and $`\pi<2^{32}`$, and its first child has $2\pi$ or $2\pi+1$ at depth $d+1$. In each case, if the first child's column or tree has no string fault then the output has none.

*Range faults.* At Ingest, Lemma W walks back over the ticks, so the fault can lie only in the child's column, whose end is then on $c_j$. At Route an empty range has no fault. With two columns we test the right one, and if it has no fault the left one ends on $c_j$ and has it.

*Stray, double and missing values.* We first test the ranges of the columns read, the right before the left, and follow a range fault. Otherwise the output's range splits into the ranges of its factors: $O_0O_1=q_Lq_R$ at Route, and a chunk, 1, or a chunk times a column at Ingest. A column set to 1 has an empty range. A chunk's name is the recorded one by Lemma W, so the chunk is the product over its list, and has none of the three faults.

- A stray root of an output is a root of a factor, and lies outside that factor's range.
- If $(X-y)^2$ divides an output, it divides the product. Then it divides one factor, or $y$ is a root of both and lies outside the range of one.
- Let $y$ be missing. At Ingest, and at Route without a split, the output is the product. So no factor vanishes at $y$, and $y$ is missing from the one whose range holds it, at the same depth and string. At a split, let the output be $O_b$, with the string $2\pi+b$. We follow a string fault of the child if there is one. Otherwise the strings are integers, so $b$ is the class of $y$ at depth $d$, and $\pi$ spells the classes before it. If $`O_{1-b}(y)=0`$, then $(X-y)^2$ divides $`O_{1-b}`$ by Lemma Gr(b) of Appendix E, and we are in the case above. If not, $q_Lq_R$ does not vanish at $y$, and we argue as without a split.

*Bundles.* Let the walk of $b$ reach Join. Its chain $D$ and the validator's start at 0, have $\lceil n_1/3\rceil$ links and end at the same word. Walking back, they read the same list or collide. So Join opens every $a_i$, under the mask $2^{n_1}-1$, which gives (iii) and the first half of (ii). At PClose, the child is closed, with $\mathsf{pd}=0$, the sum $\mathsf{vbal}$, $\mathsf{cnt}=n_1\le240$ and $\mathsf{cov}=2^{n_1}-1$. So it is tight. The words $M$, $D$ and $n_1$ are equal across every merge below.

*Passes.* A closed part that a Part step outputs ends a chain of Part steps, joined by open parts, and we always walk it to its first step. There $\mathsf{pos}$, $\mathsf{cov}$, $\mathsf{cnt}$, the sum and $D$ start at 0, the power starts at 1, and the child is an OK with $\mathsf{need}=0$. Each step raises $\mathsf{pos}$ by at most 24 and checks that it is below 256, so it counts the words read. At closing it is a multiple of 3 in $[n_1,n_1+2]$, so the pass reads $L$, as at Join. Hence $\mathsf{cov}$ is the sum of $2^i$ over the $\mathsf{cnt}$ distinct positions $`i<n_1+2`$ that the pass opens, and is below $p$. It equals the mask by O5. The first step opens $M$ to the $(m,\mathsf{com},\mathsf{flo})$ of PClose, or collides with it, and its OK has $`\mathsf{msg}=H_{\mathsf{msg}}(m,\mathsf{mask},\mathsf{com},\mathsf{flo})`$ and the policies that the pass copies.

*Count faults.* A sum of at most 255 powers below $2^{242}$ is below $`2^{250}<p`$, so it is the integer $\mathsf{cov}$. Joining equal powers, as in Lemma M, shows that the least number is the number of ones among the low $n_1+1$ bits, plus $\lfloor\mathsf{cov}/2^{n_1+1}\rfloor$. A pass closes with $1\le\mathsf{cnt}\le255$ and $\mu(\mathsf{cov})\le\mathsf{cnt}$, so it has no count fault. A PMerge with one child copies $\mathsf{cov}$ and $\mathsf{cnt}$, so a count fault and tightness pass to that child. Let a PMerge have two children, neither with a count fault. The counts add in $\mathbb Z$, to a number in $[1,255]$, and the children's sums together write $\mathsf{cov}$ with at most $\mathsf{cnt}$ powers. So the output has none. If the output is also tight, no shorter sum exists and joining is impossible. The powers are then the distinct binary digits of $\mathsf{cov}$, so the children are tight, and split the parent's positions between them.

*Positions.* At PMerge we follow a count fault of a present child, or else the child whose $\mathsf{cov}$ holds $i$. The pass below opens position $i$, as binary expansions are unique, with a nonzero $\mathsf{au}$ among the policies of its OK. Here and at Join, if $\mathsf{au}$ is honest with fewer than $t$ leaked keys, that OK gets a signer aim with $q=0$.

*Sums.* The sum of a part depends on the pads behind the tags in its columns, which only lower steps know. So we open the tree of merges depth first. Each walk starts at an unopened child, and ends at the first step of a pass or follows a count fault, which ends the search. The walks start at tight parts and end in disjoint, nonempty sets of positions, so there are at most $n_1$. If no fault is met, the passes open every position once, and by O5 a fee slot exactly at the last. Now go up the opened tree. Each $\mathsf{pd}$ is a bit. By O7, a part with $\mathsf{pd}=1$ has the products over two multisets of tags as $\mathsf{lo}$ and $\mathsf{hi}$, and its sum is that of its values, plus the pads of the first multiset and less those of the second. Where a step sets $\mathsf{pd}=0$, the two products are equal and monic, so the multisets are equal. The pads then cancel, or one tag has two openings. At the top $\mathsf{pd}=0$, which gives (iii).

*Signers.* Take Sig first. A later place is copied from the same place of the child, or from the place before if the step opens a new policy, and then the child has $\mathsf{need}=0$. The child is present, as $\mathsf{ak}\ne0$. At the first place the step opens $\mathsf{ak}$. Barring a collision with the hashes that made the policy, it has the true $\mathsf{alg}$, $t$ and tree, and the nonzero leaf at its seat $\mathsf{last}-1$ is a member's digest, over that member's $\mathbf t_1$. If that key is not leaked, the witness is the signature (Lemmas NW, UH and UC of Appendix D), and the aim is discharged. Otherwise this is leaked seat number $q+1$, below the others. If the step continues the policy, the child has $\mathsf{need}=q+1$, and its $\mathsf{last}$ is the seat less a number in $[0,16)$. The step that set it made it one more than a seat, so it is an integer in $[1,16]$ and at most this seat. If the step opens the policy, then $q=t-1$, and we would have $t$ leaked seats, so this case does not arise.

In the standard variant the signer join treats later places in the same way. At the first place, if it opens a new policy, the aim passes unchanged to the child with $\mathsf{new}=1$. If it continues the policy, that child names the seat $\mathsf{last}-1$. If this is not a leaked seat, we go to that child with the last form of the aim. If it is, we count it and go to the other child, which has $\mathsf{need}=q+1$, and whose $\mathsf{last}$ is the seat less a number in $[0,16)$. A seat that we count next, or meet at Alg, is that $\mathsf{last}$ less 1 and lies in $[0,15]$, so it is lower as an integer. Only Alg makes $\mathsf{new}=1$. It sets the later places to 0, so we meet it at the first place. It opens $\mathsf{ak}$, and its seat is a member's. That seat is not leaked, by the last form of the aim or because $q=\mathsf{need}=t-1$. So $\mathbf t_1$ and $\mathit{tr}$ are the member's, barring $\mathsf{Col}$. We compute $\mu$ and $\tilde c$ from $\mathit{tr}$, $g$ and $\mathbf w_1$ outside the circuit. If $\mathrm{SampleInBall}(\tilde c)$ is the step's $c$, then $(\tilde c,\mathbf z,\mathbf h)$ is a valid signature, as in Theorem ST, and the aim is discharged.

*Keccak faults.* If it is not, let $`X^*`$ be the true state where the two Kec steps meet, and compare $`H_{\mathsf{sd}}(X^*)`$ with $\mathsf{sd}$. If they differ we go to the first Kec step. Its blocks are those of Alg, or $`H_{\mathsf{wd}}`$ collides, so by Lemma KR it ends in $`X^*`$, and the case closes. If they agree we go to the second. It starts from $`X^*`$ and reads the blocks of Alg, or one of the two digests collides, so Lemmas KR and SB give $c=\mathrm{SampleInBall}(\tilde c)$, and the case closes.

*Cost.* At one step the rule makes a bounded number of lookups in tables of the chain's words, evaluates a few columns and their derivatives at a point, and at Alg runs Keccak. What it keeps grows by a bounded amount at each step. It is compared once, at the end, and we charge that to the steps that stored it. ∎

So a walk pays for the depth of the tree and not for its size. Let $`\mathrm{Adv}_{\mathsf{Col}}(t)`$ bound the probability of $\mathsf{Col}$ in time $t$. If $\mathrm{Dec}$ makes $q$ tests with its private randomness, the error of one walk out of $k$ is

```math
\delta(k)=D\,\kappa(t+kD\tau)+\varepsilon_{\mathrm{Seal}}+65q/p.
```

**Theorem T (funds).** Assume X to depth $D$, SP and the hypothesis on compilation. The attacker may be given the randomness of every host.

(a) *Spend authority.* Take honest policies with fewer leaked keys than their thresholds, notes that an honest wallet lists, and descriptors whose openings were shown to $\mathrm{Sign}$. Count as a violation any case of Theorem A under a sighash and mask that no honest device showed, and any second spend of such a note. At such a descriptor, count also acceptance after its deadline, a fee above its cap, and a pair or $`\mathsf{cm}_F`$ other than the one that the opening, $x$ and the fee determine. A violation has probability at most

```math
3\,\delta(3)+N_k\,\mathrm{EUF}+\mathrm{PRF}(\mathsf{seed})+\mathrm{Adv}_{\mathsf{Col}}(t+3D\tau).
```

Here $N_k$ counts the honest keys, $\mathrm{EUF}$ is the advantage in forging under one of them, and $\mathrm{PRF}(\mathsf{seed})$ is that against the derivation of keys from seeds, both in time $t+3D\tau$. The last covers all the seeds in $\mathrm{Sign}$ together, so a seed that is stolen whole must be named at the start and left out. If the attacker may ask for whole seeds as it goes, the term becomes $N_k$ times the advantage for one seed.

(b) *Supply integrity.* Call an accepted version *foreign* unless honest parties hold openings and signatures that give each of its roots the shape of a fact, on the arguments that the validator hashed. Let $N_A$ be a bound, fixed in advance, on $1+\sum(2n_1+1)$, summed over the foreign versions. Value is created with probability at most

```math
N_A\,\delta(481)+\mathrm{Adv}_{\mathsf{Col}}(t+N_AD\tau).
```

*Proof.* A walk applies X1 at most $D$ times, each time to the algorithm that runs the attacker, the walks nested before it and the steps so far, and outputs the child that Lemma Aim picks. With $k$ nested walks that algorithm takes time at most $t+kD\tau$, so one walk errs with probability at most $\delta(k)$. A walk stops at the first lattice solution that it finds, which counts as $\mathsf{Col}$.

(a) The reduction knows the openings of the listed notes and of the descriptors shown to $\mathrm{Sign}$, so it recognizes a violation on the chain, and the position that it names. Walk that position's root down to the step that shows its shape. Then walk $b$, aiming at the position, down the chain of OK objects. The proofs of Theorems A and Y read only these two outputs, and give $\mathsf{Col}$ or a forgery under a key that the reduction guessed in advance. The walks see only the answers of $\mathrm{Sign}$, which do not depend on the guess, so it is right with probability $1/N_k$, at whatever time keys leak. If the attacker may also ask for whole seeds as it goes, the reduction guesses first, stops if the guessed key leaks, and replaces only the derivation from that key's seed.

For a second spend, let $P_1$ and then $P_2$ be two accepted positions that show nullifiers of the note, in versions of epochs $e_1$ and $e_2$. Walk the root of $P_1$ to its shape, which makes it a spend with $`\mathsf{tg}_0=\mathsf{nf}_{e_1}\in\mathsf{Base}_{e_1}`$. If another position records the same value in that epoch, walk its root too. The two shapes contradict K4, as in the proof of Theorem F, unless they exhibit $\mathsf{Col}$. Otherwise walk the root of $P_2$. Its shape leaves only $e_2\ge e_1+2$, by the other four cases of Theorem D, and the same walk goes on with the aim that $`\mathsf{nf}_{e_1}`$ occurs exactly once. No case needs more than three walks.

(b) Within one foreign version we nest the walks. The $n_1$ walks of the $d_i$ and $f$ output each position's kind and value, and go on along inclusion or exclusion if either is false. One walk of $b$ aims at the sum, and the passes of co-payers add fewer than $n_1$ more. That makes at most $2n_1+1\le481$ walks. The extra 1 in $N_A$ is for the first false inclusion or exclusion under a shape that honest parties hold.

Walks of different versions are not nested: each version's walks extend the same run of the attacker. Number all the walks once the attacker has stopped. An algorithm that picks a number up to $N_A$ at random, and runs that walk after those nested before it, errs with probability at most $\delta(481)$. So some walk errs with probability at most $N_A\delta(481)$. The collision finder runs all the walks, in time $t+N_AD\tau$. If none errs, their outputs and the honest openings supply every shape, inclusion and exclusion that the proofs of Theorems F, D and S read. So either those conclusions hold, or the outputs exhibit $\mathsf{Col}$. ∎

The factor $N_A$ makes (b) much the weaker bound, and keeps it well above zero even for an idle attacker (Section 6).

**Renewal by strangers.** One signature serves many versions, so signatures do not stop a stranger from renewing a payment or raising its fee. What should stop them is that each $d_i$ and $f$ opens a descriptor, which takes its secret blinder $\theta$. Here soundness meets privacy, since the argument must extract from the attacker's proof while the honest releases keep $\theta$ hidden. So we assume the conclusion, in (ii) below. Part (i) is a case that a privacy theorem would free from the assumption.

**Theorem V (no renewal by strangers; conditional).** Let $m$ be an honest wallet's sighash. Call a version of $m$ *unreleased* unless holders of its blinders have released all its roots $d_i$ and $f$.

- (i) Suppose that Problem P has a solution along the route of Section 5. Let the attacker lack $\mathsf{chg}$, $\mathsf{nk}$, $\mathsf{hk}$ and the randomness of the hosts that hold the session, and have no $\mathsf{mk}$ or $`\mathsf{rcm}_F`$ from any opening or NOTE of the note concerned. Consider an accepted, unreleased version that shows, at an honest position, a $`\mathsf{cm}_F`$ or nullifier that no release, request or body has shown. With $q$ guesses, this has probability at most $q/p$, plus the terms of Theorem T(a) and of that solution.
- (ii) *By assumption,* no efficient attacker gets an unreleased version accepted, in that case or any other.
- (iii) *By assumption,* if an accepted stamp has a root $d_i$ with an honest blinder, then its anchor descends from one at which that root was released.

*Proof sketch.* In (i), the value is the true one by Theorem T, and after the last hybrid of the route it is uniform. ∎

We call (ii) and (iii) *X beside releases*, after the reason to expect them. Suppose that Assumption X held with an oracle for releases beside $\mathrm{Sign}$, with walks stopping at released statements. A walk aimed at an unreleased root would meet none of those, and so would output $\theta$. Only then would we replace releases by the simulator, and test $\theta$ by a second call to the PRF. For (iii), only $b$ can be unanchored, and Appendix A, Section 9, anchors every $d_i$. Only the prototype's input-tied retry rule uses (iii), and the deadline and the fee cap hold without either assumption.

**The specified deadline and rule TK.** The specification only narrows what the steps accept, and changes how wallets choose words that the proofs treat as arbitrary. So the results on funds survive.

**Lemma (transfer to $\Lambda$ and TK).** Narrow the steps' range for $\mathsf{dl}-x$ to $[0,\Lambda)$, take delivery slots of the length in Appendix A, and let devices and hosts follow rule TK. Each of the following results then carries over, as far as it holds for the wider range.

- (a) Lemmas W, I and M, and Theorems F, D, S, S′, U, Y and A. Theorem Y gains $`\mathsf{dl}<x+\Lambda`$.
- (b) Lemma Aim and Theorem R(a); and Theorems R(b), P0 and T, with their hypotheses read on the new circuits.
- (c) Theorems E1 and E2(a) of Appendix E (windows and sync), and Theorems AP(a) to (d), J1 and J3 of Appendix F (keys and delivery), in the scope stated there.

*Proof.* (a) By K8, $`\Lambda\le E<2E`$, and no other constraint changes. So a derivation over the new steps is one over the old, with the same words and hash evaluations. Rule TK changes none of K0 to K7. The slots enter only through the $\mathrm{B2}$ value $m$, of which the proofs use only that two inputs with one value exhibit $\mathsf{Col}$. Sections 2 and 3 cover all derivations, and $\theta$ is a free word in every fact, so they never read how wallets derive it. Finally, add $`\mathsf{dl}-x<\Lambda`$ to the shapes of the spend and fee facts. Lemma I reads a shape off the step that makes the root, and hands it on unchanged to Theorem F.

(b) No stratum, measure or rank reads $\mathsf{dl}$ or $\theta$, which gives Theorem R(a) and (b). In Lemma Aim, the aim at a root ends at the step that makes it, whose constraints give the new range. Theorem P0 covers every true step of its two shapes, other than Kec, on children that $\mathrm{Dec}$ accepts, and the public parts have the same words. In Theorem T the hosts' randomness is given away, and the reduction runs the devices with $\mathrm{Sign}$. Under both retry rules, $\theta$ is host data, or $\mathrm{B2}$ or $\mathrm F(\mathsf{ovk};\cdot)$ of host data. The $\mathsf{rcm}$ of a lock, hold or void is a value of $\mathrm F(\mathsf{ovk};\cdot)$ too, and the reduction computes all these from $\mathsf{ovk}$, after the same hop $\mathrm{PRF}(\mathsf{seed})$. A violation of Theorem A needs a sighash and mask that no device showed, so two approved builds with one pad, or with one void descriptor, are no violation. The other violations are against Theorems F, D and Y.

(c) Those proofs use K3, K4, K6, the constraints of Part, the openings, Theorems A, D and F, and the device's tests. A lock, hold or void is an output whose descriptor the device recomputes at $v=0$, and it has one opening. So, like a dummy, it adds nothing to the amounts on the screen. ∎

Privacy is another matter. Under rule TK the same $\theta$ keys a pad and several descriptors, and retries expose a shared pad. Whether a solution to Problem P, and along with it Theorems V(i) and J2, would still apply after the leaks of Appendix F (retries), Section 3, join that problem's list is open. So is the transfer of Theorem R(c) and of Theorem AP(e) of Appendix F (keys and delivery).

#### 5. Privacy

Privacy comes in two halves. A released proof has to keep its witness hidden, and everything else in a transaction has to look random. We begin by showing that releases hide, and then give an efficient way to simulate one. Combining the two halves is an open problem, posed below as Problem P.

**What a release hides.** An object's *public part* $\mathsf{pub}$ is its header, its set and its rank. Theorem H″ of [the lattice merge proof](../recursion/lattice-proof-node.md) puts a release close to an ideal distribution $\mathcal S(\mathsf{pub})$, which knows nothing else. This holds for every hash $H$, and for all but a fraction $2^{-8000}$ of keys $A$. A release sometimes has to restart, and we allow it 16 runs. Counting the error of the samplers, the statistical distance is then at most

```math
\varepsilon_H=2^{-130.6}.
```

It follows that two releases with the same public part lie within $2^{-129.6}$ of each other. With the challenge cap the allowance is 27 runs, and the two bounds are $2^{-129.9}$ and $2^{-128.9}$.

The bounds are conditional, and we refer to their conditions as the *hiding hypotheses*. They are (c″), (s) and Assumption (samplers) of the lattice merge proof: the prover's claims are true on valid inputs, its randomness is true, its samplers are accurate, its filters and tests are exact, and nobody sees its timing. They also include three facts about the tables, which say where the circuit reads its masks and which a program tests. Clause B of Appendix G states these facts and, under all of these hypotheses, proves the theorem for our fold and its specified provers. Lemma SL there carries it to the slim form.

**Theorem P0 (releases hide).** Assume the hiding hypotheses, and take any $H$ and any key $A$ outside the excluded fraction. Let honest parties call $\mathrm{Rel}$ at most $q$ times in any run, counting every release that is made again, on true steps of shape (a) or (b) in Appendix C, other than Kec, whose children $\mathrm{Dec}$ accepts when its comparisons are exact. Each call has fresh randomness, and only its output is used afterward. The inputs may depend on all that came before, earlier releases included. Compare this run with one in which call $i$ returns a fresh sample from $`\mathcal S(\mathsf{pub}_i)`$. The two are within $q\varepsilon_H$, plus the probability that some call is refused. This holds for an observer with unlimited computation who sees the releases, their slim forms and any of the children, whether or not the children's statements are true.

*Proof.* Let $\mathrm{Rel}'$ return a sample from $\mathcal S(\mathsf{pub})$ where $\mathrm{Rel}$ would refuse. It is within $\varepsilon_H$ of $\mathcal S(\mathsf{pub})$ on every input above, and differs from $\mathrm{Rel}$ only at a refusal. Replace the calls from the last to the first. When call $i$ is replaced, the history before it is real, so its input meets the hypotheses, and all that follows is a randomized function of that history and of its output. So each replacement costs $\varepsilon_H$. The slim form, and the decision to make a release again, are functions of the output. ∎

A stamp's public part depends only on its anchor and the transactions that it covers, and, in the ranked profile, on whether it travels point to point, goes to the network or lies under a final proof. As a result, up to that error and setting refusals and timing aside, a released stamp on its own does not reveal the age of a note, its chunk, the services used, the accounts, their policies, schemes and signatures, or the order of any steps before the last release. The theorem compares witnesses for one public part, and does not cover what the roots themselves show, which are hashes of secrets.

**Forge, then release.** To argue that the rest of a transaction looks random, a reduction must make proofs without witnesses. It cannot just sample $\mathcal S(\mathsf{pub})$, which takes a short basis for the lattice of $A$, or a hash that it can program. The usual remedy is a trapdoor branch in the circuit, but we can do without one. A release hides *any* valid, admissible input, even a forged one. So the simulator can make a crude forgery with the right public part, and let an ordinary release wash out the difference.

The forgery uses short vectors in the kernel of $A$, which we hand to the simulator as *advice*. They depend on $A$ alone. The lemma shows that they exist and gives no way to find them, which would mean solving Module-SIS for $A$.

The proof is written in the notation of the lattice merge proof.

**Lemma Sim (an efficient simulator).** Assume the hiding hypotheses. For all but $2^{-8000}$ of keys $A$, there is advice with which an efficient algorithm $\mathrm{Sim}(\mathsf{pub})$ is within $\varepsilon_H+\varepsilon_s$ of $\mathcal S(\mathsf{pub})$, for every $\mathsf{pub}$ with a type other than KEC, an admissible set and a rank at which the identity step can release its header (0 in the default profile). Here $\varepsilon_s=(1-\pi)^{R'}$, where $\mathrm{Sim}$ makes up to $R'$ tries and $\pi$ is a lower bound on the probability, under the hash in use, that one try passes $\mathrm{Dec}$ and admission and is not turned down by $\mathrm{Rel}$ before any run, for every such $\mathsf{pub}$. If the release then runs out of restarts, $\mathrm{Sim}$ does not try again.

*Proof.* A masking step reads each row of a masked column, a polynomial of degree below 64, by evaluating it at $X=16$. So multiples of $16-X$ read as zero. Let $e_0$ be the column with 1 in row 0. For each $`t<64`$ and each digit $\lvert d\rvert\le8$, Lemma R gives a Gaussian column $k$ of width 5.88, with rows of degree below 63, such that

```math
u_{t,d}=dX^te_0+(16-X)k\quad\text{satisfies}\quad Au_{t,d}=0.
```

Up to the unit $2^{-256}$ that every reading includes, this vector reads $d\cdot16^t$ in row 0, and 0 elsewhere. Every field element is a sum $\sum_td_t16^t$, so with $`u=\sum_tu_{t,d_t}`$ we can open the zero commitment to any value in row 0. The $k$ are subgaussian, so by [a union bound](../../code/systems/lattice-node-design/counts.py) some choice of them gives $\Vert u\Vert\le2^{16.9}$ for all $17^{64}$ strings of digits. That choice is the advice.

Now build a *blank* proof in mode B. It has the wanted header and set, with a rank one below the wanted one in the ranked profile. Its other columns, commitments and sumcheck rounds are zero, its messages are the constants that the parser fixes, and its claims about the wiring and the key are true. Each round of a sumcheck leaves out the coefficient that the running claim determines, so zero rounds pass. The equation FIN1 only defines a value for the second sumcheck. In mode B the relation on sets has zero coefficients, and the folded commitment and evaluation are computed, not sent. Apart from the ranges of the challenges, that leaves one check to fail, FIN2, which closes the second sumcheck. Let $\Delta$ be the last claim less the summand at $r$. The check is affine in the value of lane 14 at the point $r$, with a weight $w$ that is known before the last message is sent. If $w\cdot\mathrm{eq}(r,0)\ne0$, let $u$ read $\Delta/(w\cdot\mathrm{eq}(r,0))$. Claim the value $\tilde u(r)$ for that lane's column $j$, and let $z$ be $c_ju$ plus the fold of the set's columns. This repairs FIN2, and $\mathbb E\Vert z\Vert^2\le0.48\cdot2^{42}$, under half of the bound. If $w\cdot\mathrm{eq}(r,0)=0$, the try fails.

Retry with fresh shifts $\mathsf{sg}$ until $\mathrm{Dec}$ and admission pass and the identity step, at the wanted rank, accepts the object for release. The hiding theorem covers crafted children, so it covers this one. ∎

A reduction that may program $A$ should need no advice. In sketch, it plants 64 ternary columns $k$ of density 0.3, each of which has more entropy than a commitment has bits.

The lemma does not specify $\pi$, which depends on the hash. When the key is planted, the prototype's tries succeed at a rate of 0.97 (Section 7), and the rate we assume is a conservative one.

**Assumption (rate of Sim).** For the hash in use and the advice of Lemma Sim, $\pi\ge1/2$.

Then $R'=136$ tries give $\varepsilon_s\le2^{-136}$. Theorem E4 of Appendix E (windows and sync) depends on this assumption, as do Theorem J2 of Appendix F and our route to Problem P.

**What wallets must do.** A hiding proof is no help if the wallet gives itself away by what it accepts, sends or refuses. So we ask six things of it.

- **W1 (receiving).** It accepts a foreign object only if $\mathrm{Dec}$ and admission pass, and the whole public part, rank included, equals a value fixed by the chain and the request. For a TREE it tests the header and then the file (Appendix A, Section 8).
- **W2 (sending).** Only a release or its slim form leaves a party, and only a release goes into a final proof. Leftover sets are first dropped or unlinked. The types NOTE (whose header shows $\mathsf{mk}$), KEC, OK, ACTS and open PART stay with the account's hosts and provers, as do padded objects of mode P. A SEG travels encrypted. The slim form is one canonical function of the release, though in the default profile a relay can still mark a copy by releasing it again.
- **W3 (refusing).** It uses column pads, under the hypotheses of Theorem RF of Appendix C. The probability that private data makes it refuse a true step is then at most about $`\varepsilon_{\mathsf{adm}}=2^{-136}`$ per release, or $2^{-135.2}$ with the challenge cap, beside that theorem's computational terms.
- **W4 (randomness).** Its seeds bind the parameters, the build of its program and everything that the step reads. The randomness of $\mathrm{Dec}$ stays private.
- **W5 (behavior).** Its reads, failures and timing do not depend on its secrets. For mode W, Theorem E4 of Appendix E (windows and sync) treats the reads, and the timing is sketched beside it. Mode C does not meet W5.
- **W6 (blinders).** No blinder $\theta$ goes into a plaintext, and $\theta_0$ and $\theta_F$ are fresh in each session.

**Problem P (privacy).** Suppose that honest wallets follow W1 to W6, and that none of their keys is revealed. Find a formal game, and an explicit list $\mathsf{Leak}$ of what the design reveals, such that no efficient attacker can tell apart two runs that agree on $\mathsf{Leak}$.

Appendix B of [the hash-node design](hash-node-design.md) has such a game for that design. For ours we have a candidate list, a route to a proof, and two examples which show that the list is too short. The candidate is this.

- *Each transaction's outline:* its size $n_1$, the fixed roles of its positions, $\mathsf{vbal}$, transparent data, mints, fee, expiry, anchor and lengths. Also whether Build succeeds, and when its result is released.
- *The kind of account,* where the deadline betrays it: through late renewals, or through the public expiry that transparent keys of another seed need.
- *Outputs to the attacker's addresses,* with position, value and memo.
- *Repeats:* values that appear twice, descriptors shared between versions, and which pairs change from one version to the next. These show that a session file survived, and which positions are spends.
- *Every released public part.* For co-payers this shows the layout, the counts, the degrees of the polynomials of tags and the sum of the honest values. They also learn that each payer can fund its share.
- *Helpers' views:* what provers see (Appendix A, Section 9), and the leaks in Theorem E4 of Appendix E (windows and sync).
- *The time spent on retrying column pads,* unless a fixed wait covers it (Appendix C).

The route is a sequence of hybrids. First make all seeded randomness true, and replace each release by $\mathrm{Sim}$, so that no proof needs a witness. The secret blinders then make the descriptors and pads uniform, which removes the values and accounts from them. The KEM makes $\mathsf{rcm}$ uniform in payments between honest wallets. Next $\mathsf{nk}$ makes each $\mathsf{mk}$ uniform, and last come the nullifiers and commitments. A wallet reads the chain only by trial decryption and by looking for its own nullifiers, so W1 and W5 should make its reactions depend on $\mathsf{Leak}$ alone.

Given $N$ notes and at most $q$ calls of $\mathrm{Rel}$ and guesses at nullifiers, the route is meant to reach the bound

```math
2\left(\mathrm{PRF}_{\mathsf{seed}}+q(2\varepsilon_H+\varepsilon_s+\varepsilon_{\mathsf{adm}})+\mathrm{PRF}(\mathrm F,\mathrm G,\mathrm{H2})+\mathrm{DK}+\mathrm{PRF}_H+qN/p\right).
```

The first term is for the seeded randomness, which uses SHA-256, HMAC and ChaCha20. The term $\mathrm{DK}$ is for the KEM. It is the advantage against condition DK2′ of [the cell design](cell-design.md), which covers all honest addresses and ciphertexts together beside a decryption oracle, plus the [decryption failures](../../conventions.md#decryption-failures) of DK1. For L34 and MK, the reductions there lose a factor that grows with the numbers of addresses or keys and of payments. The term $`\mathrm{PRF}_H`$ takes $H$ as a multi-key PRF under $\theta$, $\theta_0$, $\mathsf{nk}$, $\mathsf{mk}$, $\mathsf{rcm}$ and $\mathsf{bl}$. Each test of a foreign child by $\mathrm{Dec}$ adds $65/p$ to the bound, since Theorem P0 takes its comparisons as exact. Every assumption that is used after $\mathrm{Sim}$ must hold against an attacker who has its advice.

That makes the order matter. If the game lets the attacker have any block accepted, the route needs no soundness, but the attacker can then steer $n_1$ and the success of Build. If the game allows only valid histories, we must rule out the violations of Theorem T(a) *before* bringing in $\mathrm{Sim}$, since soundness fails once the advice is present. That adds the terms of Theorem T.

Here is why the candidate fails. The prover of a bundle's closing step sees all of its openings, and so the $\mathsf{mk}$ of every spend. Suppose that this payment is dropped, and that the wallet later spends one of the notes with proofs of its own. The prover computes $`\mathsf{nf}_j`$ from $\mathsf{mk}$, and recognizes the spend in any epoch. The list has the prover's view but not this link, and the hybrids wrongly treat that $\mathsf{mk}$ as secret. The second omission is simpler: co-payers are shown the openings of their common outputs $\mathsf{com}$ (Appendix A, Section 7).

Whether adding these two makes the list complete is open, and rule TK introduces more leaks (Appendix F (retries), Section 3). Also open is a game in which keys may be revealed.

#### 6. Bits

Four generic error terms cap what our arguments can deliver, assuming ideal hashes. For each one, [we find](../../code/systems/lattice-node-design/counts.py) the amount of work that pushes its error to 1.

| Source | Classical bits | Quantum bits |
|-|-|-|
| The fold's challenges | 134.6 | 67 |
| The sponge's capacity | 124.7 | Not estimated |
| Collisions of $H$ | 127 | 85 |
| The final proof, including 20 bits of grinding | 127.6 | 62 |

Row two is the $25Q^2/p$ term that [Chiesa and Orrù](https://eprint.iacr.org/2025/536) prove for $Q$ queries made to a duplex sponge. Their sponge overwrites its state, but ours adds to it, which makes the figure for ours an estimate. The bottom row comes from Corollary 12 of [the hiding lattice release](../zero-knowledge/hiding-lattice-release.md). The other quantum figures are the generic square and cube roots.

Theorem T guarantees less. Since it needs the depth to be bounded, the same script evaluates it in the ranked profile, with the Poseidon variant and residue evidence, where $D=2^{24.63}$. We assume clause X1 of Assumption X, with $\kappa(t)=t\cdot2^{-134.6}$ and $\tau=2^{14}$ and with time measured in permutations, and we set the terms for the lattice problems, for forgery and for $\mathrm{PRF}(\mathsf{seed})$ to 0. The time $t$ covers all honest work, and a row's bits mark the point at which its bound gets to 1/2.

| Bound | Classical bits | Its value at $t=0$ |
|-|-|-|
| Spend authority, Theorem T(a) | 107 | $2^{-68}$ |
| Supply integrity, Theorem T(b), with $2^{30}$ roots | 78 | $2^{-31}$ |
| The same, with $2^{40}$ roots | 68 | $2^{-21}$ |

From the 134.6 bits of one step, the depth takes about 25. Supply integrity loses the factor $N_A$ as well, which is about twice the number of the attacker's roots. Ranks that count single blocks, and not groups of eight, cost one bit of work in each row and two in the last column. The terms for the final proof, for $\mathrm{Dec}$ and for collisions change no entry, even if the sponge's term is charged at every step. [A second script](../../code/systems/lattice-node-design/margins.py) computes how far the entries depend on three of our choices.

*The terms set to 0* are taken at the reduction's time, which exceeds $t$ by $2^{40}$, $2^{70}$ and $2^{80}$ in the three rows. Model each advantage as time divided by a cost: the classical core-SVP cost, $2^{162}$ for the digest and $2^{252}$ for ML-DSA-87 (block sizes 556 and 863), or $2^{256}$ for a seed of 256 bits. Then they change no entry, even with $N_k=2^{40}$. Forgery also has the sponge's term, for reading $H_c$ as a random oracle. Charged once for all keys it changes no entry, but multiplied by that $N_k$ it would cut the first row to 104 bits.

*The extractor's time* counts in $\kappa$, which is why the last column is not zero. The value $\tau=2^{14}$ is the time of three or four honest steps. Even the 33 or 99 runs of Section 4 take $2^{17.2}$ or $2^{18.8}$ on an honest prover. A slower extractor, with $\tau=2^{27}$, gives the same bits, but raises that column to $2^{-55}$, $2^{-18}$ and $2^{-8}$. Nor can we expect list decoding of the final proof to fit in $2^{14}$. At the first level's agreement of 109,223, the [Guruswami–Sudan](https://doi.org/10.1109/18.782097) decoder needs multiplicity 79, and so $2^{30.6}$ linear conditions for each of 32 columns. But a walk decodes only once. If that takes time $\tau_0$, then $D\tau$ becomes $D\tau+\tau_0$ throughout Theorem T. Up to $\tau_0=2^{38.6}$ the last column loses at most a bit. At $2^{50}$ it reads $2^{-57}$, $2^{-20}$ and $2^{-10}$, and the bits are still the same.

*Honest work* counts in $t$, so no running chain has $t=0$. At [10.8 µs per permutation](../../code/systems/lattice-node-design/times/tables.out) and 100 transactions per second, proving, merging and lifting take $2^{46.5}$ a year. One year of that raises the first entry of the last column to $2^{-62}$, and the other two by about half a bit. Each relay adds $2^{43}$ a year, and each wallet that scans adds $2^{35}$. Mining counts too. The proofs never use a proof of work, but an attacker reads mined blocks, and their hashes enter $T_j$, so the miners' solutions are advice unless their work is in $t$. If miners together do the work of $2^{53}$ permutations per second, the second row reaches its 78 bits in about a year, and at $2^{43}$ the third reaches its 68. One way around this is to assume X beside an oracle for mining. For scale, $2^{30}$ roots are all the traffic of 25 days at 100 transactions per second, and $2^{40}$ that of 70 years.

The hiding error would add $4\varepsilon_H=2^{-128.6}$ to the bound of Problem P for each release, or $2^{-127.9}$ with the challenge cap. The terms for an ideal $H$ are much smaller. With one key, $`\mathrm{PRF}_H`$ provides 254 classical bits. For the nullifiers of $2^{40}$ notes it provides 214, since one guess at $\mathsf{mk}$ is tried against them all, and $qN/p$ comes to the same 214. For quantum attackers the two figures become 127 and 107.

Sections 2 and 3, Theorem P0 and Lemma Sim count no queries, so they read the same for quantum attackers. Theorem T and $`\varepsilon_{\mathsf{adm}}`$ are classical.

#### 7. Experiments and related work

[A test](../../code/systems/lattice-node-design/tests/simulator.out) runs the simulator on the prototype's fold, in the Poseidon variant and the default profile, with the advice replaced by a planted key. Across 1,000 tries, split evenly between a set of 5 roots and one of 8,191, 972 pass $\mathrm{Dec}$ and admission, while the remaining 28 miss the challenge cap. No blank proof fails a check other than FIN2 and the ranges of the challenges. Of 100 simulated releases of one payment none is refused, and they match 100 real releases on every one of the 2,937 constant words.

Assumption X requires extraction from an attacker who has a signing oracle. This notion is defined by [Fiore and Nitulescu](https://eprint.iacr.org/2016/112), who show that in the standard model no succinct argument has it for every signature scheme. Theorem T traces single paths through a tree of merges. [Brakerski, Farber Brodsky, Paneth and Solomon](https://eprint.iacr.org/2026/678) also obtain a reduction whose loss depends on the depth of the tree but not on its size, for languages that can be decided with a trapdoor. [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) (Theorem 5.2) show that recursion costs no factor for the size or depth of the tree, if the argument can prove calls to its own oracle and its extractor is deterministic and reads only the prover's queries. We have no such model for our fold. The extension in X1 depends on the algorithm that it extends, so Theorem T pays the factors $D$ and $N_A$. The ranks are taken from Theorems 40 and 46 of [the page on releasing and absorbing proofs](../recursion/release-then-absorb.md).

#### 8. Profiles N and N+

Epoch trees make the argument shorter. Appendix E (profile N), Section 3, gives the changes in full.

A path to two neighbors establishes directly that a value is absent (Lemmas G and RD there), so the argument no longer goes via "not recorded exactly once". The types PCL, TREE and PAIR are dropped, along with the aims on routed sets and the tags $\mathsf{st}$, $\mathsf{op}$ and $\mathsf{ec}$. After that, names are used only for inclusion, and Theorem D does without them.

In return, collisions under the tags $\mathsf{gap}$ and $\mathsf{fil}$ count as failures. So does a preimage under $`H_{\mathsf{cm}}`$ or $`H_{\mathsf{nf}}`$ of one of the tree's four sentinel values. That is because a NOTE now shows only that $\mathsf{cm}$ is in its epoch's tree, sentinels included, until the spend opens it as a commitment. The aim carries this opening down the path. For W3, the step Ext is a padded private step, which Lemma R2 of Appendix C covers.

In profile N+, a collision between a commitment and an empty leaf is counted too. Because N+ names its chunks by hash trees, history contains no lattice commitments, and the arguments about history no longer invoke their binding (Lemma 5 of the lattice merge proof).

### What Lean checks

The results of Sections 2 and 3 are proved in [Lean](../../lean/systems/lattice-node-design), to the extent that each statement indicates, for a model of the steps with residue evidence. The statements are deterministic. Each concerns a single run on a single chain in which every accepted root has a finite derivation. So extraction and termination are assumed, and privacy lies outside. Sections 4 to 6 have no Lean counterpart.

The hash is an arbitrary function, and signature verification is an arbitrary predicate. The hypotheses are these.

- *The field.* Integers below $2^{253}$ remain distinct, and the constant used for routing is a non-square. Both are true of $p$ and the constant 5 (`fp_cast`, `five_nonsquare`, together with `fieldP_prime`).
- *The hash.* No two calls that the run makes collide, within or across tags. This asks more than the list of tags in Section 1. The starting words of the hash chains are not outputs of their links, and empty leaves are neither names nor tree nodes.
- *Names.* A name fixes its polynomial, and is never a tree node.
- *Consensus.* Validators enforce the ranges, the expiry rule and the window's probes, and compute mints, names and anchors themselves. Each value that should be recorded is recorded once, in its own epoch, after the anchors that its transaction or an earlier one may use and before the epoch closes. Nothing else is recorded.
- *For spend authority.* Validators derive the sighash from the body, and no two bodies hashed during the run have the same sighash. The policy is built honestly over distinct keys, of which fewer than $t$ are leaked, and the signature step verifies against the key that opens the leaf. Any valid signature under a member's key that is not leaked was produced by that member's device, which recomputed the sighash, the message and the mask's descriptors.

The steps are idealized: polynomial identities are exact, a word that has passed a range check is handed over as an integer, and every object type is its own predicate. The circuit's checks on types, on unused header words and on unlinked slots are therefore necessary, yet absent from the model. A fused step is represented by its components, and an output or fee step by the fact that it checks. The model omits Id and Drop, the chunk two spends may share, the co-payers' floor, and the algebra and Keccak of the signature. Beyond the circuit, it also omits encodings, the remaining device rules, the rules specific to the transparent pool, upgrades and reorganizations. Its correspondence with [the steps](../../code/systems/lattice-node-design/node/steps_wallet.h) rests on reading the code. Separately from the model, `Arithmetic.lean` proves Lemma XR for the remainder, Lemma UH for $\mathbf w_1$ given (D1), and the identity for $\chi$ of Appendix D, and Lemma G of Appendix E.

At the design's parameters, the hypotheses are satisfied simultaneously. The theorem `pasta_instance` works over $\mathbb F_p$ with $E=4{,}096$ and $G=128$, using for its hash a table of the calls the run makes. In that instance, three notes are minted, the norm identities divide an epoch into two buckets, and Alice's payment is accepted. That payment spends an old note and a new one from a 2-of-3 account in which one key is leaked. In this run the conclusion of Theorem A holds for the screen that the honest device signed and for no other (`saw_iff`), and the values of cases (a) and (b) do appear (`published`).

Because a model in which steps refused too much would satisfy the same theorems, a second run, `long_run`, exercises all but three of the remaining rules. Beginning at the genesis words, it routes two chunks to depth 2, joins trees both with a sibling and without one, and syncs notes across several epochs. Two co-payers close their parts over a pair pad, and the run lifts, cuts and merges the stamp. Two converses hold in general: each anchor lifts to every later anchor (`Chain.lifts`), and an honest split passes its check (`SideOf.split`).

Two examples show that a hypothesis is needed. When the sighash is not bound to the body, two accepted ledgers carry the same sighash and pay different payees, although the keys that are not leaked signed at most one message (`m_is_free`). A value recorded twice can disappear from both sides of a split (`Repeat.neither`), and so pass as absent (`sqf_needed`).

## Appendix C. The lattice instance, column pads and ranks

This appendix looks inside the fold. It gives the lattice problems on which the commitments rest, the pads that keep a refusal from leaking, and the prototype of the ranked profile.

### Lattice instance

#### 0. Result

The verifier accepts a fold $z$ only if $\Vert z\Vert\le b_z$. The soundness proof turns two different openings of one commitment into a vector in the kernel of $A$, whose norm is at most a multiple of $b_z$. We call that bound the *radius*. The smaller the radius, the harder the Module-SIS problem that we assume.

Our design has radius $2^{30.39}$, and the core-SVP estimate puts its block size at 779. The *capped setting* brings in the challenge cap, restricting each folding challenge to $\Vert c_j\Vert^2\le170$, while the mean is 128 and the maximum 256. A sharper argument, which covers one interactive step and allows only narrower openings (Section 1), brings its radius to $2^{28.66}$ and its block size to 912. For one interactive step, we can also sketch in that setting a reduction from a published Ring-LWE instance. Together, the column pads and the cap make proving the reference payment about 5% slower.

Soundness rests equally on the digest that shortens each commitment. That is a published Ring-SIS instance, whose authors estimate block size 556, the lower of our two.

#### 1. The commitment key

The key $A$ has rank 4 over $\mathbb F[X]/(X^{64}+1)$, and commits to $2^{17}$ integers. The plain argument gives radius $`660\,b_z`$, by taking each challenge at its worst complex embedding. Parts (a) and (b) of Lemma 45 in [the page on releasing and absorbing proofs](../recursion/release-then-absorb.md) *average* over the embeddings instead. They allow only openings whose difference of challenges has small Euclidean norm, their constant is computed numerically, and their reduction solves one exact shortest vector problem in dimension 64. Column pads help by allowing a smaller $b_z$.

| Fold and argument | Radius | Block size | After a modulus switch |
|-|-|-|-|
| No pads | $`660\,b_z=2^{30.61}`$ | 764 | 560 |
| Pads (our design) | $`660\,b_z=2^{30.39}`$ | 779 | 570 |
| No pads, with averaging | $`244.6\,b_z=2^{29.18}`$ | 869 | 630 |
| Pads, with averaging | $`244.6\,b_z=2^{28.96}`$ | 887 | 642 |
| Capped setting, with averaging | $`199.3\,b_z=2^{28.66}`$ | 912 | 659 |

The third column is [our estimate](../../code/systems/lattice-node-design/bounds.py), to be set against 638 for ML-DSA-65 and 909 for ML-DSA-87. Rank 3 would give 515 to 618, so 4 is the least rank that reaches the first of these.

The estimate extrapolates the core-SVP formula to a 255-bit modulus. By Lemma M+, a solver for our problem gives a solver for one with an ordinary 50-bit modulus, at about a sixteenth of the advantage. The last column is the estimate for that problem. It is lower because the reduction gives up 3.42 bits of radius, so it is what a lossy reduction guarantees, and not the cost of an attack on our key. Neither column counts the losses of extraction, which grow with each level of recursion.

**Reducing to a published instance.** Since we chose the parameters ourselves, one may ask whether the key could instead be based on an instance proposed by others. Lemma 45 gives two such routes, the second as a sketch, for a fold with $b_z^2=1.156\cdot2^{42}$. [Our evaluation](../../code/recursion/release-then-absorb/dual_route.py) of both is for the capped setting, whose smaller $b_z$ allows a wider margin. The *loss* of a route is the number of prover runs multiplied by the factor on the advantage, in expected time.

The first route switches the modulus at rank 21, by a variant of Lemma M+ whose rounding we test but do not prove, and arrives at a Module-SIS instance from Table 7 of [Wang's CauchyFold](https://eprint.iacr.org/2026/2011), with a margin of 0.116 bit of radius. Its extractor needs 35 runs of the prover and relies on an exhaustive search for short elements of the ring, and its loss is $2^{10.7}$.

The second reaches the decision Ring-LWE instance in Table B.2 of [Jeudy and Sanders](https://eprint.iacr.org/2025/1225), for which they estimate block size 581. It has degree 2,048 and modulus 55473438037, with secrets uniform on $`\{-1,0,1\}`$ and errors uniform on $`\{-5,\ldots,5\}`$. We assume it hard with $2^{11}$ ring samples. Their own proof needs far more, and they chose the error bound with the [Arora–Ge](https://doi.org/10.1007/978-3-642-22006-7_34) algorithm in mind.

- *The extractor* programs the key, and collects 128 accepted answers for each column, by part (b) of Lemma (reference run) of [the lattice merge proof](../recursion/lattice-proof-node.md). That takes 3,941 runs. Its error is $2^{-134.6}$, plus the terms for the digest.
- The loss is roughly $2^{18}$, and the reduction additionally solves 32 exact closest vector problems in dimension 64.
- *The margin* is 0.128 bit of radius, when the modulus is switched by rounding to the lattice $E_8$. So the reduction fails if $b_z$ grows by 9.3%, and neither the pads nor the cap would be enough alone. Any second fold under this key needs the same cap and the same $b_z$.
- *The openings* in the relation must be exact or *ruled*, a short kind that Lemma 45(d) gets from collinear answers. Without that restriction the route misses by 1.38 bits.

To pass from expected to strict time, suppose that strict time $t$ solves the published instance with advantage at most $t/W$. Let a route make $r$ runs of a prover of time $T$ and divide the advantage by $f$. Stopping it at time $t$ forfeits at most $rT/t$, so the term for the key is at most $ft/W+rT/t$, which is $2\sqrt{\text{loss}\cdot T/W}$ at the best $t$. In the second route, with loss $2^{18}$ and $W=2^{0.292\cdot581}$, this term [reaches](../../code/systems/lattice-node-design/margins.py) 1/2 near $T=2^{148}$, and is $2^{-43}$ at $T=2^{64}$. This ignores the time of the closest vector problems.

Both routes are for one interactive step. Each further level multiplies the runs in every term. In the second route the factor is 3,941, so that the two levels of a release already lose about $2^{30}$. Fiat–Shamir multiplies both the error and the runs by the number of queries. To use either route under Assumption X, we would have to assume that extraction returns narrower openings. The first route needs those that averaging allows, as do the last three rows of the table, and the second needs ruled ones.

#### 2. The digest

A second SIS map shortens a commitment before it is hashed, both for names and for the fold's challenges (Appendix A, Section 4). It takes the commitment's 65,536 bits as 2,048 polynomials of degree below 32. By Lemma Z, a collision solves Ring-SIS at degree 32 and modulus $q_0=2^{64}-59$, with infinity norm 1. This is the instance in the second row of Table 6 of [Dao et al.](https://eprint.iacr.org/2026/1983), from whom we take its size. They estimate block size 556, or $2^{162}$ classical and $2^{147}$ quantum operations at core-SVP rates, against 779 for our commitment key, 638 for ML-DSA-65 and 423 for ML-DSA-44. Their figure comes from their own estimator for the infinity norm, and our 779 from a formula for the Euclidean norm, so the two are not strictly alike. Neither uses the structure of the ring.

#### 3. Measured cost

The figures below measure the Poseidon variant. This convention holds both here and in Appendices D and E: each time is the [median on a single core](../../code/systems/lattice-node-design/times/tables.out) of the machine that Appendix H, Section 3 describes. Entries vary by about 10% from run to run, so small differences between builds lie within the noise.

| Time in ms | No pads or cap | Capped setting |
|-|-|-|
| Reference payment with its slim form, from new notes | 194 | 204 |
| The same, from old notes | 210 | 232 |
| A payment of two cells, from old notes, without its slim form | 283 | 328 |
| A segment's first step, over two epochs | 47 | 59 |
| Checking and merging a proof | 77 | 81 |
| Final proof | 353 | 353 |

The pads account for almost all of the extra time (Appendix C (column pads), Section 4). Sizes are unchanged: 286 kB for the slim form and 84 kB for the final proof.

#### 4. The cost of a name

A step that reads a recorded chunk must link it to the chain, within its 52 permutations. Hashing the chunk's commitment directly would need 64. Hashing its digest uses 3, and for this reason a commitment is shortened before it is hashed.

Another option is to do without a commitment and place the chunk's values in a hash tree. A path of depth 6 needs 6 permutations and no column. For a full chunk, [the tree requires](../../code/systems/lattice-node-design/models/chunk_costs_times.out) 3.6 µs for each value, or 1.5 µs when each level is hashed as one batch, compared with 1.9 µs for recording the chunk by name. A wallet spends 13 or 5.6 ms on the tree and 2.6 ms on multiplying out the polynomial. Time therefore does not decide between the two: the benefit of the name is fewer permutations inside the step. Profile N+ uses such trees at depth 5. In profile N, whose steps are sized for trees of depth up to 14 or 18, proving absence in an epoch tree takes 16 or 20 permutations for each read: the path, the leaf and the tick.

### Column pads

#### 0. Result

The blinding step draws its challenges once, and its fold $z=\sum_jc_js_j$ must come out short. Whether it will depends on more than the norms of the columns $s_j$. Each row of a column is a polynomial modulo $X^{64}+1$, and its values at the 32 pairs of complex roots are its *frequencies*. A challenge multiplies each frequency by one random number. If the columns' energy is spread over many frequencies and directions, $\Vert z\Vert^2$ is a sum of many small terms, and stays near its mean. If it is concentrated, one unlucky number makes $z$ long. So the step measures the concentration first, and without pads it refuses inputs that have too much.

**An attack on our unpadded fold.** In the version without pads, the blinding step holds each owner's entries to that owner's own caps, and the step's own entries must satisfy $l\le1.5$, with $l$ the eigenvalue of Section 1 ([the lattice merge proof](../recursion/lattice-proof-node.md), Part 4). In a joint payment, the step Part hashes the other payers' descriptors, taking them to be arbitrary words. In the first round of that hash each one goes into an S-box, and the step commits to what comes out. A co-payer with no intention of paying can choose outputs whose bytes all peak at the same frequency, then invert the S-box to recover its descriptors directly, without any search. [In our prototype](../../code/systems/lattice-node-design/tests/steering.out), such words lift the mean of $l$ from 1.07 to 1.22, 1.39 and 1.72 when there are 8, 12 and 20 of them. The test fails in all 18 runs with 20 such words, and in none with ordinary words. Redrawing the blinders and the randomness does not help.

Another option for the co-payer is to scale its words until they sit on the edge of the cap. Some two thirds of the runs were then refused, and it is the wallet's own entries that decide which ones. That makes the refusal a bit that depends on the witness, and Theorem H″ is silent about it.

**The repair.** Fourth moments are enough to control the concentration, so a little randomness goes a long way. Before committing to a long list of words, we add to it a random cubic polynomial in the position, modulo $p$. Any four words of the list are then uniform and independent, whatever the list held. Up to fourth moments the padded list looks like noise, and it is nearly orthogonal to every other column. So the test passes at least half of the time. If it fails, the prover just draws new pads, which is harmless because no challenge has been drawn yet.

The construction, Lemma Wh and the test are those of [the lattice merge proof](../recursion/lattice-proof-node.md), whose *full padding* also pads the sets. Our sets are public, unlinked or small, so we can leave them as they are. Names, the capacity of a set, the 52 permutations and the sizes of the slim form and the final proof are then unchanged. The bound on the fold even improves, to

```math
b_z^2=2^{42}-1+2^{37}\approx1.031\cdot2^{42},
```

against $1.406\cdot2^{42}$ without pads and $1.156\cdot2^{42}$ with full padding.

Over 320 tries, the blinding step fails to find a pad with probability no more than $2^{-423}$, for any hash (Lemma R1). A private step preceding it fails with probability at most $2^{-380}$ in a model that treats the hash and the commitments as random (Lemma R2). Both lemmas are for a true step whose children pass the test Adm, and Lemma R2 also needs empty slots to be zero. Both need secret pads, a model of rounding and limits on the sets. A wallet meets those limits by testing what it receives, the stretches that it makes and its own set (Theorem RF).

A fold that passes the test can still come out too long, with probability up to about $2^{-140}$ per run, or $2^{-136}$ per release. That too depends on private data, so $2^{-136}$ is the figure that counts. Apart from such rare events, a refusal depends only on what the wallet has received, has read from the chain or is releasing, and on whether the step is true. This is Theorem RF, which covers the Poseidon variant with at most 16 co-payers. It assumes those tests, secret pads, the models above and the hypotheses of Theorem H″.

#### 1. Construction

A column has $N=2^{17}$ entries, in 2,048 rows of 64. Of a step's 31 columns, 24 hold bytes.

- Each child brings five. Two, D0 and D1, are the low and high bytes of its $z$. The other three, G1a, G1b and G3, are its *stage columns*, which hold its committed messages.
- Eight hold the step's own wires.
- Six hold the three sets, $S_1$ and $S_2$ of the children and $S_3$ of the output.

A word takes 32 bytes, so a column of words holds two *lanes* of 2,048 words each. The circuit reads 28 lanes: 16 of its own, and 12 inherited in the children's stage columns.

**Measuring concentration.** Take a *block* of $k$ byte columns. Let $\mathbf X_w$ be the $2{,}048\times k$ matrix of their rows' values at frequency $w$, and let $`G_w=\mathbf X_w^*\mathbf X_w`$. Our unit is $u=5461N$, about the squared norm of a column of uniform bytes. Put

```math
t=\operatorname{mean}_w\frac{\operatorname{tr}G_w}u,\qquad f=\operatorname{mean}_w\frac{\operatorname{tr}G_w^2}{u^2},\qquad l=\max_w\frac{\Vert G_w\Vert}u.
```

So $t$ is the block's total energy, $l$ is the most that lies in one direction at one frequency, and $f$ governs the variance of $\Vert z\Vert^2$. Uniform bytes give about $(t,f,l)=(k,k,1)$. One column with the same energy as uniform bytes, all at a single frequency, would give $(1,32,32)$. A block is *within* a triple if it meets all three bounds. When blocks are put side by side, $t$, $\sqrt f$ and $l$ at most add. Lemma S turns the three numbers into a tail bound on $\Vert z\Vert$.

**The pads.** A lane $(e_i)$ is committed as the bytes of

```math
e_i+\sum_{m<4}a_m\binom im.
```

The 112 coefficients, four for each lane, go into the step's first message. The verifier uses a lane only through the value of its multilinear extension at a point $r$. So it removes the pad by subtracting $\sum_ma_m\Theta_m(r)$, where $\Theta_m$ is the multilinear extension of $i\mapsto\binom im$.

A step chooses the pads of its own lanes freely. It must not be free to choose those of an inherited lane, or it could read a child's messages differently from the child. So four words of each inherited lane are constrained to be 0 once the pad is off, which costs 24 constraints per child. As elsewhere in a child's verifier, the constants are multiplied by the flag that says whether the child is present.

**The tests.** There are four, and Section 3 gives their arithmetic.

| Test | Applies to | Passes if |
|-|-|-|
| Adm | An object's five columns, whenever it is parsed | They are within (4.2, 5.0, 1.84) |
| SI | A public set of more than 63 words, on receipt | Its two columns are within (2.05, 2.2, 1.8) |
| CI | A named column, that is, a chunk or a bucket | $l\le6$ |
| The joint test | All 24 byte columns of a blinding step, as one block | Lemma S bounds the probability of $\Vert z\Vert>b_z$ by $2^{-140}$ |

Adm and SI make up the admission test of Appendix A, Section 1. Adm replaces the separate caps of the fold without pads, and looks at neither the object's set nor the slot that it will fill. CI uses only integers and takes about 0.1 ms, and a column of at most 255 words always passes it. Validators halve a chunk that fails (rule K5), and evidence builders split such a bucket. Since a recorded chunk stays an input forever, rule K8 fixes this test. A wallet in mode W runs it on *all* the buckets of a file, so that its verdict does not show which ones it needs, and a sync service must test its buckets too.

**Retries.** A step makes up to 320 padded tries.

- The blinding step redraws the pads of its own lanes until the joint test passes.
- A step in mode P also redraws the pads of its stage columns, and a column $y$ of uniform bytes that it adds to the fold. A try folds once, under the first nonce whose challenges are usable. It succeeds if the fold is in range, the output passes Adm, and no commitment or sponge output has a word of $2^{254}$ or more.
- The masking step and the identity step of the slim form never pad, and the slim form takes no padded child. Padded objects are accepted only on links inside an account. So no object on the network, and no final proof, holds a pad word.

The other steps pad from their first try. The exceptions are Id, Lift, Merge, Unmerge and the steps on stretches and of the evidence builder, when they run in mode P over unpadded children of type STAMP, STRETCH, PCL or TREE. These first try without pads.

The pads come from ChaCha20, with separate streams for each run and try. Its seed is HMAC-SHA256, under the prover's secret *pad key*, of a hash of its tape or witness, everything that the step reads, its build and its constants. The prover computes commitments in floating point, and one that fails its exact check is redone before anything is refused.

**Shapes of the blinding step.** Because the sets have no pads, the blinding step takes only two shapes of input.

- *Shape (a), small sets.* The three sets have at most 128 nonzero words in all, and $S_3$ has at most 63. An unlinked set counts as one word.
- *Shape (b), one set passed through.* There is no second child and no free column, and $S_1=S_3$ passes SI.

Any other step runs in mode P, and its output is then released through the identity step.

#### 2. Soundness

Pads cost nothing in soundness. Removing a pad is a linear map whose coefficients are fixed in the first round, and $\Theta_m$ is multilinear, so no degree in the sumchecks changes. If a child is present, the four constrained words give an invertible $4\times4$ system in the $a_m$. The pad is therefore a function of the committed entries, and the child and its parent read the same lane. The theorem of Appendix G (slim form), Section 3, which covers one interactive step under its Condition (T) and its hypothesis on ideals, is proved for the fold with pads, at radius $`660\,b_z`$. The final proof reads an object of mode B, whose pads are zero.

#### 3. Refusals

Lemma Wh bounds the fourth moments of a padded block, and of its products with any fixed columns. It is proved for words whose digits are independent and uniform. Ours differ slightly from that, and the next lemma lets us pay for the difference.

**Lemma Pt (perturbation).** Let $\mathbf X=\mathbf X'+\Delta$. Suppose that $\Vert\Delta_w\Vert_F/\sqrt u$ is at most $d$ at every $w$, and has root mean square at most $a$. Then from $\mathbf X'$ to $\mathbf X$, the value $t^{1/2}$ moves by at most $a$, $f^{1/4}$ by at most $(ad)^{1/2}$, and $l^{1/2}$ by at most $d$.

*Proof.* Use the triangle inequality in the Schatten norms 2, 4 and $\infty$, and then Minkowski's inequality over $w$. The mean of $\Vert\Delta_w\Vert_F^4/u^2$ is at most $a^2d^2$. ∎

We use it twice.

- (i) A uniform word is below $2^{254}$ with overwhelming probability. Its centered digits are then 31 uniform bytes and a top digit, which is 6 uniform bits plus a carry of 0 or 1. In $m$ columns, the carries are a perturbation with $d^2=4m/(64\cdot5461)$.
- (ii) In mode P, write $z=z'+y$, where $y$ is the uniform column. Then $\mathrm{D1}=z'/256+(y-\mathrm{D0})/256$, and the second term is a perturbation with $d\approx0.108$ and $a\approx0.0135$.

[A short script](../../code/systems/lattice-node-design/bounds.py) computes the numerical bounds in the next two proofs. Both lemmas also need the floating-point tests to be accurate, which is Assumption FP at the end of this section.

**Lemma R1 (the blinding step finds a pad).** Assume FP, and let the pads be uniform. Take any hash, any valid children, however crafted, and any true step other than Kec, with its witness, of shape (a) or (b). Then a padded try passes the joint test with probability at least 0.6, so a run finds no pad with probability at most $`0.4^{320}<2^{-423}`$.

Hence, under hypotheses (c″), (s) and (t), and for the same keys $A$, Theorem H″ holds for such steps without its hypothesis that the step is admissible. Its bound grows by $16\cdot2^{-423}$, and $\mathcal S(\mathsf{pub})$ now also runs Adm on its output. Pads that are expanded from a secret key or tape add a PRF term.

*Proof.* Valid children pass Adm. A word has squared norm at most $32\cdot128^2$, and one frequency can hold at most 32 times the mean. So each nonzero word adds at most 0.02344 to $l$, and the sets of shape (a) are within about (0.094, 0.28, 3.0). In shape (b) there is only one child, and the two copies of its set are within (4.1, 8.8, 3.6). Adding these up bounds the 16 columns that the pads do not touch.

Now apply Lemma Wh and Markov's inequality. We allow failure probability 0.09 for the eight padded columns, and 0.31 for their products with the other 16, and we add the carries by (i). The bound of Lemma S on $\Vert z\Vert^2$ is then at most $1.005\cdot2^{42}$ in shape (a), and $0.945\cdot2^{42}$ in shape (b). These figures include the margins for rounding, so the test passes by Lemma FM(d) below.

For the second part, the pads are drawn before the masks and the challenges. They sit in masked rows of G1b, away from the 146 masking values that the hiding proof uses, so that proof can treat them as input. After a pass, the fold *overflows* $b_z$ with probability about $2^{-140}$, by Lemma FM(c), as that proof requires. Its other terms only fall with $b_z$, and we keep the rejection constant $M=e^{0.281}$ of full padding. ∎

A private step in mode P has a further duty. Its *output* must pass Adm, since it will be a child. That output depends on the challenges, so here we model the hash as random. A try also fails if a commitment has a word of $2^{254}$ or more. A uniform word is almost never that large, but our pads have too little entropy to make a commitment uniform. So, as in the lattice merge proof, we assume that its words behave as uniform ones.

**Lemma R2 (a private step succeeds).** Assume FP, let $H$ be random and the pads uniform, and treat each word of a hashed commitment as uniform. Take any true step whose children pass Adm, and whose empty slots are zero. Suppose that, summed over the set columns, $l$ is at most 13.2 and $t$ is at most 6.6, where one set that passes SI may count as a single block. Then a padded try in mode P succeeds at its first nonce with probability at least 0.561. So all tries fail with probability at most $`0.439^{320}<2^{-380}`$, apart from the event that a try's first digest has been hashed before.

That event needs an SIS solution or a guessed pad. Pads expanded from the pad key add a PRF term. Against a peer who can compute the pads, such as a co-signer's host that shares the key, the bound is multiplied by the number of hash queries.

*Proof.* A fresh digest makes all the challenges independent of the pads and of $y$. Let $z'$ be the fold without $y$. The try succeeds if the following all hold.

| Event | Fails with probability at most | By |
|-|-|-|
| The step's own eight columns are within (7.92, 8.34, 2.00) | 0.04 | Lemma Wh |
| $\Vert z'\Vert^2\le0.702\cdot2^{42}$, and the column $z'/256$ has $l\le0.501$ | 0.04 | Lemma S, for the whole fold and at each frequency |
| Every entry of $z'$ has size at most 32,512, so that $z$ fits in two bytes | 0.108 | A subgaussian tail for each entry |
| No word reaches $2^{254}$, and every challenge has valid digits | $2^{-26}$ | The hypotheses on $H$ and on commitments |
| The output is within (4.10, 4.78, 1.75), and so passes Adm | 0.25 | Lemmas Wh and Pt |

In the third row, an entry of $z'$ is a sum of challenge coefficients, each with $\mathbb Ee^{sc}\le e^{s^2}$, times the entries of one row of the 31 columns. The 16 padded words of that row lie in different lanes, so they are independent and uniform, and we average over them. The resulting Chernoff bound is convex in the squared norm of the row across the 16 fixed byte columns. The total of these norms is bounded, so in the worst case each row is either full or empty.

For the last row, fix $z'$. The step's own stage columns belong to its output and are not among the 31 that it folds, so $z'$ is independent of their pads and of $y$. Any four rows of the padded stage columns and of D0 are therefore uniform and independent, whatever the messages are. Apply Lemma Wh to these columns, with $z'/256$ as the fixed block, and then (i) and (ii). The probabilities sum to $`0.438+2^{-26}<0.439`$. ∎

With the challenge cap, a try loses a further 0.025, and the bound becomes $2^{-354}$.

It remains to see that a wallet's steps meet the hypotheses on sets. That is not automatic, since others choose some of the sets. So we need three *receipt tests*: buckets must pass CI, a stretch must pass SI even if the wallet made it, and the degrees of a received PART's two polynomials must add up to its number of pair pads. Of these, the prototype has only mode W's test on buckets.

**Theorem RF (what a refusal reveals).** Take the Poseidon variant with the receipt tests, secret pad keys, and at most 16 co-payers. Assume FP and the hypotheses of Theorem H″. For the private steps, let $H$ be random, and treat each word of a hashed commitment as uniform. Consider any step that a wallet, its prover or a co-payer runs in syncing, or in proving one version. Set aside a probability of $2^{-380}$ per run of a step ($2^{-354}$ with the challenge cap), the PRF and digest terms of Lemmas R1 and R2, and the aborts that Theorem H″ counts, which are an overflow at about $2^{-140}$ per run and a challenge $\tau=0$. Then a refusal depends only on:

1. the bytes of objects that the party has received or released, and of any stretch that it has made from the chain, through $\mathrm{Dec}$, Adm, SI, CI and the test on a PART's degrees;
2. whether the step is true; or
3. the public part of the release. This decides SI for the party's own set, if it has more than 63 words. It also fixes the probability that the masking step runs out of restarts, or that the release has no slim form.

For SI on the party's own set we again take $H$ as random, so that the set's roots, which are hashes with private entropy, cannot be shaped. A wallet can keep its own stretches out of item 1 by taking only every fourth anchor as a member, since over $G$ blocks that stays under 63 words.

*Proof.* Lemma R1 covers the blinding step. Whether a step is itself the blinding step, or runs in mode P and is released through Id, depends only on the kind of step and the sizes of its sets. Both routes release the same distribution, and differ only in time. For the steps in mode P we check the hypothesis of Lemma R2.

| Steps | Their sets | Rough bound on the sum of $l$ |
|-|-|-|
| Act1, Act2, Seg, Old, NoteInit | Up to two named columns under CI. The children's sets are unlinked | 12 |
| ActOut, Bind, Drop; Ext and Seg in profile N | None | 0 |
| Sig, Join, Flush, Merge, Unmerge, Part, PMerge, PClose | At most 512 words, for one version with at most 241 roots and 16 co-payers | 12 |
| StretchExt, StretchJoin | At most 300 words, for a lift over at most $G$ blocks | 7 |
| Lift | Twice 242 words, and a stretch under SI | 13.15 |
| Unanchor | One set, under SI or with at most 242 words | 6 |

In profile N+ no step reads a named column. In every case $t$ sums to less than 6.6. ∎

The overflow is much the largest of the statistical terms. Over 16 runs it gives $`\varepsilon_{\mathsf{adm}}\approx2^{-136}`$ per release, the value that our privacy bounds use. With the challenge cap there are 27 runs, which give $2^{-135.2}$. The PRF and digest terms are computational, and come on top of $`\varepsilon_{\mathsf{adm}}`$.

If the masking step runs out of restarts, or a release has no slim form, the wallet releases the *same* private inputs again, with a counter in the tape. In the default profile it may instead *coat* a release that has no slim form, by releasing it once more through Id. That is possible because any valid object whose set passes SI has shape (b) under Id.

**A retry still adds time.** How likely a second try is depends on secrets. The prototype's [end-to-end runs](../../code/systems/lattice-node-design/end_to_end.out) never call for one, yet we prove nothing stronger than a probability of at most 0.439, or 0.464 with the challenge cap. [The short script](../../code/systems/lattice-node-design/bounds.py) computes $r(n)$, the number of spare tries that a fixed wait over $n$ padded steps must allow for if retries are to stay hidden except with probability $2^{-136}$.

| $n$ | 3 | 7 | 18 | 40 | 130 | 400 |
|-|-|-|-|-|-|-|
| $r(n)$ | 124 | 138 | 168 | 216 | 365 | 711 |
| With the challenge cap | 133 | 148 | 181 | 233 | 395 | 774 |

A short wait is nearly all reserve, and a very long one tends to 1.78 tries per step, or 1.87 with the cap. This applies to the waits of Appendix A, Sections 8 and 9, which must also cover the prover's slow paths: wide entries in the masking step, the integer form of Adm, and commitments that are redone. Appendix F (retries), Section 4, works out how far the specified delay goes.

**What the theorem leaves out.**

- Item 3's probabilities lack a proved bound. Across [1,600 honest releases](../../code/systems/lattice-node-design/refusals.out), no refusal occurred. The script estimates the SI case by modeling the entries of a full set as independent Gaussians whose variance matches that of a uniform word's digits. Under that model $t$ is a chi-square sum of mean 1.953, exceeding its cap of 2.05 with probability $2^{-226}$, while the caps on $f$ and $l$ are a good deal more distant.
- In the ranked profile a coat cannot rescue a release that has no slim form, since it raises the rank past the one that the receiver expects. The same problem meets a public STRETCH or TREE whose unpadded first try fails. Only liveness is at stake, and the remedy would be to prove a padded step one rank lower and release that.
- Aggregators, evidence builders and whoever joins more than 16 co-payers fall outside Lemma R2, but they work on public data. An aggregator that is stuck can cut a version. A co-payer's own part is covered for all 91 payers that a session allows (Appendix A, Section 7), since its two polynomials then have at most 92 words, and the three sets of a step stay under the table's 512.
- To get Lemma R2 for every hash, we would have to release each private step.
- The Keccak steps of the standard variant keep small witnesses in an empty slot's $z$. In sketch, entries of size up to 12 meet the caps, and an honest carry is at most 6, since Kc2 of Appendix D gives $4k\le24$ and Kc1 gives less.
- The prover aborts if a redone commitment also loses its rounding margin.

**The tests in floating point.** For speed the tests run in floating point, but two hosts must never disagree about whether an object is valid. So Adm and SI are defined by an integer test, and floating point is only a shortcut for clear cases. Validating a block runs neither test, so no floating-point test decides consensus. Let $T=tu$ be the sum of a block's squared entries.

*The floating-point values.* The value $t$ is exact. From computed matrices $\tilde G_w$, and a cap $\kappa$ on $l$, we take

```math
\hat f=1.0002\operatorname{mean}_w\frac{\operatorname{tr}\tilde G_w^2}{u^2},\qquad\hat l=1.0001\max\left(0.9998\,\kappa,\ \max_w\frac{\min\left(g_w,(\operatorname{tr}\tilde G_w^{256})^{1/256}\right)}u\right),
```

where $g_w$ is the largest absolute row sum of $\tilde G_w$.

*The integer test,* for at most five columns and caps $(k_0,k_1,k_2)$. Compute the integer correlations $r_s$ of each pair of columns. By Parseval's identity, they decide $t\le k_0$ and $f\le k_1$ exactly. At each odd $`w<64`$, round $G_w$ with the cosine table $\mathsf{cs}$ of test CI (Appendix A, Section 4). An entry above the diagonal has real part $\lfloor\sum_sr_s\mathsf{cs}[ws]/2^{30}\rfloor$ and imaginary part $\lfloor\sum_sr_s\mathsf{cs}[ws-32]/2^{30}\rfloor$. The diagonal takes the real part alone, and the entries below it are conjugates. Run Gaussian elimination on $\lfloor k_2u\rfloor I$ minus this matrix, with truncated quotients. The test fails at a pivot that is not positive, or at a negative $2\times2$ minor through the pivot.

*The shortcut.* Adm and SI accept at once if $(t,\hat f,\hat l)$ is within 0.999 times the caps, at $\kappa=0.999k_2$. Otherwise they run the integer test.

*The joint test* has $k=24$ and $\kappa=4$. Put $F=\sqrt{64f}+0.1$, $L=l+0.07$ and $x=140\ln2$, where the small constants here and below allow for the columns that do not hold bytes. With $\psi(v)=(-\ln(1-v)-v)/(2v^2)$, the bound of Lemmas S and S6 on $\Vert z\Vert$ is

```math
Z(t,F,L;a)=\sqrt{2u\left(64t+0.14+\frac{x+4a^2F^2\psi(2aL)}a\right)}+6\sqrt N.
```

Let $\hat F$ and $\hat L$ be the values at $\hat f$ and $\hat l$. The test passes if $Z(t,\hat F,\hat L;a)\le b_z$ for some $a=i/(400\hat L)$ with $`0<i<200`$.

**Assumption FP (arithmetic).**

- (i) A row's value at a frequency is computed in double precision, with error at most $2^{-42}$ times the row's norm.
- (ii) $\tilde G_w$ is Hermitian. Each real product of these values enters its entry through at most 40 roundings of relative error $2^{-24}$, up to an absolute error of $2^{-100}$ per entry, which is 0 if $T=0$.
- (iii) The later steps, in double precision, have relative error at most $2^{-30}$ in $\hat f$, $\hat l$ and $Z$, and in the thresholds with which these and $t$ are compared.

We count 38 roundings in the prototype's order of summation.

**Lemma FM (margins).** Assume FP.

- (a) $f\le\hat f\le1.0003f$, and $`l\le\hat l\le\max(\kappa,1.0127\,l)`$.
- (b) Take the caps of Adm, SI or CI, with $t$ and $f$ within theirs. (CI caps only $l$, and one column has $T\le2^{31}$.) The integer test passes if $l\le k_2-2\cdot10^{-6}$, and fails if $l\ge k_2+2\cdot10^{-6}$. So the shortcut accepts only what the integer test accepts, and all hosts agree on Adm and SI.
- (c) Suppose that the joint test passes, and that the challenges are uniform and independent of the columns. Then the fold overflows with probability at most $2^{-140}(1+2^{-19})$, beside the Gaussian tails of Lemma S6.
- (d) Suppose that $`t\le t^*`$, $`F\le F^*`$ and $`\max(4,1.0127\,l)+0.07\le L^*`$, and that $`Z(t^*,F^*,L^*;a^*)^2\le1.005\cdot2^{42}`$ for some $`a^*<1/(2L^*)`$. Then the joint test passes.

*Proof.* (a) Let $T\ge1$. Since $T$ is the mean of $\operatorname{tr}G_w$, we have $lu\ge T/k$ and $fu^2\ge T^2/k$. By (i), the computed values $`\mathbf X'_w`$ satisfy $`\Vert\mathbf X'_w-\mathbf X_w\Vert_F\le2^{-42}\sqrt T`$. So by Lemma Pt, $l^{1/2}$ and $f^{1/4}$ move by a factor within $1\pm2^{-39}$.

Let $G'$ be the exact Gram matrix of $`\mathbf X'_w`$, and let $\gamma=40\cdot2^{-24}/(1-40\cdot2^{-24})$. Complex numbers $y=a+bi$ and $y'=c+di$ satisfy $(\lvert ac\rvert+\lvert bd\rvert)^2+(\lvert ad\rvert+\lvert bc\rvert)^2\le2\lvert y\rvert^2\lvert y'\rvert^2$. With (ii) and Cauchy–Schwarz over the rows, this gives

```math
\lvert\tilde G_{ij}-G'_{ij}\rvert\le\sqrt2\,\gamma\,(G'_{ii}G'_{jj})^{1/2},\qquad\text{and so}\qquad\Vert\tilde G-G'\Vert_F\le\sqrt2\,\gamma\operatorname{tr}G',
```

up to $2^{-94}T$. The trace is at most $24\Vert G'\Vert$ and at most $`\sqrt{24}\,\Vert G'\Vert_F`$, so the error is below $8.1\cdot10^{-5}\Vert G'\Vert$ and $1.7\cdot10^{-5}\Vert G'\Vert_F$. Row sums and even trace powers bound the norm of a Hermitian matrix from above, and the 256th power overshoots by at most $`24^{1/256}<1.0125`$. The factors 1.0001 and 1.0002 cover the rounding errors, with those of (iii).

(b) We have $`\lvert r_s\rvert\le T<2^{31.5}`$, and the table errs by at most 1/2. So each part of a rounded entry errs by less than $`64\cdot2^{31.5}/2^{31}+1<92`$. A truncated update is the exact update of a matrix whose trailing block has moved by less than 1 in each part. So at every stage the working matrix is an exact Schur complement of $k_2uI-G_w+E$, where $E$ is Hermitian with parts below 97, and $`\Vert E\Vert<5\cdot138<10^{-6}u`$. A pass shows that this matrix is positive definite, and a failure shows that it is not. By (a), the shortcut puts $t$, $f$ and $l$ within 0.999 of the caps.

(c) By (a), and since $\psi$ is increasing, Lemma S applies with $\hat F$ and $\hat L$ at the $a$ that passed. By (iii), applied to $Z$ and to the threshold, the exact $Z$ is at most $b_z(1+2^{-28.99})$. Lowering $x$ by $2^{-19.3}$ lowers the radicand by $2^{-18.3}u/a\ge2^{-17.3}\hat Lu\ge2^{-15.28}u$, since $\hat L\ge4.06$. As $`b_z^2<2^{12.64}u`$, this exceeds $2^{-27.92}b_z^2$. So it lowers $Z$ by more than $2^{-28.93}b_z$, which brings $Z$ below $b_z$, and the tail grows by a factor below $1+2^{-19}$.

(d) From $`2ux/a^*\le1.005\cdot2^{42}`$ we get $`a^*>0.0314`$. The grid has step below 1/1,627, and $`a^*<1/(2\hat L)`$, so the grid has a point $a$ in $`(0.98a^*,a^*]`$. There $`x/a\le x/(0.98a^*)`$. The other term rises with $a$, $F$ and $L$, and we have $`\hat F^2\le1.0003F^{*2}`$ and $`\hat L\le L^*`$. So $`Z^2\le(1.005/0.98)\,2^{42}<1.026\cdot2^{42}`$, which is below $b_z^2$. ∎

#### 4. Cost

Verifying a child's pads requires 128 constraints and 104 wires. That lowers the constraints available to a step's own rule from 1,591 to 1,463. Releases, slim forms and final proofs change in size by no more than they vary between runs. Because the blinding step can also be one that reads another party's words, a payment needs no additional step for pads. By default, the prototype is built as in [the table's](../../code/systems/lattice-node-design/times/tables.out) final column.

| Time in ms | No pads | Pads set to zero | Random pads | Pads and cap |
|-|-|-|-|-|
| Two spends (Act2) | 28 | 30 | 37 | 39 |
| A signature (Sig) | 28 | 26 | 36 | 37 |
| Merge of received proofs, which needs no pads | 52 | 53 | 48 | 49 |
| Merge of the wallet's own steps | 53 | 51 | 57 | 58 |
| Rerandomize | 106 | 100 | 99 | 101 |
| A whole payment, with its slim form | 194 | 194 | 205 | 204 |

The standard variant makes room by moving 116 of its linear constraints for Keccak from the lower half of the circuit to the upper (Appendix D). This is sound, because only a masking step switches off the upper half, and a Keccak step is never one. It leaves 1,319 constraints for a rule, of which the Keccak step needs 1,247.

Pads do not change the distribution of the commitment key $A$. Since they lower $b_z$, every Module-SIS radius falls by 0.22 bit.

**The challenge cap** lowers the radius further, in the Poseidon variant. It admits only folding challenges of squared norm at most 170. The circuit holds each coefficient of a challenge as $b_0+b_1-b_2-b_3$, with four bits in rows 0 to 295 of the bit column $Q$, and bounds the sum of the weights $b_0+3b_1+b_2+3b_3$. This is sound, because a weight is at least the coefficient's square, and a sum of at most 512 cannot wrap. [A test](../../code/systems/lattice-node-design/tests/cap_attack.out) proves a step under challenges above the cap, which is refused unless this check is deleted.

The chance that one of a step's 31 challenges falls outside the cap is 0.0247, in which case the prover must retry. We therefore allow each release 27 runs instead of 16, and the bounds on refusals (Section 3) and on hiding (Appendix B, Section 5) become slightly weaker as a result. Enforcing the cap needs 31 additional constraints, after which 1,432 remain for a rule. A release and its slim form each grow by less than 0.5 kB, and the change in time is within the spread of the measurements. The cap makes possible the two reductions of Appendix C (lattice instance), Section 1. The second is a sketch, and so is the modulus switch in the first.

#### 5. Trying to steer a refusal

With pads, the shaped words of Section 0 caused no refusal in our runs. Using Part as the blinding step, we made 18 releases apiece with 0, 8, 12 and 20 shaped descriptors. [None of these releases was refused](../../code/systems/lattice-node-design/tests/steering.out) or had to be tried a second time, and for all four descriptor counts the joint test got as high as 0.60 of its limit $b_z^2$. Its peak on honest inputs over the end-to-end run is 0.71.

Sets carry no pads. A release keeping a set with constant coefficients is [refused](../../code/systems/lattice-node-design/unlink_controls.out), as required, though that set is public. No refusal follows if a blinding step drops the same set with its slot unlinked.

### Ranked profile

In the default profile a step may output the very header that its child had, as rerandomizing does. So nothing shows that an extractor who follows children ever reaches the bottom. The ranked profile makes the public rank $\mathsf{st}$ fall wherever nothing else does. This is rule SR, [the stamp rule](../recursion/lattice-node-stamp-rule.md). Appendix A, Section 1 gives the values, and Theorem R of Appendix B proves termination. We built it for the Poseidon variant with residue evidence, and found that it costs almost no time but takes away some freedoms.

#### What we built

The rule adds 112 constraints and 151 wires across 19 steps, and uses no hashing. These counts are the differences in step size between the [ranked](../../code/systems/lattice-node-design/end_to_end_stamp.out) build and the [default](../../code/systems/lattice-node-design/end_to_end.out) one. The closing step of the prototype fuses Sig and Join and proves one output action as well, while Flush can prove a third output action. By our reading of the steps, this changes the class of no edge in Theorem R.

A stamp's rank grows with its *slot*, the position of its anchor in the version's life. With slots of eight blocks and $G=128$, the top rank is $\mathsf{TOP}=2{,}228{,}272$ and every walk ends within $D=2^{24.63}$ steps. Slots of one block give $2^{25.72}$. These depths yield the bit counts of Appendix B, Section 6, through Theorem T. They rest on its hypotheses, Assumption X among them, and treat the lattice problems and forgery as hard.

A stamp sent point to point sits three ranks below its rank on the network. That leaves room for a coat, one further release on its way there, and for one retry.

The prototype counts slots by the block, and tests ranks on receipt, on both the release and its slim form. It lacks the other wallet and relay clauses of rule SR, on expiries, cuts, fee changes and caches, and the two constraints that the standard variant's signer join would need.

#### Runs

When the ranked build runs the end-to-end scenario, every payment still ends up in a block, with the number of steps unchanged, although three operations follow a different path. Rerandomization is performed either by the stamp's maker or at rank $\mathsf{TOP}$, a fee change begins from an unreleased step belonging to the wallet, and a renewal begins from a retained proof of $`\{b\}`$. That run also attempts ten operations that the rule prohibits, including rerandomizing, cutting or changing the fee of a stamp obtained from the network, and all ten are rejected. Appendix H's 103 attacks [are still rejected](../../code/systems/lattice-node-design/attacks_stamp.out).

#### Cost

The minimum times of six operations, from a spend to the final proof, are within 3% of the default profile's, and the slim form is the same size. A handful of operations need extra steps: a coat takes three, and a received ACTS needs an additional Flush. A joint session holds a proof of $`\{b\}`$ (286 kB, roughly 0.15 s). An aggregator requires a separate aggregate for every live expiry.

#### What it gives up

A stamp's rank on the network is fixed by its anchor, expiry and number of roots, and any new proof made from it needs a higher rank. So a stamp taken from the network cannot go back there merely rerandomized, cut or given another fee, unless it also moves to a later slot or gains roots. Nor can its anchor be dropped. Proposition 5 of the stamp rule gives the sense in which such losses are forced, while the public data that fix the rank stay the same.

A point-to-point stamp must be coated before it enters the mempool, and cannot be coated twice. An object at rank $\mathsf{TOP}$ cannot be cut, so a reorganization needs the inputs from which the block was made. A renewal on a root $b$ whose anchor was dropped passes only if the slot has risen, so hosts never use Unanchor.

The remaining limits come from our choice of rule. A stamp in the mempool has one expiry, though a block may mix several. A received ACTS cannot be lifted, and a received closed part cannot take pair pads.

## Appendix D. Spend authority

A step must verify a signature while hiding both the signature and the key. Recall how ML-DSA verifies. The public key is a matrix $\mathbf A$ and a vector $\mathbf t_1$ over $\mathbb Z_q[X]/(X^{256}+1)$. A signature gives a sparse challenge $c$, a short vector $\mathbf z$ and a few *hints*. The verifier computes $`\mathbf{Az}-2^{13}c\,\mathbf t_1`$, rounds it to a vector $\mathbf w_1$ with the help of the hints, and checks that hashing $\mathbf w_1$ with the message gives back $c$.

So there are two halves, the algebra and the hash. Our two variants share the algebra. The first replaces the hash by one that suits the circuit, and the second teaches the circuit SHAKE.

### Poseidon variant: a hidden signature in one step

#### 0. Result

The lattice equation of ML-DSA-87, under a hidden key, takes 512 constraints, and five more check the form of the challenge and count the hints. This needs no new column, and none of the step's *wires*, the field elements that a rule commits to for its own use. Three things make it so cheap.

1. **Ranges are free.** The fold already tests that certain columns hold bits, and often leaves them idle. A number read from such bits is in range automatically.
2. **Linear maps are free.** All keys share $\mathbf A$, so multiplying by it is a fixed linear map, as is evaluating a polynomial at the 256 roots of $X^{256}+1$. Only $`c\,\mathbf t_1`$ multiplies two secrets.
3. **The field is wide.** The equation has eight rows, with coefficients below $2^{54}$. Four rows fit side by side in one field element, which leaves $2\times256$ products.

Sig, the full step, also hashes the key, derives the challenge, looks up the key in the account's policy and counts the signers. In total it needs 33 Poseidon permutations and about 1,050 constraints, of which 517 check the algebra and 515 the challenge. The prototype combines it with Join to form [a single step](../../code/systems/lattice-node-design/end_to_end.out) with 49 permutations, 1,196 constraints and 864 wires. Sig alone runs in 37 ms. Its ranges and its bound on hints match those of FIPS 204, and the challenge it derives is exactly uniform if the hash is. In Theorem UF, forgery is reduced to the standard's two lattice problems and to the hashes, with Poseidon modeled as a random oracle and the number of attempts unseen.

The idea of giving Dilithium a Poseidon challenge for use inside a proof is that of zkDilithium, by [Policharla, Westerbaan, Faz-Hernández and Wood](https://eprint.iacr.org/2023/414). They prove modulo the signature's own 23-bit prime. With that prime changed to suit their proof system, they report 0.3 to 5 s for the complete proof of a token, which is a different job from our one step.

#### 1. Free bit columns and lanes

First we must let a rule use the idle columns. The notation here is that of [the lattice merge proof](../recursion/lattice-proof-node.md), as are Theorems C′ and H and Lemma S.

A column has 2,048 rows of 64 entries, and seven columns are tested to hold bits: $P_0,\ldots,P_3$, $\mathrm{Nm}$, $Q$ and $Y$. The pair $`P_{2J},P_{2J+1}`$ holds the bits of child $J$'s commitments, and is idle if that child is absent. $\mathrm{Nm}$ is idle unless the rule reads a name. $Q$ holds the bits of the children's challenges, and its rows 0 to 511 and 1,024 to 2,047 are always idle, apart from the 296 that the challenge cap takes.

The prover's first message includes a one-hot vector $t$ that selects the rule, flags $f_J$ for the children that are present, and a bit $\mathrm{mb}$ that marks a masking step. The lower half of the circuit verifies child 0. The upper half verifies child 1 and holds the rule, and a masking step switches it off. A polynomial identity $\mathrm{IO}(\eta)=0$ links the circuit's inputs to the other columns, with one equation for each power of the challenge $\eta$. We make three changes.

(a) *Gates.* In $\mathrm{IO}$, multiply every term that reads $`P_{2J}`$ or $`P_{2J+1}`$ by $\lambda_J$, and every term that reads $\mathrm{Nm}$ by $\lambda_N$, where

```math
\lambda_0=f_0,\qquad\lambda_1=\mathrm{mb}+(1-\mathrm{mb})f_1,\qquad\lambda_N=1-\sum t_{\mathrm{id}},
```

and the sum is over the rules that declare $\mathrm{Nm}$ free. The links to the stage commitments are gated on both sides. In the link for $Y$ and in the digests, the circuit's side is not gated, so it must then be 0. The form of $\lambda_1$ matters: with $f_1$ or $\mathrm{mb}+f_1$ in its place, a masking step can be forged.

(b) *Lanes.* A *lane* reads one field element from each row of a column, as a fixed weighted sum of the row's 64 bits. It belongs to one rule, and its value in row $i$ is $`t_{\mathrm{id}}\sum_uw_u\,\mathrm{col}(i,u)`$. There are $\mathrm{NXL}$ lanes in all, seven in this variant. Lane $l$ adds an entry $\mu_l$ to the vector $\mu$ of wiring evaluations ($`\lambda^*`$ on that page), which the prover sends after the row sumcheck. It also adds a term $`t_{\mathrm{id}}\,\mu_l\langle w,V_{\mathrm{col}}\rangle`$ to FIN2, the closing check of that sumcheck. A rule may read its lanes through any fixed linear map. The verifying key hashes the table of lanes and the map's action on fixed vectors. That only identifies the code, since every verifier evaluates its own table.

(c) *Housekeeping.* The masking step commits to $\mathrm{Nm}$ afresh, because the blinding step's may now be secret. The seed of the prover's randomness hashes the free columns. An object sent in mode P includes the commitment and evaluation of each free column in use.

This costs 10 constraints and 3 inner products per child, and 7 words per object. In the full fold, $\lambda_N$ is also 0 in a masking step and in every rule that reads no name.

**Lemma FC (free columns keep soundness).** Assume the hypotheses of Theorem C″ for our fold (Appendix G), among them that no rule that reads a name frees $\mathrm{Nm}$, and set aside the probability that the theorem bounds. In the witness extracted from an accepted interactive step that is not a masking step, the selected rule's constraints hold on readings of bits that were fixed in the first round. The lanes add $\mathrm{NXL}/p$ to the error.

This is clause A of the theorem in Appendix G (slim form), Section 3, which covers all our changes jointly. It holds because $f$, $\mathrm{mb}$ and $t$ belong to the first message, and hence the gates do not increase the degree. Each lane is linear in a single column, with coefficients determined in that round, and the bit test is ungated. Clause B there shows that a release still hides, under its own assumptions.

Theorem RF of Appendix C bounds refusals when Sig is the blinding step. When Sig is a private child, the host fills bit 63 of each row of its free column $\mathrm{PA}$ (Section 2) at random, since no lane reads that bit. If the child is refused, the host proves it again with fresh bits, up to 16 times, and needs no new approval.

#### 2. The relation

The parameters are those of ML-DSA-87: $q=8{,}380{,}417$, an $8\times7$ matrix, $\gamma_1=2^{19}$, $\gamma_2=(q-1)/32$, $\tau=60$, $\beta=120$ and $\omega=75$. Put $B=\gamma_1-\beta-1$. The matrix is $\mathbf A=\mathrm{ExpandA}(\rho^\ast)$ for a constant $\rho^\ast$, with centered coefficients. Challenges come from $`B_{60}`$, the polynomials with 60 coefficients $\pm1$ and the rest 0.

A circuit would rather check a rounding than compute it. So the prover supplies the remainder $\mathbf e$ and the quotient $\mathbf K$, and we check that

```math
\mathbf{Az}-2^{13}c\,\mathbf t_1=\mathbf x\quad\text{in }\mathbb Z[X]/(X^{256}+1),\qquad\text{where }\mathbf x=2\gamma_2\mathbf w_1+\mathbf e+q\mathbf K.\tag{D1}
```

Plain rounding leaves a remainder in $(-\gamma_2,\gamma_2]$. A hint is just permission for one coefficient of $\mathbf e$ to go about twice as far.

**The layout.** The equation has $8\times256=2{,}048$ coefficients, one for each row of a free column $\mathrm{PA}$, which is $\mathrm{Nm}$ or $P_2$. A row holds 4 bits for $w_1$, 10 for $t_1$, 28 for the signed quotient, and 21 for

```math
e=\mathsf{lo}-(\gamma_2-1)s+(\gamma_2-2)(h^+-h^-).
```

Here $s$, $h^+$ and $h^-$ are bits, and $\mathsf{lo}$ has the weights $1,2,\ldots,2^{16}$ and $\gamma_2-2^{17}+1$. A second column $\mathrm{PB}$ is the idle rows of $Q$, or $P_3$. It holds each coefficient of $\mathbf z$ with the weights $1,2,\ldots,2^{17}$, then $B-2^{18}+1$, and $-B$. It also holds the bits of a few small ranges, and four vectors $c^+,c^-,a,b$ of 256 bits, with $c=c^+-c^-$. Where $c$ is zero, $a$ or $b$ records an unused sign.

**The algebra.** Let $R=2^{54}$ and $`\bar A_{Ij}=\sum_{i<4}R^i\mathbf A_{4I+i,j}`$.

- **Al1.** For $I=0,1$ and each of the 256 roots $\sigma$ of $X^{256}+1$ in $\mathbb F$,

```math
2^{13}c(\sigma)\sum_{i<4}R^i\,\mathbf t_{1,4I+i}(\sigma)=\sum_j\bar A_{Ij}(\sigma)\,\mathbf z_j(\sigma)-\sum_{i<4}R^i\,\mathbf x_{4I+i}(\sigma).
```

- **Al2.** $c^++c^-+a+b=1$ in every coefficient. Packed in base 8, this takes four constraints.
- **Al3.** $\sum(h^++h^-)$, plus a slack in $[0,75]$, equals $\omega$.

**The challenge.** FIPS 204 turns a hash into a challenge by a shuffle, which is awkward in a circuit. Instead we number the $C=\binom{256}{60}$ possible supports, and let the hash name one by its number. The circuit computes the number from the support, from the top position down. With five positions and weight 2, for example, the six supports that omit the top position take the numbers 0 to 5, and the four that include it take 9 down to 6. Counting the second group backward lets a position cost only two products. Let $Q'=\lfloor p/4C\rfloor$.

- **Kd.** The key digest is $`\mathsf{kd}=H_{\mathsf{kd}}(\mathbf t_1)\ne0`$, over 82 words of up to 25 coefficients.
- **Ch.** Let $h_0,h_1$ be the first two words of $H_c(\mathsf{kd},\mathsf{msg},\mathsf{ak},\mathbf w_1)$, whose input has 36 words, at 63 coefficients of $\mathbf w_1$ per word. The support $m=c^++c^-$ has $\sum m_k=60$, and the signs $\mathsf{sg}=c^-+a$ satisfy $`h_1=\sum_{k<254}2^k\mathsf{sg}_k`$. Starting from $L=C$ and $r=0$, for $k=255,\ldots,0$, compute $`T=L\,(1-(m_0+\cdots+m_k)/(k+1))`$ and $u=m_kL$, then set $r\leftarrow r+u$ and $L\leftarrow T-u$. At the end, for some $q'\in[0,Q')$,

```math
2h_0=2r+L-1+2C\,(\mathsf{sg}_{254}+2\,\mathsf{sg}_{255}+4q').
```

**The policy.** Sig outputs the header $`\mathrm{OK}(\mathsf{msg},\mathsf{ak}_1,\ldots,\mathsf{ak}_4,\mathsf{need},\mathsf{last})`$. It says that policy $`\mathsf{ak}_1`$ needs $\mathsf{need}$ more signatures, from seat $\mathsf{last}$ onward, and that the other nonzero policies are met. For a 2-of-3 account, a signature from seat 0 gives $\mathsf{need}=1$ and $\mathsf{last}=1$, and a second Sig step on top of it must use seat 1 or 2. Primes below mark the output's words, as against the child's.

- **Pol.** $\mathsf{kd}$ is leaf $\mathsf{idx}$ of the $4\times4$ tree under $`H_{\mathsf{kn}}`$ with root $\mathsf{kr}$, chosen by one-hot selectors, and $`\mathsf{ak}=H_{\mathsf{pol}}(\mathsf{alg},t,\mathsf{kr},\mathsf{uw})`$, where $\mathsf{alg}$ is the step's own constant and $t$ is the threshold.
- **Cnt.** A bit $\mathsf{nw}$ marks a new policy. If it is 1, the child is absent or has $\mathsf{need}=0$, the list of policies shifts to put $\mathsf{ak}$ first, and $\mathsf{need}'=t-1$. If it is 0, the child is present, the list of policies is unchanged, $`\mathsf{ak}_1=\mathsf{ak}`$, $\mathsf{idx}\ge\mathsf{last}$ and $\mathsf{need}'=\mathsf{need}-1$. In both cases $\mathsf{need}'\in[0,16)$, $\mathsf{last}'=\mathsf{idx}+1$, and $\mathsf{msg}$ is unchanged.

Four lemmas show that these constraints mean what they should.

**Lemma XR (exact ranges).** A coefficient of $\mathbf z$ takes exactly the values in $[-B,B]$, and $\mathsf{lo}$ those in $[0,\gamma_2]$. The remainder $e$ lies in $`[-2\gamma_2+3,\,2\gamma_2-2]`$, and in $(-\gamma_2,\gamma_2]$ if $h^+=h^-=0$. Every value of the wider range can be written with $h^++h^-\le1$, and every value of the narrower with $h^+=h^-=0$.

*Proof.* The weights $1,2,\ldots,2^{j-1}$ and one more weight $v\le2^j$ give exactly $`[0,\,2^j-1+v]`$. ∎

The claims about $e$ are proved in [Lean](../../lean/systems/lattice-node-design/LatticeNode/Arithmetic.lean) as `Rem.range` and `Rem.exists_of_range`.

**Lemma NW (nothing wraps).** Al1 and Al2 imply (D1), with $`c\in\{-1,0,1\}^{256}`$.

*Proof.* In Al2 the digits are at most 4 and the packed sum is below $2^{192}$, so Al2 holds in each coefficient. Since $512\mid p-1$, evaluation at the roots is an isomorphism. So Al1 gives $\sum_iR^iD_i=0$ in $\mathbb F[X]/(X^{256}+1)$, where $D_i$ is the integer difference of the two sides in row $4I+i$. A coefficient of $D_i$ has size below $`1{,}792\,(q/2)B+2^{31}+2^{27}q+32\gamma_2\approx2^{52.17}`$. The sum is thus below $`2^{214.2}<p/2`$, and vanishes over $\mathbb Z$. Modulo $R$ we find $D_0=0$, and then each $D_i$ in turn. ∎

These sizes, like the other figures in this appendix, come from [a script](../../code/systems/lattice-node-design/signature_bounds.py). The last two sentences of the proof are proved in Lean for one coefficient (`radix_nowrap`).

**Lemma UH (the standard's rounding).** Al1 to Al3 imply that $`\Vert\mathbf z\Vert_\infty<\gamma_1-\beta`$, and that $`\mathbf w_1=\mathrm{UseHint}(\mathbf h,\ \mathbf{Az}-2^{13}c\,\mathbf t_1\bmod q)`$ for some $`\mathbf h\in\{0,1\}^{2048}`$ of weight at most $\omega$.

*Proof.* Put $\alpha=2\gamma_2$, so that $q=16\alpha+1$, and take one coefficient $`y=\alpha w_1+e<q`$. FIPS 204 splits $y\bmod q$ into a high part $r_1$ and a low part $r_0$. A hint moves $r_1$ up by one if $r_0>0$ and down by one otherwise, modulo 16. Noting that $`y<0`$ forces $w_1=0$, we have five cases, and each returns $w_1$.

| Case | $r_1$ | $r_0$ | Hint |
|-|-|-|-|
| $y\ge0$ and $`-\gamma_2<e\le\gamma_2`$ | $w_1$ | $e$ | 0 |
| $y\ge0$ and $e>\gamma_2$ | $w_1+1\bmod16$ | $`e-\alpha<0`$, less 1 if $w_1=15$ | 1 |
| $y\ge0$ and $e\le-\gamma_2$ | $w_1-1$ | $e+\alpha>0$ | 1 |
| $`y<0`$ and $e\ge-\gamma_2$ | 0 | $e$ | 0 |
| $`y<0`$ and $`e<-\gamma_2`$ | 15 | $e+1+\alpha>0$ | 1 |

A hint is used only when $e$ is outside $(-\gamma_2,\gamma_2]$, and then $h^++h^-\ge1$, so Al3 bounds the weight. ∎

A Lean proof (`useHint_all`) derives the statement about $\mathbf w_1$ from (D1) and Al3, for the UseHint of [note 000014](../../../000014-standards/).

**Every honest signature fits, or nearly.** An honest signer's remainders have size below $2\gamma_2-\beta$. Our relation counts the same hints as FIPS 204, except at $(w_1,e)=(0,-\gamma_2)$, where it counts one that the standard does not need. The Poseidon variant's signer counts that one too, which we call the *strict count*. Its signatures then fit unless a quotient reaches $2^{27}$, which for our matrix has probability at most $2^{-294}$, by Hoeffding's inequality for each coefficient and a union bound over the attempts. A standard signer can be pushed past 75 by the extra hint. [We compute](../../code/systems/lattice-node-design/models/hint_rate.out) that a signature has such a coefficient with probability $1.2\times10^{-4}$, and uses all 75 hints with probability 0.0030, so that both happen with probability $3.7\times10^{-7}$ on average over keys. That event depends on the key and the signing randomness, not on the notes. The host then asks again, with a new message if signing is deterministic.

So the relation accepts slightly less than FIPS 204 does. It also refuses valid signatures whose remainders lie outside the range of Lemma XR, but no honest signer makes those.

**Lemma UC (a uniform challenge).** If $`h_0<4Q'C`$ and $`h_1<2^{254}`$, then Al2 and Ch hold for exactly one challenge $c=\varphi(h_0,h_1)$. Otherwise they hold for none, which has probability $2^{-55.2}$ for uniform words. Every $`c\in B_{60}`$ has $2^{196}Q'$ preimages under $\varphi$.

*Proof.* Let $n_k=m_0+\cdots+m_k$. By induction $L=\pm\binom{k+1}{n_k}$ before position $k$, since then $T=\pm\binom k{n_k}$ and $T-L=\mp\binom k{n_k-1}$. The pair $(r,L)$ names the integers between $r$ and $r+L$, the upper end excluded. If $m_k=0$ we keep the $\vert T\vert$ of them next to $r$, and if $m_k=1$ we keep the rest, read from the far end. So the supports of weight 60 map bijectively to the numbers $r+(L-1)/2\in[0,C)$, and all values along the way are integers of size below $p$. Since $4Q'C\le p$, the last equation of Ch is the Euclidean division of $h_0$ by $C$. The 254 bits of $h_1$ are unique, and Al2 gives $`c_k=m_k(1-2\,\mathsf{sg}_k)`$. Given $c$, what remains free is $q'$ and 196 signs. ∎

#### 3. The scheme and its theorem

The scheme $`\mathrm{Sig}_P`$ is ML-DSA-87 with this challenge. A text that describes it, $\rho^\ast$, $`H_{\mathsf{kd}}`$, $`H_{\mathsf{kn}}`$, $H_c$ and $\varphi$ are fixed forever by $\mathsf{alg}$. Any change is a new $\mathsf{alg}$, and the old step stays registered. The device stores only its seed.

1. *Key.* Run FIPS 204's internal key generation on $\xi=\mathrm{SHAKE256}(\text{text},\rho^\ast,\text{seed},\text{path})$, with $\rho^\ast$ in place of $\rho$. Nothing about the firmware enters.
2. *Self-test.* Once per session, the signing code makes a key, its digest and a signature from fixed inputs. It refuses to sign unless their digest $\mathsf{fp}$ equals a fixed constant.
3. *Mask seed.* Put $\mu=\mathrm{SHAKE256}(\text{text},\mathsf{fp},\mathsf{bd},\mathsf{kd},\mathsf{msg},\mathsf{ak})$, where $\mathsf{bd}$ is a digest of the whole firmware. As in the standard, the masks come from $\rho''=\mathrm{SHAKE256}(K,\mathsf{rnd},\mu)$, for the key's private seed $K$ and randomness $\mathsf{rnd}$ that the device draws.
4. *Sign.* Run the standard's loop with $c=\varphi(H_c(\mathsf{kd},\mathsf{msg},\mathsf{ak},\mathbf w_1))$ and the strict count, moving to the next attempt where $\varphi$ is undefined. Output $(h_0,h_1,\mathbf z,\mathbf h)$, in 4,627 bytes.
5. *Give up* after $\max(256,n)$ attempts, where $n$ counts the ones before the 1,024th zero in 4,096 bits of $\mathrm{SHAKE256}(\rho'',65535)$. If an attempt aborts with probability 3/4, this happens with probability below $2^{-329}$.

Steps 2 and 3 guard against a hazard that a new challenge map invites. Two builds of our signer might compute the map differently, and so answer two challenges with one mask. That reveals the key, as in the fault attacks of [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355). A self-test alone would miss a build that differs only on other inputs, so the masks depend on the firmware too.

The odd limit in step 5 serves the proof. [Barbosa et al.](https://eprint.iacr.org/2023/246) reduce forgery under chosen messages (CMA) to forgery with no messages (NMA), given a bound on the probability that an attempt aborts. For Dilithium that probability is estimated heuristically. We get a bound for every key by imagining a signer who, half of the time, answers "quit". This answer is useless, but it is not an abort. Asking that signer up to 1,024 times gives the limit $n$.

[Devevey et al.](https://eprint.iacr.org/2023/245) give the reduction from CMA to NMA independently, for bounded and unbounded loops. They point out that attempts are independent only until $\mathbf w_1$ repeats. For a random oracle, their bound adds to the $2^{-329}$ of step 5 at most 64 times the probability of guessing $\mathbf w_1$, which is far smaller.

**Lemma SO (signatures do not help a forger).** Let the signer's randomness be fresh, $\mathbf A$ uniform, and the secrets distributed in any way on coefficients in $[-2,2]$. Let the public key be $(\mathbf A,\mathbf t)$ in full, as in Lemma 6 of Barbosa et al., and let the number of attempts be unseen. Then for $q_S$ signatures and $q_H$ queries to the challenge oracle, $`\mathrm{Sig}_P`$ has $`\mathrm{Adv}_{\mathrm{CMA}}\le\mathrm{Adv}_{\mathrm{NMA}}+L`$. Here $L$ is $2^{-361}q_S$ plus the loss of their Theorem 3, or of their Theorem 2 for quantum queries, at abort probability 1/2 with $2^{10}q_S$ signatures and $q_H+q_S$ queries. The reduction adds $2^{10}q_S$ simulations, and a table lookup per query.

*Proof.* Define an identification scheme whose prover draws a mask $\mathbf y$ with $`\Vert\mathbf y\Vert_\infty<\gamma_1`$, sends $\mathbf w_1$ and receives $(h_0,h_1)$. With probability 1/2 it answers "quit", which the verifier rejects. Otherwise it aborts with probability $1-(1-2^{-20})^{1792}$. If not, it responds as in their Figure 5, aborting also if $\varphi$ is undefined or the hint count exceeds $\omega$. The standard's test on $`c\,\mathbf t_0`$, for the low part $\mathbf t_0$ of $\mathbf t$, never fails, since $`2^{12}\tau=245{,}760<\gamma_2`$. This scheme aborts with probability at most 1/2 for every key, and its $\mathbf w_1$ has the same entropy as theirs. A run can be simulated exactly: "quit" needs no key, their Figure 7 simulates the rest from $\mathbf t$, and our added tests are functions of $(\mathbf t,h_0,h_1,\mathbf z)$.

Call its Fiat–Shamir signer until the answer is not "quit", at most 1,024 times. This allows $n$ real attempts, with $n$ as in step 5. A FIPS 204 mask is distributed as $\mathbf y$ unless some coefficient equals $\gamma_1$, which always aborts and has the probability of our extra abort. So we have the signing oracle of $`\mathrm{Sig}_P`$, unless $`n<256`$ or $n>3{,}072$, with probabilities $2^{-362}$ and $2^{-780}$. The two verifiers agree, and $q_S$ further queries turn $\mathbf w_1$ into $(h_0,h_1)$. ∎

With the level-5 entropy figures of their Figure 8, which depend only on $\mathbf A$, and with $q_S=2^{64}$ and $q_H=2^{256}$, their loss comes to $2^{-1252}$ for classical queries and $2^{-537}$ for quantum ones. So $L\approx2^{-297}$.

**Theorem UF (unforgeability with random oracles).** Take $N$ honest keys with distinct digests under one $\rho^\ast$, used by one build that computes the map correctly. Each signs at most $2^{64}$ times, with arbitrary $\mathsf{rnd}$. Let $H_c$ and SHAKE be random oracles, and let the number of attempts be unseen, as in Lemma SO. The attacker may obtain keys and seeds at any time, and a key stays honest until it or its seed is obtained. A classical attacker wins if it outputs a witness of Al1 to Al3, Kd and Ch whose $\mathsf{kd}$ is that of an honest key, on a pair $(\mathsf{msg},\mathsf{ak})$ that this key was never asked to sign. It wins with probability at most

```math
\mathrm{CR}(H_{\mathsf{kd}})+\mathrm{CR}(\mu)+N\,\big(\mathrm{PRF}+\mathrm{MLWE}_{8,7,2}+\mathrm{SelfTargetMSIS}_{G,8,8,\zeta}+L\big).
```

Here CR is the advantage in finding a collision, PRF is that against the derivation of keys and masks, $G$ is a random oracle onto $`B_{60}`$, and $`\zeta=\max(\gamma_1-\beta,\ 2\gamma_2+1+2^{12}\tau)=769{,}537`$.

*Proof.* Packing is injective on 10-bit values, so the witness holds the honest $\mathbf t_1$, or $`H_{\mathsf{kd}}`$ collides. Guess the key, and program $\rho^\ast$ to expand to the challenger's matrix. Make the other keys honestly on that matrix; they query $H_c$ under other digests. The reduction can hand over any of them, and any seed but that of the guessed key. If the attacker asks for that key or seed, the guess was wrong. By the PRF property, each new pair $(\mathsf{rnd},\mu)$ has fresh randomness, and a repeat is answered from a table. Lemmas NW, UH and UC turn the witness into a forgery on the message $(\mathsf{kd},\mathsf{msg},\mathsf{ak})$, and Lemma SO removes the signing oracle.

Using a private random function, set $H_c(x)$ to a uniform $\varphi$-preimage of $G(x)$, or to a uniform pair on which $\varphi$ is undefined, the latter with probability $1-2^{256}Q'C/p^2$. By Lemma UC the result is exactly uniform. Lemma 7 of Barbosa et al. now applies, as $`\Vert\mathbf e-c\,\mathbf t_0\Vert_\infty\le2\gamma_2-2+2^{12}\tau<\zeta`$. ∎

The two lattice problems are exactly those of ML-DSA-87, as formulated by [Ducas et al.](https://eprint.iacr.org/2017/633) and by [Kiltz, Lyubashevsky and Schaffner](https://eprint.iacr.org/2017/916), whose Section 4.5 also gives the quantum form of the last step. The hash is not at their level: our Poseidon has one word of capacity, so it can stand for a random oracle only up to about 127 classical or 85 quantum bits.

So $`\mathrm{CR}(H_{\mathsf{kd}})`$ gives out long before the $2^{256}$ queries at which we evaluated $L$, and so does $N\,\mathrm{PRF}$. With a 32-byte seed, PRF is below $q\,2^{-254}$ for $q$ queries to SHAKE, mainly from guesses at the seed, $\xi$ and $K$. For $N=2^{40}$, the bound on $N\,\mathrm{PRF}$ [reaches](../../code/systems/lattice-node-design/margins.py) 1/2 at $2^{213}$ queries, and a quantum search for one of the keys, given their digests, takes about $2^{108}$.

We do not prove a quantum form of the whole theorem. Its reduction would simulate the private function by a $2q_H$-wise independent one, in time quadratic in $q_H$, or linear if it has a random oracle of its own, as Kiltz, Lyubashevsky and Schaffner observe. The theorem also leaves out a host that times the device, and so learns the number of attempts.

In the design, moreover, a circuit computes $H_c$, which therefore cannot be programmed. So the design *assumes* that the concrete $`\mathrm{Sig}_P`$ is unforgeable for many users under chosen messages, and applies this to extracted witnesses. Theorem UF is heuristic support for that assumption.

**Lemma CS (counting signers).** Suppose that type OK is output only by Sig, by the closing step (Sig fused with Join) when it only counts a signer and does not close the bundle, by the standard variant's Alg and signer join, and by Id, Drop and the masking step. Suppose also that absent children read as 0, that the chain of steps is well founded, and that any other step that takes an OK as a child requires $\mathsf{need}=0$, and a nonzero policy $\mathsf{au}$ at each position that it opens. When the closing step does close, it requires the same after counting its own signer. Then $`H_{\mathsf{pol}}`$ or $`H_{\mathsf{kn}}`$ collides, or the following holds in every OK header that these steps produce, for every nonzero $`\mathsf{ak}_i`$ with $i\ge2$, and for $`\mathsf{ak}_1`$ if $\mathsf{need}=0$. Its threshold has $1\le t\le16$, and there are $t$ signature witnesses on $`(\mathsf{msg},\mathsf{ak}_i)`$ at strictly increasing seats.

*Proof.* Induct along the chain. A step with $\mathsf{nw}=1$ sets $\mathsf{need}=t-1\in[0,16)$ for the $t$ opened under $\mathsf{ak}$, and shifts only a finished $`\mathsf{ak}_1`$. A step with $\mathsf{nw}=0$ reopens the same $\mathsf{ak}$, lowers $\mathsf{need}$ by one over $\mathbb Z$, and raises $\mathsf{last}$. Empty seats are barred by $\mathsf{kd}\ne0$, and Ch reads the $\mathsf{ak}$ that Pol outputs. Shifting out $`\mathsf{ak}_4`$ only loses a policy. ∎

In Lean, this is proved for chains of Sig steps, where the signature is an abstract predicate (`OKd_approved`).

The default profile assumes that the chain is well founded. Whoever makes a policy must see that its digests are distinct and that there are at least $t$ of them, since no constraint tests this.

#### 4. Costs

| Time in ms | Another step | Sig |
|-|-|-|
| With no child | 23 (StretchExt), or 39 when it pads (Act2) | 37 |
| With one child | 38 (Id), or 51 when it pads (Ext3) | 52 |
| Released, with no child | | 95 |
| Released, with one child | 101 | 107 |

So checking a signature [takes](../../code/systems/lattice-node-design/times/tables.out) about as long as any other padded step. Each further signer costs one Sig step with a child, and no bytes on chain or in the mempool.

On the device, deriving the key takes 21 Poseidon and 26 Keccak permutations, and signing takes 35 and 140, over about 3.9 attempts. A whole approval with nothing cached [takes about 73 Poseidon permutations](../../code/systems/lattice-node-design/device_costs.out), each of 1,008 products in $\mathbb F$. At an estimated 250 to 500 cycles per product, these come to 18 to 37 million cycles. For Keccak and the arithmetic modulo $q$ we add the 8.3 million that [an emulated ML-DSA-87 signer](../../code/shared/mldsa-signer/run.out) with the matrix in flash spends on a key and a signature. That makes 27 to 45 million, or 53 to 90 million if everything is computed twice, and the self-test adds 12 to 19 million per session.

These figures keep $\mathbf A$ in 41 kB of flash; expanding it costs 280 Keccak permutations per pass. The device sends 4.6 kB per signature, and 2.6 kB once for $\mathbf t_1$. Since $H_c$ also reads the $\mathbf w_1$ of rejected attempts, a real signer needs constant-time field arithmetic. Ours is not constant time, and has no defenses against faults or side channels.

#### 5. Tests

The prover is [forced through 24 false statements](../../code/systems/lattice-node-design/tests/signature_attacks.out), including forgeries without a key, a chosen challenge, a challenge of weight 61, 76 hints, the same signer counted twice, and a signature made for another policy. All 24 are rejected, and any of them is accepted after the checks it violates have been deleted. The checks for weight 60, for $\mathsf{kd}\ne0$ and for a present child have no forgery that isolates them. Lemmas XR and UH are confirmed [by exhaustive search](../../code/systems/lattice-node-design/tests/signature_lemmas.out) on the weights the prototype uses, and Lemma UC for up to 20 positions.

The firmware digest is necessary. [Five builds of the signer](../../code/systems/lattice-node-design/tests/signer_builds.out) are run on one seed and 300 messages, with $\mathsf{rnd}=0$. Two of them compute the challenge incorrectly and fail the self-test, while one whose deviation lies only away from the test vector goes on to sign. If $\mathsf{bd}$ is left out, a single mask is paired with two challenges on 295 of the messages, and every such pair reveals the secret $\mathbf s_1$. Once $\mathsf{bd}$ is included, no mask repeats.

For a similar reason, the seed for a release's randomness has to include the rule's witness, as the prototype's does. Without it, two releases that use one random tape under different policies [often have hundreds of words in common](../../code/systems/lattice-node-design/tests/shared_tape.out). The maker of an object in mode P can also mark it with junk in the free columns, and the next release clears that junk.

#### 6. Alternatives and limits

Several natural choices cost more. A Fisher–Yates shuffle, or a one-hot table of the 60 positions, needs about 15,000 wired bits. Checking Al1 at one random point needs $\mathbf A$ evaluated there in every parent. Packing a fifth row needs over 260 bits at the bound of Lemma NW. Kronecker packing and the numbering of subsets are folklore.

Sig's bits fit in $\mathrm{Nm}$ and $Q$, which leaves both children and all sets available, though not a name. So the last signer's step can also finish the bundle, as the closing step does, and serve as the blinding step.

An OK stays among the account's hosts even when released, because its header shows the message, the policies and the count. Only Join hides the threshold and the signers' order. A Sig object in mode P, or a final proof of one, hides nothing and is never sent.

We have no proved refusal rate without column pads. An instance for profile P2 would need $H_c$ and $\mathsf{kd}$ with more than one word of capacity.

### Standard variant: FIPS 204 verification in three steps

#### 0. Result

Here signing and verification are exactly those of FIPS 204, in pure mode, with a fixed 16-byte context string $\mathsf{ctx}$ and a 32-byte message. Only key generation differs, by using $\rho^\ast$. The constraints Al1 to Al3 and Pol, and Lemmas FC, XR, NW, UH and CS, carry over from the Poseidon variant.

When $\mathbf A$ is part of the verifying key and $\mathsf{kd}$ binds $\mathit{tr}$, the hash of the public key, verification requires 11 Keccak permutations. Of these, one produces the message digest $\mu$, nine hash $\mu$ together with $\mathbf w_1$ into a string $\tilde c$, and the remaining one feeds SampleInBall, the shuffle mapping $\tilde c$ to $c$. Two steps with no children, each named Kec, check five and six of these permutations respectively. Alg, their parent, verifies the algebra. These three steps need roughly 153 ms in the prototype, and the other steps show no measurable change. The benefit: given witnesses, spend authority relies on ML-DSA-87 with a shared seed and the actual SHAKE, and the reduction to that scheme programs no oracle (Theorem ST, which also needs honestly computed key digests, collision resistance and a pseudorandom derivation of keys).

A step has room for fewer than 1,500 products, while six Keccak permutations have 230,400 ANDs. Two ideas close that gap.

**Keccak is linear over the integers, given a few helpers.** Its nonlinear map $\chi$ computes $X=a\oplus(\neg b\wedge c)$. Let the prover supply the bit $X$, another bit $x_0$ and an integer $k$, and check that

```math
2X-x_0+4k=2a-b+c.
```

Taken modulo 2, the check forces $x_0=b\oplus c$. It follows that $c-b+x_0=2(1-b)c$, and the equation becomes $X+2k=a+(1-b)c$, in other words $\chi$ (`chi` in [Lean](../../lean/systems/lattice-node-design/LatticeNode/Arithmetic.lean)). Because the fold already checks bits and small integers, no product is consumed.

**One constraint checks every round.** Give each of the 1,600 state bits a row, and write that bit's whole history along the row. Read the history as a polynomial in $\eta$, so that multiplying by $\eta$ advances it by one round. The equations of all rounds are then the coefficients of one polynomial identity, which we check at the fold's challenge $\eta$.

In BitZ, [Bloemen et al.](https://eprint.iacr.org/2026/2141) write AND as a linear equation over the integers, given the XOR, as in our first idea. Here one equation also forces the XOR, modulo 2. Treating words as polynomials appears in Zinc+, by [Abdugafarov et al.](https://eprint.iacr.org/2026/855) Checking Keccak's mixing map $\theta$ through the parity of its output is folklore, and zkDilithium also shuffles inside a circuit.

#### 1. Keccak lanes and free integers

We add three things to the free bit columns.

(a) *Lanes weighted by the challenge.* A lane's weights may be polynomials in $\eta$ and in first-round messages. To test bits, the verifier already forms $V_u\eta^u$ for six bit columns, and it evaluates each $z_J$ at $\eta$, so partial sums are free.

(b) *Free integers.* If child $J$ is absent, the entries of its response $z_J$ belong to the rule. The links that tie $z_J$ to the child are gated by $f_J$. The shortness test I0, the link to the norm $\nu_J$ and the range of $\nu_J$ are not, and no change to the fold may gate or skip them. Only I0 stops a prover from using a carry such as $k+1/2$.

(c) *Linear constraints.* 1,920 idle constraints, 1,804 of them in the lower half, become linear constraints of the rule.

This costs 11 lanes, 28 products per child and 11 words per object.

**Lemma KL (Keccak lanes keep soundness).** Assume the hypotheses of Theorem C″ for our fold (Appendix G), and set aside the probability that the theorem bounds, which includes the further error below. In the witness extracted from an accepted interactive Kec step, every entry of $z_0$ and $z_1$ is an integer of size below $2^{21.3}$, and each linear constraint vanishes as a polynomial in $\eta$. The further error is $155/p$.

This is clauses E and V of the theorem in Appendix G (slim form), Section 3. The 11 lanes contribute $11/p$. A constraint has degree at most 144 in $\eta$, and the first one that is not the zero polynomial is determined in the first round; hence it vanishes at $\eta$ with probability at most $144/p$.

Under its hypotheses, clause B there covers hiding in this variant, for every true blinding step of shape (a) or (b) in Appendix C other than Kec. Kec's header shows $\mathit{tr}$ and $c$, so a release refuses its type. Objects of that type, Alg objects in mode P, and final proofs of either never leave the host. If a Kec child is refused, the host redraws bit 63 of $\mathrm{Nm}$ as for Sig, and keeps the signature. For the free integers, the bound on refusals in Appendix C is also only sketched.

#### 2. The Keccak step

A bit $\mathsf{ph}$ is 1 in the first Kec step and 0 in the second. It is a word of the header, and the lanes' weights read it from there, so the weights, the constraints and Alg all use one $\mathsf{ph}$. Rounds are numbered $u=0,\ldots,144$, and $X_u$ is the state just after $\theta$, except that $`X_{144}`$ is the output. The first step has one permutation fewer, and starts at round 24. Between two hashes there is a *reset*, which keeps the first 512 bits of the state and clears the rest. It comes at round 48 in the first step and round 120 in the second.

**The layout.** Row $64(5y+x)+z$ belongs to the state bit $(x,y,z)$. Row $1600+64x+z$ belongs to the bit $D(x,z)$ that $\theta$ adds to that column of the state, and holds $D$ where the others hold $X$. Rows 1,920 to 1,926 hold the round constants $\mathsf{rc}$, and the next two mark where SHAKE's padding $\mathsf{pd}$ enters. A row runs across several columns.

| Contents | Place in the row |
|-|-|
| $X$, for each round | $P_0$, $P_2$, and bits 0 to 16 of $\mathrm{Nm}$ |
| $x_0$, for each round | $P_1$, $P_3$, and bits 17 to 33 of $\mathrm{Nm}$ |
| $k$, for each round | $z_0$, $z_1$, and bits 34 to 50 of $\mathrm{Nm}$ |
| Four input blocks $W_j$; the initial state $I$; single bits | Bits 51 to 54; 55; 56 of $\mathrm{Nm}$ |

From round 128 on, $k$ is a single bit, so rows that need larger carries take further bits $q,q'$ from idle rows of $Q$.

**The constraints.** Read $X$, $x_0$, $k$, $q$ and $q'$ as polynomials, with round $u$ at $\eta^u$. Let $X'$ be $X$ without round 144. Let $`R=\eta^{48}X_{47}`$ and $w=\eta^{24}$ in the first step, and $`R=\eta^{120}X_{119}`$ and $w=1$ in the second. Put

```math
S=2X-x_0+4k-2w\Big(I+w\sum_{j<4}\eta^{24j}W_j\Big).
```

Brackets select rows and extend linearly, so that $R[c-b]=R[c]-R[b]$. Let $a,b,c$ be the rows that Keccak's $\rho$ and $\pi$ send to $(x,y,z)$, $(x+1,y,z)$ and $(x+2,y,z)$.

- **Kc1.** For each state row $i$, the following holds. The terms in $q$ and $\mathsf{rc}$ occur only in the seven rows that take a round constant, that in $\mathsf{pd}$ only where padding sets a bit, and that in $R$ only for $i\ge512$.

```math
S[i]+8q=\eta X'[2a-b+c+2\,\mathsf{rc}+2\,\mathsf{pd}]-R[2a-b+c]+2X'[D(x,z)].
```

- **Kc2.** For each row $D(x,z)$, the value $S+8q+16q'$ is twice the sum of $X'$ over twelve rows: the five state bits and the $D$ of column $(x-1,z)$, and the same of column $(x+1,z-1)$.
- **Kc3.** $\mathsf{ph}$ is a bit. The nine constant rows, read as binary numbers, have their fixed values. In the first step these have no round constants below round 24 and no padding, and in the second they mark padding at rounds 95 and 119. The sum of $I$ over the rows of $D$, and of the $W_j$ over rows 1,088 to 1,919, is 0. In the first step $I$ is the padded SHAKE256 block for $`\mathit{tr}\,\Vert\,0\,\Vert\,16\,\Vert\,\mathsf{ctx}\,\Vert\,g`$, followed by 512 zeros. The 32-byte message $g$ has its top two bits zero.

**Lemma KR (the rounds are Keccak's).** Let $O_u$ be $`\chi\pi\rho(X_{u-1})`$, with $`X_{-1}=0`$, cut to 512 bits at the reset, and XORed with the round constant, padding, $I$ and $W_j$ that are due in round $u$. Under the conclusions of Lemmas FC and KL, Kc1 to Kc3 give $X_u=\theta(O_u)$ for $`u<144`$, and $`X_{144}=O_{144}`$.

*Proof.* Each coefficient of $\eta^u$ vanishes in $\mathbb F$. Its terms are integers below $2^{24}$, so it vanishes over $\mathbb Z$. As in Section 0, Kc1 then gives $x_0=b\oplus c$ and $X=O\oplus D$, with $D$ absent in round 144. In the rows of $D$, Kc3 makes $I$ and $W_j$ zero, since it sums nonnegative integers to less than $p$. So Kc2 gives $x_0=0$ and makes $D$ the parity of its twelve rows. The five $X$ and the $D$ of a column have the parity of its five $O$ plus $6D$, so this is the $D$ that $\theta$ prescribes. The numbers that Kc3 fixes are below $2^{190}$, so they fix their bits. In the first step, rounds below 24 stay zero. ∎

So the first step computes $\mu$ and then absorbs four blocks of $`\mu\,\Vert\,\mathbf w_1`$. The second absorbs the other four and the padding, keeps $\tilde c$, and outputs the first block of $\mathrm{SHAKE256}(\tilde c)$. A round takes 3,520 bits, 1,920 small integers and no product.

**The shuffle.** SampleInBall takes signs $`\mathsf{sg}_t`$ from the first 8 bytes of that block. Then, for $t=0,\ldots,59$, it reads bytes until one, $j_t$, is at most $196+t$. It copies coefficient $j_t$ to position $196+t$, and writes the sign at $j_t$. **Kc4** checks this in two parts.

- *Selecting.* For each of the block's other 128 bytes $b$, the prover gives bits $r$ (rejected) and $o$ (over), and a byte $d$. Put $a=1-r-o$. A counter $n$ starts at $-60$, satisfies $2^{10}on=n+256+256r-b-o-d$ at each byte, then grows by $a$, and must end at 0. For each half $\mathsf{nib}$ of the byte, an accumulator grows by $`a\,(15\,\mathsf{acc}+\mathsf{nib})`$, which appends the half if $a=1$. It must end at $`\sum_t16^{59-t}\,\mathsf{nib}(j_t)`$.
- *Swapping.* The challenge is held in four words $S_0,\ldots,S_3$ of 64 base-4 digits, at first zero. From the bits of $j=j_t$, form $s=4^{63-(j\bmod64)}$, and $v$ with $sv=4^{63}$. Split $`s\,S_{\lfloor j/64\rfloor}=\mathsf{lo}+2^{126}y+2^{128}\,\mathsf{hi}`$ into 126, 2 and 126 bits. Then add $`(1+\mathsf{sg}_t-y)v`$ to $`S_{\lfloor j/64\rfloor}`$, and $4^{4+t}y$ to $S_3$.

**Lemma SB (the shuffle is the standard's).** In the second Kec step, Kc4 forces digit $i$ of $(S_0,\ldots,S_3)$ to be 0, 1 or 2 as coefficient $i$ of $\mathrm{SampleInBall}(\tilde c)$ is 0, 1 or $-1$.

*Proof.* Induct with $-60\le n\le68$. The right side of the counter's equation has size below $2^{10}$, so both sides vanish. Then $o=1$ needs $n=0$, and $d=255-b+256r$ forces $r=0$, so $a$ is a bit. While $`n<0`$ we have $o=0$, and $r=1$ exactly when $b>256+n$. Since $n$ ends at 0, the first 60 admissible bytes are accepted, and the accumulators, which are below $2^{240}$, identify them.

If all digits are at most 2, the product $sS$ is below $`2^{254}<p`$. So its split is unique, and $y$ is digit $j$. Digit $196+t$ is still 0, as earlier writes were at lower positions. So the update copies digit $j$ there and writes the sign at $j$, even when $j=196+t$. ∎

Kec's header holds $\mathsf{ph}$, $g$, $\mathit{tr}$, the words $S_0,\ldots,S_3$ and two digests. One, $\mathsf{sd}$, is $`H_{\mathsf{sd}}`$ of the state where the two steps meet, which is $`X_{144}`$ in the first and $I$ in the second. The other, $\mathsf{wd}$, is $`H_{\mathsf{wd}}`$ of the four blocks. The step has 7 Poseidon permutations, 1,072 wires, and 1,247 constraints besides the 1,920 linear ones.

#### 3. The algebra step, the join and the theorem

**Alg** takes two Kec steps as its children. It requires $\mathsf{ph}=1$ in the first and $\mathsf{ph}=0$ in the second, checks that their $\mathsf{sd}$ agree, and reads $\mathit{tr}$ and $g$ from the first. It checks Al1 to Al3, and that the base-4 digits of the second child's challenge are $c^++2c^-$. It recomputes both $\mathsf{wd}$ from its own $\mathbf w_1$, with 512 zeros in the place of $\mu$. It checks Pol for $`\mathsf{kd}=H_{\mathsf{ks}}(H_{\mathsf{kd}}(\mathbf t_1),\mathit{tr})\ne0`$, and that the signed message is $`g=H_{\mathsf{ms}}(\mathsf{msg},\mathsf{ak})`$. The message must include $\mathsf{ak}$, or a signature would count under every policy that lists its key. The output is an OK for one signer, with $\mathsf{need}=t-1\in[0,16)$, $\mathsf{last}=\mathsf{idx}+1$ and a further word $\mathsf{new}=1$.

Since Alg has no child to spare, a separate step, the **signer join**, counts signers. It adds a child with $\mathsf{new}=1$ to another OK with the same $\mathsf{msg}$, continuing a policy or opening a new one as in constraint Cnt, and outputs $\mathsf{new}=0$. So $\mathsf{new}=1$ always means a single witness, at seat $\mathsf{last}-1$, and Lemma CS holds for well-founded trees of these steps.

**Theorem ST (the three steps verify a standard signature).** Take witnesses of two Kec steps and their Alg, where $\mathsf{kd}$ was computed honestly from $\mathsf{pk}=(\rho^\ast,\mathbf t_1)$. They give a collision in $`H_{\mathsf{kd}}`$, $`H_{\mathsf{ks}}`$, $`H_{\mathsf{sd}}`$ or $`H_{\mathsf{wd}}`$, or a signature that FIPS 204 accepts on $`g=H_{\mathsf{ms}}(\mathsf{msg},\mathsf{ak})`$ under $\mathsf{pk}$ and $\mathsf{ctx}$. So, given witnesses, the probability that one of $N$ honest keys is counted toward a policy, on a pair $(\mathsf{msg},\mathsf{ak})$ that it never signed, is at most

```math
\mathrm{CR}+N\,(\mathrm{PRF}+\mathrm{EUF}^\ast).
```

Here CR covers those four hashes and $`H_{\mathsf{ms}}`$, $`H_{\mathsf{pol}}`$ and $`H_{\mathsf{kn}}`$, and PRF covers the derivation of keys from the seed. $\mathrm{EUF}^\ast$ is the advantage in forging ML-DSA-87 with keys made at $\rho^\ast$, after at most $2^{64}$ signatures, counting those in any reruns by the extractor. The attacker may obtain keys and seeds, and a key is honest if neither it nor its seed is ever obtained, reruns included.

*Proof.* All packings are injective on bits. So without a collision, $\mathbf t_1$ and $\mathit{tr}$ are the honest key's, and the steps agree on the state and on the eight blocks $`0^{512}\,\Vert\,\mathrm{w1Encode}(\mathbf w_1)`$. By Lemma KR, $\mu$ and $\tilde c$ are computed as in FIPS 204. By Lemma SB and the uniqueness of base-4 digits, $c=\mathrm{SampleInBall}(\tilde c)$. Lemmas NW and UH give a short $\mathbf z$ and at most 75 hints $\mathbf h$ that recover $\mathbf w_1$. The encoding of $(\tilde c,\mathbf z,\mathbf h)$ decodes to itself, so it is the signature. Guessing the key gives the bound, with no rewinding and with the signer as a black box. ∎

If $\rho^\ast$ is drawn uniformly at setup, $\mathrm{EUF}^\ast$ is at most the advantage against standard ML-DSA-87, plus twice that against key generation's hash as a pseudorandom generator. The reduction takes the challenger's $\rho$ as $\rho^\ast$, and makes the other keys at it. Our $\rho^\ast$ is SHAKE256 of a constant, and treating it as uniform is a heuristic. The argument of Lemma 7(b) in [hidden standard signatures](../signing/hidden-stock-signatures.md) supports it when SHAKE128 and SHAKE256 are independent random oracles. That is only evidence, since Kec computes SHAKE256 in a circuit. As that page remarks, bounds on a first forgery, such as Theorems UF and ST, say nothing about the cost of further forgeries under the same matrix, which $\mathsf{alg}$ fixes forever.

The digest must be honest. Otherwise $\mathit{tr}$ is free, and the steps accept things that FIPS 204 does not. So whoever makes a policy recomputes each $\mathsf{kd}$ from its public key. Keys are derived as in the Poseidon variant, under another text. Since key generation uses $\rho^\ast$ in place of the seed's own $\rho$, a hardware module that imports only seeds cannot hold them. Signing uses fresh randomness and keeps no state.

Occasionally an honest signature cannot be proved, in which case the host asks for a new one. This happens with probability around $3.7\times10^{-7}$ from the extra hint, and at most $2^{-294}$ from a large quotient. Both Kec steps run Kc4, and in one of them 128 bytes are not enough with probability $2^{-86.7}$. The event $g\ge2^{254}$ has probability $2^{-128.9}$, and in that case the wallet rebuilds the transaction.

In the prototype Alg takes the identifier and lanes of Sig. A circuit with both variants would need a second identifier, 25 lanes and 7 more products per child.

#### 4. Costs

[The times below](../../code/systems/lattice-node-design/times/tables.out) assume column pads and no challenge cap, and exclude the slim form. A Kec step runs in 45 ms, Alg in 63 and the signer join in 59.

| Time in ms | Standard variant | Poseidon variant |
|-|-|-|
| Reference payment, new notes: before the signature | 92 (2 steps) | 46 (1 step) |
| The same: after the signature | 289 (5 steps) | 112 (2 steps) |
| A 2-of-3 account: after the signatures | 480 | 166 |

So the standard signature more than doubles the wallet's proving. It adds no bytes on chain, and merging, checking and the sizes of proofs hardly change.

One complete approval on the device comes to 40 Poseidon and some 250 Keccak permutations. For Poseidon we estimate 10 to 20 million cycles. For the signature we take 13 to 18 million, the emulated figure in Section G of [hidden standard signatures](../signing/hidden-stock-signatures.md) for a signer that keeps the matrix in flash. Added up, the approval costs 23 to 38 million cycles. That figure includes a replay or second pass over the signature to catch faults, something the Poseidon variant's 27 to 45 million does not.

**Could each key have its own matrix?** That would remove the last departure from FIPS 204. In a sketch, the 3,584 packed values of $\mathbf A$ travel in a set column of a cached object, and two new lanes multiply them by the transform of $\mathbf z$. We estimate four steps per signature, and about 60 ms more. The difficulty is that $\mathsf{kd}$ must then bind $\mathbf A$. Hashing the matrix takes 326 Poseidon permutations, or 82 to 164 million cycles on the device, and about 10 steps once per key. Proving its expansion instead takes about 300 Keccak permutations, in some 100 steps and 6 s once per key.

#### 5. Tests

[An interoperability test](../../code/systems/lattice-node-design/tests/mldsa_interop.out) cross-checks the signer with OpenSSL 3.5. Across 40 seeds, the two produce identical keys given the same $\rho$, and identical signatures given the same randomness. OpenSSL accepts each of the 102 signatures from our signer under $\rho^\ast$. In the reverse direction, OpenSSL can sign with a key that we export to it, and the three steps produce proofs for all 40 of the resulting signatures. The ledger [runs from start to finish](../../code/systems/lattice-node-design/end_to_end_stock.out) with this variant.

[The attack tests](../../code/systems/lattice-node-design/tests/keccak_attacks.out) drive the prover through 32 false statements on the rounds, the padding, the shuffle, the key and the joins, and the verifier turns each one down. For 24 of them it is possible to delete the checks they fail, and with those checks deleted, all 24 are accepted. The tests do not include the wallet's attack suite, the tests of hiding, non-integer carries, or a prover that lies inside a sumcheck.

## Appendix E. Evidence and sync

Validators forget old nullifiers, so the owner of an old note must prove that none of its past nullifiers was ever recorded. That raises two questions. How can a few recursive steps prove a value absent from a hundred million others? And what does a stateless wallet give away when it fetches the evidence?

### Residue evidence

#### 0. The idea

Residue evidence is a hash table whose hash function is cheap to prove for thousands of values at once. The *class* of a nonzero word is 0 if it is a square, and 1 if not. The *classes of a value* $y$ are those of $`y+R_0,\ y+R_0+1,\dots`$, for an offset $R_0$, and they spell the path to its bucket.

Take the field with 13 elements, $R_0=0$, and the recorded values 1, 2, 4 and 5. The squares go in the bucket $(X-1)(X-4)$, and the others in $(X-2)(X-5)$. To show that 6 was not recorded, we show that it is not a square, and that the second bucket does not vanish at 6. This is convincing if the buckets multiply to the whole set, and no non-square is hiding in the first. One identity rules that out:

```math
(X-1)(X-4)=(X+2)^2-3^2X.
```

At any root $y$, it says that $y$ is the square of $(y+2)/3$.

There is a catch. The polynomial $(X-2)^2$ also has the form $u^2-Xv^2$, with $v=0$. So a value recorded twice can hide on the wrong side, and our steps prove only that a value was not recorded *exactly once*. Consensus supplies the rest, by never recording a value twice in an epoch.

The work comes in three stages. The evidence builder routes each epoch's values to their buckets and gathers the buckets' names in a tree, once for everybody. A sync service, or the wallet itself, then looks up one value in each of a run of epochs, and hashes these values into a sponge. The result is a *segment*, and making it needs no key. Last, the wallet *binds* the segment to its note, by showing that the note's nullifiers hash to the same digest.

#### 1. The norm relation

A step of [the lattice merge proof](../recursion/lattice-proof-node.md) sees six columns: a low and a high one in each child's slot, and its outputs $O_0$ and $O_1$. It can state two polynomial identities among them, $E_0=0$ and $E_1=0$, whose coefficients are *messages* that its rule sets. To multiply two buckets and split the product, we need three identities and room for four witness polynomials. The *norm relation* is the change to the fold that provides them.

The witnesses go in the low columns. In slot $`J\in\{0,1\}`$, the even and odd words are read as polynomials $u_J$ and $v_J$ of degree below 2,048. New messages $N$, $K_1$, $M_0$ and $M_1$ displace six monomials of $E_0$, which rules must no longer use. With $P_0$ a polynomial of low degree that $E_0$ already contains, we add $N(P_0(v_0^2-1)-u_0^2)$ to $E_0$, and put

```math
E_2=K_1O_1-N(u_1^2-5P_0v_1^2).
```

The verifier tests $E_0+\tau E_1+\tau^2E_2=0$ at $X=\eta$, for challenges $\tau$ and $\eta$. Taking $N=1$ and $P_0=X+R$, a rule can make $E_0$ and $E_2$ state the two *norm identities*

```math
k_bO_b=u_b^2-m_b(X+R)v_b^2,\qquad m_0=1,\quad m_1=5,
```

for scalars $k_0$ and $k_1$. Since 5 is not a square in our field, $y+R$ has class $b$ exactly when $m_b(y+R)$ is a nonzero square.

That leaves only the high column for the child's polynomial, which may be either of the two that the child output. An existing flag $F_L$ frees the low columns, and $M_J$ makes the choice. A slot is linked to its child by one linear equation, which evaluates commitments at $\eta$. Let the weight $w_a$ read both of the child's commitments and $w_l$ only the low one, and let $`C_{\mathsf{lo}}`$ and $`C_{\mathsf{hi}}`$ be the values of the slot's own. The link reads the child with weight $w_a-F_Lw_l+M_J(2w_l-w_a)$, and equates the result to

```math
(1-F_L)\,C_{\mathsf{lo}}+\big(\eta^{256}+M_J(1-\eta^{256})\big)\,C_{\mathsf{hi}}.
```

So that a polynomial has the same name in either column, the second half of the digest key $B$ repeats the first. The whole change costs 45 wires, 18 constraints and 128 bytes.

**Lemma NR (norm relation).** Suppose that the conclusion of Theorem C″ for our fold (Appendix G (slim form), Section 3) holds for the step. In any step but a masking step, the extracted columns satisfy $E_0=E_1=E_2=0$ in $\mathbb F[X]$. Suppose also that child $J$ is present and its slot is linked ($f_J=1$, and $`\mathsf{ul}_J=0`$ for the flag of Lemma UL in Appendix H). At $(F_L,M_J)=(0,0)$ the slot holds both of the child's columns. At $(1,0)$ its high column is the child's high one, at $(1,1)$ it is the child's low one, and in both cases its low column is free.

This is clauses Q and U of the theorem in Appendix G (slim form), Section 3. The values of $u_J$ and $v_J$ at $\eta$ join the row sumcheck under their own powers $g^{16}$ to $g^{19}$ of the batching challenge, and the degree in $\tau$ rises to 2, which adds $5/p$ to the error. The fourth case, $(0,1)$, is unsound, and the constraints common to all rules do not exclude it. Each rule must, and ours do: the flags are tied to the rule, and the three rules that set $M_J$ make it $F_L$ times a bit (the duties of a rule, in the same section). A masking step applies no rule, so no rule ties the flags there. Its link ignores $F_L$ and $M_J$ and ties both of the child's set commitments to the step's own, and the values of $u_J$ and $v_J$ have weight 0 (the link SLINK and clause M there). Clause B there covers hiding, under its hypotheses. A digest reads only one commitment, so a collision under the repeated key is a short kernel vector of one half.

#### 2. Steps

Recall from rule K5 that consensus cuts an epoch's values into chunks of at most 3,712, and names each chunk's monic polynomial. It hashes the names into a chain from $`H_{\mathsf{op}}(j)`$ to $c_j$, whose links we call *ticks*, and into a tree with root $r_j$. The epoch closes with $`T_j=H_{\mathsf{ec}}(T_{j-1},j,c_j,H_{\mathsf{leaf}}(\mathsf{bk},r_j))`$.

None of [these steps](../../code/systems/lattice-node-design/node/steps_sync.h) knows the true $T_j$. Each works with claimed words $T'$ and $T$, for the states before and after the epochs that it covers. Only the spend compares the last $T$ with its anchor.

**The builder's steps.** A *parcel* (PCL) has an epoch $`j<2^{20}`$, an offset $R_0$ and two columns. Each column comes with a range $(\alpha,\beta)$ of the chain, a depth $d$, and a string $\pi$ of $d$ classes, written as an integer. It is meant to hold the values of that range whose classes begin with $\pi$. The three steps on parcels keep their slots linked.

- *Ingest* names up to two chunks and ticks the chain over them. Its output $O_0$ is a chunk, or 1 with an empty range. Without a child, $O_1$ is the next chunk or 1. These have $d=\pi=0$. With a child, $j$ and $R_0$ are the child's, and $O_1$ is $O_0$ times one of the child's columns, whose range it extends and whose $d$ and $\pi$ it keeps.
- *Route* takes a column $q_L$ from one parcel and optionally a column $q_R$ from another. They must have adjacent ranges and equal $j$, $R_0$, $\pi$ and $`d<32`$. It checks $O_0O_1=q_Lq_R$. To split, it checks both norm identities at $R=R_0+d$, with $k_0k_1\ne0$, and gives $O_b$ the depth $d+1$ and the string $2\pi+b$. Otherwise $O_0=1$, with an empty range, and both columns keep $d$ and $\pi$. Apart from that empty range, each output column has the joined range, and the output keeps $j$ and $R_0$.
- *RouteStore* is Route on a whole epoch: $`\alpha=H_{\mathsf{op}}(j)`$ and $`T=H_{\mathsf{ec}}(T',j,\beta,\cdot)`$. It outputs a TREE for the position $(d,\pi)$, whose two branches are the names of $O_0$ and $O_1$. Without a split, both are the name of $O_1$.
- *TJoin* joins trees at the sibling positions $2\pi$ and $2\pi+1$, with $`\pi<2^{32}`$ and equal $j$, $T'$, $T$, $R_0$ and $d\ge1$. A missing sibling becomes the empty word $`z=H_{\mathsf{empty}}(0)`$, and clears the tree's flag $\mathsf{full}$.
- *Pair* puts two trees of depth 0 in one header. Their epochs are consecutive, and the first one's $T$ is the second one's $T'$.

The tree is quaternary, with two classes to a level. So a TREE at odd depth carries two words, and one at even depth carries $`H_{\mathsf{node}}`$ of four. RouteStore at even depth enters each name twice.

**Segments.** A SEG covers the epochs $`e_0\le j<e_1`$. It holds $T'$, $T$, the first epoch's closing word $\mathsf{mid}$, and the state of a sponge. *Seg* starts a segment, or extends one, with a tree of depth 0 that continues its epochs and its chain. For a witness $y$ it proves 32 classes $b_i$ at the tree's offset $R_0$, by exhibiting $s_i$ with $`s_i^2(y+R_0+i)=m_{b_i}`$. It follows a prefix of them down at most 16 levels, to the name of an output column $O$, and checks $O(y)\ne0$. Then it adds $y$ to word $j\bmod4$ of the sponge, permuting first if this begins a further group of four. With a PAIR it reads an even epoch and the next, one in each output column.

**Notes.** A NOTE holds $\mathsf{cm}$, $\mathsf{mk}$, $e_0$, the next epoch $e$, a word $T$ and a flag $\mathsf{ok}$. While $\mathsf{ok}=0$, it also holds a sponge state, and the digest and end $e_1$ of the segment that it is binding.

- *NoteInit* starts a note from a segment that begins at $e_0$. It shows that $\mathsf{cm}$ is a root of a named chunk, with a path to a root $r$ such that $`\mathsf{mid}=H_{\mathsf{ec}}(T',e_0,\cdot,H_{\mathsf{leaf}}(\cdot,r))`$.
- *Old* instead shows that $\mathsf{cm}$ is a root of any bucket in a tree whose $T$ is $\mathsf{mid}$.
- *Bind* continues a NOTE. It takes a new segment exactly when $\mathsf{ok}=1$, and that segment must begin at the note's $e$ and $T$.

All three then absorb up to $g$ groups of four nullifiers. Let $`e^*=e-(e\bmod4)`$. Bits $`t_0=1,t_1,\dots,t_{4g-1}`$, with sum $L$, mark the epochs from $`e^*`$ on. Each group adds its marked $`\mathsf{nf}_j`$ with $j\ge e$ to the sponge, and permutes. To output $\mathsf{ok}=1$, the step needs $`e^*+L=e_1`$, and word 0 after the last marked group must equal the segment's digest, which is word 0 of its permuted state. To output $\mathsf{ok}=0$ it needs every bit set, and keeps the state. NoteInit and Old start at $e=e_0$. The output has the epoch $`e^*+L`$, and the last $T$ of the segment that it binds.

#### 3. Proofs

We take the witnesses as given, and assume that they exhibit no collision. That means none within a tag at equal lengths, none between the tags st and op or among node, name and empty, and no two polynomials under one name.

**Lemma Gr (norms).** (a) Let $r_i^2=m(y_i+R)$ for $i=1,\dots,n$, and write $\prod_i(Y-r_i)=U(Y^2)+YV(Y^2)$. Then $u=U(m(X+R))$ and $v=V(m(X+R))$ satisfy

```math
u^2-m(X+R)v^2=(-m)^n\prod_i(X-y_i).
```

(b) Let $kq=u^2-m(X+R)v^2$ with $k\ne0$. If $q(y)=0$ and $m(y+R)$ is not a square, then $(X-y)^2$ divides $q$.

*Proof.* Part (a) is Graeffe's identity. Multiply the product by its value at $-Y$, and put $Y^2=m(X+R)$. Each pair of factors gives $(Y-r_i)(-Y-r_i)=r_i^2-Y^2=m(y_i-X)$. For (b), the equation $u(y)^2=m(y+R)v(y)^2$ would make $m(y+R)$ a square unless $v(y)=0$. So $X-y$ divides both $u$ and $v$, and its square divides $kq$. ∎

The rest is an induction with one invariant for each type. The invariants are deliberately weak. A malicious builder may scale a polynomial or keep stray values in it. It only must not invent a root, or lose a simple root that belongs there.

**Parcels.** *Ticks of epoch $j$ lead from $\alpha$ to $\beta$, and $`\pi<2^d\le2^{32}`$. Let $P$ be the product of the polynomials that those ticks name. If $P\ne0$, then the column divides $P$, and vanishes at every simple root of $P$ whose first $d$ classes exist and spell $\pi$.*

Products keep this, since a simple root of $PP'$ is a simple root of one factor. For a split, let $y$ be a simple root of $P$ with classes $\pi$ and then $b$. It is a simple root of $O_0O_1$, and $`m_{1-b}(y+R_0+d)`$ is not a square. Lemma Gr(b) keeps it out of $`O_{1-b}`$, so it is in $O_b$.

**Trees.** *The word $T$ closes a chain of ticks from $`H_{\mathsf{op}}(j)`$, with product $P_j$, and the tree's words are good.* A word is *good* at a position if it is $z$, or $`H_{\mathsf{node}}`$ of four words that are good at the positions below, or the name of a column that meets the parcel invariant over the whole chain, for a prefix of that position.

RouteStore gives this directly. In TJoin, equal words $T$ give equal ticks, by unrolling the chain, and the range check on $\pi$ makes the positions true siblings. So if $P_j\ne0$, any path to a name ends at a divisor of $P_j$. If the path follows the classes of $y$ and that divisor does not vanish at $y$, then $y$ is not a simple root of $P_j$.

**Segments.** *Calls of $`H_{\mathsf{ec}}`$ for the epochs $`e_0\le j<e_1\le2^{20}`$ lead from $T'$ through $\mathsf{mid}$ to $T$. The sponge has absorbed one $y_j$ for each, with zeros elsewhere in its groups. If $P_j\ne0$, then $y_j$ is not a simple root of $P_j$.*

This follows from the invariant for trees, because $`s_i^2(y+R_0+i)=m_{b_i}`$ shows that $y+R_0+i$ is nonzero and has class $b_i$.

**Notes.** *If $\mathsf{ok}=1$, then $T$ ends such a chain for the epochs $`e_0\le j<e`$. The commitment is a root of a chunk or bucket named under its first link. For each of these epochs with $P_j\ne0$, the nullifier $`\mathsf{nf}_j`$ is not a simple root of $P_j$.*

One constraint makes the marked epochs a prefix: twice the sum of the bits' partial sums must be $L(8g+1-L)$. That is the maximum at weight $L$, and only the prefix attains it. Every step checks $`e<2^{20}`$, so $`e^*+L=e_1`$ holds over the integers, and a run that overshoots $e_1$ can never finish. The two sponges therefore absorb the same number of groups, and equal digests give $`y_j=\mathsf{nf}_j`$. No other step makes a NOTE, except that Id and Drop copy one, and its pending words are 0 when $\mathsf{ok}=1$.

**Theorem SN (synced notes).** Given witnesses with no collision, let a NOTE have $\mathsf{ok}=1$, and let its $T$ be the ledger's $`T_{e-1}`$. Then $`\mathsf{cm}\in\mathsf{Base}_{e_0}`$, and for $`e_0\le j<e`$, the nullifier $`\mathsf{nf}_j`$ does not occur exactly once in $`\mathsf{Base}_j`$.

*Proof.* Unrolling $`H_{\mathsf{ec}}`$ shows that every $T_j$ and $c_j$ is the ledger's, and so is $`r_{e_0}`$. Unrolling the ticks does the same for the names, so $P_j$ is the monic polynomial of all of $`\mathsf{Base}_j`$. A leaf under $`r_{e_0}`$, at its fixed depth, is a chunk's name or $z$, and $z$ is no name. So a chunk that NoteInit shows is one of the ledger's. A bucket that Old shows lies in a tree whose word is $`T_{e_0}`$, so the tree's ticks are the ledger's for $e_0$. By the invariant for trees the bucket's column divides $`P_{e_0}`$, which is monic and hence nonzero. Either way a root of the column is in $`\mathsf{Base}_{e_0}`$. Now apply the invariant for notes. ∎

The results of this section are proved in [Lean](../../lean/systems/lattice-node-design) for the model of Appendix B. There, Lemma Gr appears as `norm_exists` (that $u$ and $v$ exist, with half the degree) and `norm_side`; the four invariants appear as `Col.sound`, `Tree.sound`, `Seg.sound` and `NoteD.sound`; and the theorem is the $\mathsf{ok}=1$ case of `NoteD.sound`. In that model the invariants are stated only for words on the ledger's own chains, one epoch and one nullifier are handled at a time, and there is no PAIR. The prefix constraint and the sponge's layout are covered by separate lemmas, `prefix_test` and `Lazy.digest`.

Can a nullifier occur twice? Suppose that every recorded value is a proved or recomputed output of $`H_{\mathsf{nf}}`$ or $`H_{\mathsf{cm}}`$. Barring a collision within or between those, both copies come from spends with the same $\mathsf{mk}$. The two spends then share their second tachygram, and rule K4 refuses the later one. So "not exactly once" means "absent" (`Accepted.sqf` and `fact_root` in Lean).

Without that supposition our design would allow a double spend. An attacker could record its own nullifier unproved, spend the note in the same epoch, and later build a tree that hides both copies. A chain that records unproved values must therefore refuse every value, proved or not, that is already in $`\mathsf{Base}_j`$, and keep that set until the epoch closes.

**When evidence is missing.** A value with $y+R_0+i=0$ for some $`i<32`$ cannot pass Seg, which for a random offset has probability $32/p$. And if more than 4,095 values share all 32 classes, they fit in no column, so the tree has a hole and $\mathsf{full}=0$. Neither affects soundness, and no step checks the offset. To keep attackers from aiming at these cases, the offset is $H(T_j)$ or stays secret until the epoch closes, and wallets check both it and the flag (rule FX2 below).

**What a segment shows.** A service drops the buckets from a segment before releasing it. The header depends only on the chain and the list of values, but its sponge state can show values of the list in the clear. So a segment is as secret as its list, and travels encrypted.

#### 4. Costs

Route handles 7,424 values in about 65 ms, after 25 ms of finding square roots and multiplying out the witnesses.

The builder's steps are laid out as a butterfly network. An epoch of $n$ values fills $m=n/7{,}424$ parcels, and each of the $d=\log_2 2m$ levels routes all $m$ of them. Ingestion and the tree raise the total to $m(d+2)-1$ steps if $m$ is a power of two and chunks are full, and to as much as 35% more for other $m$. Chunks that are not full can need more: 36% at 100 transactions per second, and 3.6 times as many steps at one. [A run on 59,392 values](../../code/systems/lattice-node-design/models/builder_run_times.out) finishes in 47 steps and 3.7 s. For entire epochs, [a simulation](../../code/systems/lattice-node-design/models/builder_network.out) tallies the steps of the prototype's builder and costs them at the times seen in that run. The reference payment records four values.

| For one epoch | 100 transactions per second | 50,000 |
|-|-|-|
| Builder's steps | $3.8\times10^5$ | $2.2\times10^8$ |
| Builder's time per payment | 1.0 ms | 1.2 ms |
| Builder's time in all | 8.3 core-hours | 210 core-days |

A secret offset lets all but $5.9m$ / $3.0m$ steps run while the epoch is still open. The steps left over route the final block's chunks, name the buckets and build the tree. Setting $R_0=H(T_j)$ forces all the steps into the $E-G$ blocks that follow the epoch's close. All validators do is name the chunks, at around 1.6 µs a value.

Running Seg on a PAIR for one note costs 35 ms per epoch, and a bucket with its path is around 120 kB in size. A year spans 103 epochs, which puts its segment at 52 steps. Binding costs far less, because one permutation yields four nullifiers. NoteInit covers at least 61 epochs and Bind 97, which means two steps are enough to bind a year.

#### 5. Tests

A [program](../../code/systems/lattice-node-design/tests/sync_attacks.out) takes every check in these steps and looks for a single edit of an honest call that breaks it. For up to two checks on each line of source, it then forces the prover to run on the edited call. The verifier rejects all 117 false witnesses. Eighteen of them break a link to a child, which has no switch. For the other 99 the checks in question can be deleted, and 95 then pass verification. The last four, in Route and RouteStore, also break an identity on sets. Checks that no edit breaks are listed in the output. The Lean development contains a counterpart to the Section 0 catch: a value recorded twice can be kept out of either side of a split (`Repeat.neither`), and so pass as absent (`sqf_needed`).

#### 6. Alternatives

Norms of $k$-th powers should route by $\log_2k$ bits at a time. With one grand product at a challenge hashed from the tree's root, we estimate that they would take fewer steps. But that puts another random oracle inside the relation, and routing already costs only 1% to 2% as much as aggregation.

### Windows and sync

#### 0. The idea

A wallet that asks a server about a nullifier must be sure that the same nullifier will not turn up in one of its transactions. A stateful wallet can remember what it has asked and what it has shown. A stateless wallet cannot, so we let the calendar keep the two apart.

Take epoch 7. Only versions of epochs 6 and 7 show $`\mathsf{nf}_7`$, and they all expire by the end of epoch 7. Only versions of epoch 9 and later need evidence about it. So nearly all of epoch 8 is free. Wallets look up $`\mathsf{nf}_7`$ in the middle of it, when it is too late to mine any version that shows it.

This protects mined versions, but not dropped ones, which a server may have seen in the mempool. Of the ways to sync that we compare, only reading whole files makes [a wallet's reads independent of its secrets](../../goals.md#z24). Even that needs fixed waits and a cap on the number of notes.

We work with *rule FX*, the prototype's variant of the specification. It lets a deadline lie up to two epochs past expiry, and uses fresh pads in place of rule TK's codes. The proposition at the end of Section 4 carries the theorems over to the specification. Throughout, $\mathsf{fin}=128$ bounds the depth of a reorganization, and an epoch records $n=1.23\times10^8$ / $6.1\times10^{10}$ values.

**Assumption JP (joint pseudorandomness).** The hashes of one note's secrets are jointly pseudorandom under any one of $\mathsf{nk}$, $\mathsf{rcm}$ and $\mathsf{bl}$, and so are the values derived under $\mathsf{mk}$. This holds jointly for all notes and addresses that share a key, with their other inputs chosen by the attacker, and for all keys of a run at once.

One note would not be enough: an account's notes share $\mathsf{nk}$, and notes to one address share $\mathsf{bl}$, so a hybrid over notes could not compute the hashes of the others. For an ideal $H$ the error is of the size of $`\mathrm{PRF}_H`$ in Appendix B, Section 6, which gives 214 classical and 107 quantum bits for $2^{40}$ notes. JP is not a standard assumption. It asks $H$ to behave as a random oracle would, and only privacy uses it.

#### 1. Rule FX

Rule FX is K3 to K5 with one more parameter, a *lag* $l$ with $2G\le l\le E$. The lag is the time that builders get. Validators pay for it by keeping the entries of epoch $j$ in $\mathsf{Fwd}$ through height $\mathsf{cl}(j)+l$. A version with expiry $x$ has the epoch $e=\lfloor x/E\rfloor$, and is mined at a height $t$ with $`x-G<t\le x`$. Its spends show $`(\mathsf{nf}_e,\mathsf{nf}_{e+1})`$, and prove that $e\ge e_0$ and that $`\mathsf{nf}_j\notin\mathsf{Base}_j`$ for $`e_0\le j<z(x)`$. Here $z(x)=e-1$ if $`x\bmod E<l`$, and $z(x)=e$ otherwise. The specification and the prototype take $l=E$. Five clauses complete the rule.

- **FX1 (deadlines).** Facts have $`0\le\mathsf{dl}-x<2E`$. The default anchor and expiry are those of Appendix A, Section 9, and the default deadline is 1,152 blocks past the expiry at Build. Hosts refuse $\mathsf{dl}\ge\mathsf{tip}+G+2E$, and never renew past $\mathsf{dl}$.
- **FX2 (files).** A header commits to the anchor and the stream of the block before it. The offset $R_0$ is $H(T_j)$, or the hash of a seed that stays secret, with the parcels, until the epoch closes. A file is *complete* if every string of classes leads to a bucket within Seg's path, the buckets partition $`\mathsf{Base}_j`$, and each is monic, is canonically encoded and passes test CI.
- **FX3 (inclusion).** A wallet proves inclusion by NoteInit, from the chunk that it saw in the stream and the names that everyone reads. So it never asks for a commitment's bucket.
- **FX4 (reads).** Nothing about epoch $j$ is asked before $\mathsf{rd}(j)=\mathsf{cl}(j)+l/2$. A note is *live at* $j$ if $e_0\le j$ and it is unspent at $\mathsf{rd}(j)-\mathsf{fin}$.
- **FX5 (padded ages; an option for mode H of Section 4).** A segment may start before the note's birth. Bind then absorbs free words for $`j<e_0`$, and follows the chain of $T_j$ from $e_0$. It must start from the sponge's initial state. Since the permutation can be inverted, a state supplied as a witness could reach any digest.

Theorems E1 to E3 are given witnesses, on one chain with no upgrade, and outside the collision event $\mathsf{Col}$ of Appendix B.

**Theorem E1 (the window).** Under rule FX:

- (a) No $`\mathsf{Base}_j`$ has a repeat. In particular, a note $(\mathsf{cm},e_0)$ is created only once.
- (b) A note is spent at most once.
- (c) No version that shows $`\mathsf{nf}_j`$ in a pair is mined after $\mathsf{cl}(j)$, and no block needs evidence for epoch $j$ before $\mathsf{cl}(j)+l-G+2$.
- (d) A true fact stays true at later anchors, so lifts are sound, even across the end of an epoch.

*Proof.* (a) A commitment fixes its $\psi$, and a nullifier fixes its $\mathsf{mk}$. So two equal values in one epoch come with equal $`\mathsf{tg}_1`$ or are both a $`\mathsf{cm}_F`$, and the second meets $\mathsf{Fwd}$, since it is mined by $\mathsf{cl}(j)$. A mint's $\psi$ is unique by its height and place.

(b) Take two spends in chain order, with epochs $e_1$ and $e_2$, both at least $e_0$. Since $`x_1<t_1+G\le x_2+G`$, we have $e_1\le e_2+1$. If $`e_1<z(x_2)`$, then $`T_{e_1}`$ lies under the second anchor, and no later block adds to that epoch. So $`\mathsf{nf}_{e_1}\in\mathsf{Base}_{e_1}`$, and the second fact is false. If $e_1=e_2-1\ge z(x_2)$, then $t_2\le\mathsf{cl}(e_1)+l$, and the second $`\mathsf{tg}_0`$ meets the first $`\mathsf{tg}_1`$ in $\mathsf{Fwd}$. If $e_1=e_2$, then $`\mathsf{tg}_1`$ repeats. If $e_1=e_2+1$, then $t_2\le\mathsf{cl}(e_1-1)$, and the second $`\mathsf{tg}_1`$ meets the first $`\mathsf{tg}_0`$ in $\mathsf{Bw}$.

(c) A version that shows $`\mathsf{nf}_j`$ has epoch $j-1$ or $j$, and $t\le x$. One that needs the evidence has $x>\mathsf{cl}(j)+l$, and $t>x-G$.

(d) The epoch is read from $x$, and the rest of a fact is monotone in the anchor. ∎

For $l=E$, parts (a), (b) and (d) have Lean proofs: `Ledger.uniq`, `Accepted.no_double_spend` and `Chain.spend_mono`. [A model of the ledger](../../code/systems/lattice-node-design/models/ledger_model.py) goes through all pairs of spends of one note, with small constants and at the edges of full-size epochs. Under the rule it finds no double spend. Under each of four small changes it finds some: subtracting one from $z$, keeping $\mathsf{Fwd}$ or $\mathsf{Bw}$ for one block fewer, omitting the test $e\ge e_0$, and recording values under the epoch of their block.

**Theorem E2 (recording and credit).** (a) Take a nullifier of an honest note, or a tachygram or $`\mathsf{cm}_F`$ of a pending honest version. It appears in a pair or as $`\mathsf{cm}_F`$ of an accepted version only if the policy of that note or position has signed a mask that covers it there, or a signature was forged.

(b) Let a wallet credit an output when it opens under $\mathsf{ivk}$, with $\psi$ equal to its $`\mathsf{tg}_1`$, its $a_F$ or the mint's $\psi$, and let credit be keyed by $(\mathsf{cm},e_0)$. Then a credited note shares no evaluated nullifier with another note. It can be spent, whatever the payer holds short of the spend keys, if no signature is forged, files are complete, the pool is solvent and proving is not refused (hypothesis RF of Section 4). The exception is an offset with $`\mathsf{nf}_j+R_0+i=0`$. For a random hash this has probability at most $32Qq/p$, where $Q$ counts the notes, created or not, whose nullifiers anyone evaluates, and $q$ counts the candidates $(j,R_0)$.

*Proof.* (a) A value opens under only one tag. A nullifier opens to $\mathsf{mk}$, and so to $\mathsf{cm}$, $\mathsf{pk}$ and $\mathsf{ak}=\mathsf{au}$. A pad opens to $(\theta,\mathsf{au})$, and a commitment fixes its $\psi$, which is a pad or $a_F$. The bundle fact says that every opened $\mathsf{au}$ has signed. (b) By Theorem E1(a) the note has its own $\mathsf{mk}$, and by (a) nobody else can record its nullifiers. ∎

The Lean proof of (a) consists of `authority_nullifier`, `authority_output` and `authority_change`. For shared nullifiers, `Nf_mk` and `note_mk` show that two notes with a nullifier in common have the same words $\mathsf{cm}$ and $e_0$, and `main_nf_disjoint` shows that two such notes on the ledger are one output.

If a reorganization makes a payment be renewed across the end of an epoch, its outputs get a new $e_0$. That invalidates any approvals to spend them, but loses no funds.

**Theorem E3 (lifetimes).** (a) No stamp that holds a root $d_i$ or $f$ of a version is accepted after its expiry $x$, however it was merged, lifted or cut. If the version's facts are true, no version of its bundle is accepted after the least deadline in its descriptors, which is below $x+2E$.

(b) If hosts keep FX1, an approval that covers a spend or $a_F$ has finally run or finally died after $G+2E+\mathsf{fin}$ blocks. That is 7.3 days, or 1,408 blocks if hosts never exceed the default deadline.

(c) Take versions of two honest builds with fresh randomness, whose epoch numbers differ by at least 2. Except with negligible probability, they share no tachygram or descriptor.

*Proof.* The roots $d_i$ and $f$ hash $x$, and their facts open the descriptors, which fix the deadlines. That gives (a), and FX1 then gives (b). In (c) the blinders are fresh, and the nullifiers shown belong to different epochs. ∎

Lean proves that no version is accepted after a deadline in its descriptors, as `Ledger.deadline` for spends and `Ledger.fee_cap`, which bounds both the height and the fee, for the fee slot. The bound $x+2E$ comes from FX1, of which the Lean model keeps only the half $x\le\mathsf{dl}$. The root $b$ holds no expiry, so a cut to $b$ alone outlives $x$. That is what lets one signature serve a renewal. Who else can renew is the subject of Theorem V of Appendix B. Part (b) tells a restored wallet how long to wait before paying again, though it cannot know what a clone or a lying host has done. Part (c) is healing: under JP the later nullifiers look unrelated to the earlier ones, unless the observer can compute $\mathsf{mk}$. Transparent data and $\mathsf{vbal}$ may still repeat.

**Upgrades.** Theorem E1(b) needs only $G\le E$, but sync needs more. Above all, a default renewal must expire before the wallet asks about the epoch of the version that it renews, or it can link a session in mode C to a mined version. With FX1's defaults this takes $l\ge2{,}560$, and so $E\ge2{,}560$.

Only at the start of an epoch may the constants $E$ and $l$ change, as for $E$ in K8. The window must then be taken from the closing heights, and the entries of epoch $j$ must use the lag of epoch $j+1$, just as $\mathsf{rd}(j)$ does. With these rules in force, the model finds no double spend across a change of $E$ or $l$. Double spends do appear if the window is computed from $E$ after $E$ has dropped, if $l$ goes up in the middle of an epoch, or if the entries of epoch $j$ use the lag of epoch $j$ itself.

#### 2. What rule FX gives

With mode W, rule FX meets these of [our goals](../../goals.md), several only in part.

| Goal | What holds |
|-|-|
| [No double spend](../../goals.md#r2), and [one source of conflict](../../goals.md#z11) | Versions that share an input exclude each other, although a note has many nullifiers |
| [Consensus makes notes unique](../../goals.md#r42), so there is [no faerie gold](../../goals.md#r11) | Theorems E1 and E2. A note survives a reorganization if the same version is mined again, but a renewal or a mint may change it |
| [Nobody else can burn or block a note](../../goals.md#z14) | Theorem E2. Co-signers, holders of its transparent inputs and a host with a later approval can kill a pending version |
| [Credited notes are spendable](../../goals.md#z15) | Theorem E2(b), given the files, at a cost that grows with age |
| [Witnesses are caches](../../goals.md#z17), and [age stays hidden](../../goals.md#r17) | Given trees by $\mathsf{rd}(j)$, the wait and one $\mathsf{vk}$. A new note waits 11 to 18 blocks. A reorganization can kill versions that survive only under a block proof |
| [Building needs no memory](../../goals.md#z26), [defaults are public](../../goals.md#z31), and [one approval has one effect](../../goals.md#z28) | A txid runs once. Its expiry, pairs, anchor and fee, up to the cap, are unsigned |
| [Expiry is certain](../../goals.md#z30), and [proofs can be made again](../../goals.md#r7) | A version dies within $G$ blocks, but its approval lives to $\mathsf{dl}$. A payee knows only that this is under $2E$ blocks (7.1 days) past expiry, or $\Lambda$ in the specification |
| [Quick spends, and crossing a boundary](../../goals.md#r25) | A note needs no evidence for one to two epochs, but its wallet must still wait for late files. The end of an epoch cuts no version short |
| [Validators prune](../../goals.md#r30) to [a window](../../goals.md#r31) | 7.9 GB / 3.9 TB, or 4.9 GB / 2.5 TB at $l=E/4$ |

Longer epochs trade a larger window and slower healing for fewer reads. With epochs of 8,192 blocks and a lag of 4,096, we compute 11.8 GB / 5.9 TB, and 51 reads per note and year in place of 103.

#### 3. What is forced

Could a cleverer protocol avoid both the leak and the large download? Five lower bounds narrow the search. All but the second come from [the barriers to stateless sync](../sets/memoryless-sync-barriers.md), each in a model defined there. Say that a lookup fails to clear an unspent note with probability at most $\varepsilon$, and clears a spent one with probability at most $\eta$. Let $\delta'$ be the server's advantage in telling the wallet's unrecorded nullifier, which a dropped version may have shown, from a fresh value.

- **F1 (clear requests link).** Let a stateless wallet be able to pay at every tip, and look up values in the background and in the clear. Then its session can be tied to a mined transaction, however the values are split between those recorded and those looked up, as long as versions show some of the latter (Theorem S there). Rule FX removes case (a) of that theorem, in which no version is dropped, and protects default renewals if $l\ge2{,}560$. Races between versions and late retries still link. Whole files, private retrieval and asking only at payment time lie outside this *lookup model*.
- **F2 (a server that can answer can test).** Suppose that the request does not depend on the epoch's file or its digests, and that the server computes the verdict. Then $\delta'\ge1-\varepsilon-\eta$. For the server can plant the candidate in its own copy of the file and answer again. If the candidate is the wallet's value, the note is now cleared with probability at most $\eta$. If it is fresh, the note is still cleared with probability at least $1-\varepsilon$. Outside this are a hidden verdict, at $O(n)$ work per value, a verdict by holders of the wallet's keys, and requests bound to the digests (Theorem 3 there, a sketch).
- **F3 (healing costs reads).** In the lookup model, healing within a time $h$ takes at least $T/h-1$ reads for a note of age $T$ (Theorem R there). For two epochs that is 51 per year, and we pay 103.
- **F4 (volume shows floods).** Assume, in the statistical flood model, that $\varepsilon$ and $\eta$ are small and that a session with no notes usually sends fewer than $M'$ bits and receives at most $n/579$. A payer who sends $M'$ notes to an address can then learn from the volume whether they reached the wallet. Since the payer picks $M'$, any volume that hides this is of order $n$ (Proposition F of that page).
- **F5 (private reads are long).** Let a wallet see nothing of an epoch but what it downloads, read each epoch separately, and face a server with unlimited computation. If $1-\eta>\varepsilon+\delta'$, it downloads on average at least $`d(1-\eta\,\Vert\,\varepsilon+\delta')`$ bits for each entry that an independent owner files, where $d$ is the binary divergence (Theorem 1(d) there). At $\eta=\delta'=0$ that is $\log_2(1/\varepsilon)$. It could accept false hits at rate $\varepsilon$, and settle them by later reads in the clear. But to hide a note's age on a chain of $T$ epochs, those reads must average at least $T\varepsilon$ even for a new note.

#### 4. Modes

A *session* takes a wallet over a range of heights, from its cache's height to the tip. The attacker chooses the start, since it can roll the cache back. In both modes the wallet reads the range's headers, whole bodies and chunk names, and the TREE of each epoch whose $\mathsf{rd}(j)$ lies in the range. So it knows exactly which of its notes are spent, without asking (Lemma I of the barriers). It reads at a pace fixed by the range and the mode, and never lets a read wait for work on its notes. Its buffers and refetches also follow profile W of the barriers. In both modes it waits to pay until the trees and files of all $`j<z(x)`$ have been served, whatever its inputs. Appendix A, Section 8 gives the rules.

**Mode W** must guard against selective failure. A builder could spoil one bucket, and watch for the wallet that stops paying or asks again. So the wallet tests that the whole file is complete, whichever buckets it needs. Two of the tests use private randomness: one compares the product of the buckets with the streamed values at a secret point, and one checks the commitments. A wallet that has buffered the streamed values can instead download a class label for each, and rebuild every bucket.

A bucket could also be shaped to make the blinding step refuse. So named columns must pass test CI, and never reach that step. *Hypothesis RF* is that there is then no refusal that a retry cannot cure. Theorem RF of Appendix C says how far this is proved.

**Mode C** sends a list for each note unspent $\mathsf{fin}$ blocks below the tip, and for each decoy. The list holds $`\mathsf{nf}_j`$ for the epochs $j\ge e_0$ that the session reads. The wallet gets a released segment for each list, and gives one verdict on them all. On failure it turns to the next service in a fixed order, or to mode W.

Some leakage is common to both, and we call it $L_0$. It consists of the public parts and release times of versions, which of their values are equal, whether each Build succeeds, and the time, range and mode of each session. In mode W the mode includes whether a file is read whole or as class labels.

**Theorem E4 (privacy of sync).** Let servers, builders, miners and payers pool their views. They may restore, clone and roll back wallets, drop versions, reuse addresses, and feed wallets valid chains that agree to depth $\mathsf{fin}$. No key of a wallet is revealed, $\mathsf{hk}$ included, and neither is the view of its provers. A restored or cloned wallet draws fresh tapes. Scans are complete, there is one $\mathsf{vk}$, and a wallet has at most $M$ live notes. Assume RF, that a release hides with error $\varepsilon_H$ (Theorem P0 of Appendix B), and Assumption (rate of Sim) there, by which releases can be simulated efficiently with a further error $\varepsilon_s$. Assume JP and the PRFs against attackers who hold the simulator's advice. Fix a key $A$ outside the fraction $2^{-7999}$ that these results on releases exclude.

(W) In mode W, an efficient algorithm that holds the advice simulates the pooled view from $L_0$. An efficient attacker tells the two apart with advantage at most

```math
q\,(2\varepsilon_H+\varepsilon_s)+\mathrm{JP}+\mathrm{PRF}+\mathrm{CR}+\big(2n+(n+32)M+32S\big)q/p+\mathrm{RF}.
```

Here $q$ bounds the numbers of releases, epochs read, file tests, candidate offsets and queries to the offset's hash, which we take as random. Versions and lists show $S$ nullifiers. The named terms are the errors of JP and RF, and the advantages against the PRFs and against the binding of hashes, names and commitments. The counts $q$ and $S$ and the named terms are totals over the wallets.

The first term needs only the number of releases, at less than $2^{-129.5}$ each, or $2^{-128.8}$ with the challenge cap. The term $32Mq/p$ covers the nullifiers that nothing has shown, and counts offsets once for each wallet and epoch. The term $32Sq/p$ is for an attacker who tries offsets in bulk against the shown ones. For $n=6.1\times10^{10}$, $M=1{,}000$ and $S=2^{40}$ we [compute](../../code/systems/lattice-node-design/margins.py) $nM/p=2^{-208}$, $32M/p=2^{-239}$ and $32S/p=2^{-209}$. Where Theorem RF applies, it gives about $2^{-136}$ for each release, or $2^{-135.2}$ with the cap, beside its computational terms.

(C) In mode C the same holds if the simulator also gets the range of epochs of each list, and the pattern of equalities among listed and shown values. Given witnesses for the chain and no forged signature, as in Theorems E1 and E2, no listed value is shown by a mined version.

*Proof.* We change the game in three stages, and the order matters. First make the points of the two private tests uniform, by the PRF under $\mathsf{hk}$, and replace each verdict on a file by the predicate given under (W). This is the only use of binding, and it comes before the advice, which breaks the binding of commitments. Next make the provers' seeded randomness true, and replace each release by $\mathrm{Sim}$ of its public part, at $2\varepsilon_H+\varepsilon_s$ each. The public part is the roots and the anchor, which are in $L_0$. Now no proof needs a witness, so a reduction can produce the view from the hashes of notes' secrets alone, and the third stage applies JP.

(W) What is read, how much and when follow from the range and the mode. Up to CR and the errors $n/p$ of the two private tests, each verdict is "this file is complete, under this root", a predicate of public bytes. If it holds, a live note has a path at its classes, to a bucket inside $`\mathsf{Base}_j`$, unless one of its 32 shifted values is 0, which JP bounds by $32/p$ for each note and offset if nothing has shown the value. A version that is later dropped may show it before the offset is fixed, and the attacker must then find an offset within 32 of its negative. No step computes the offset's hash, and we take it as random, as in Theorem E2(b). Each query then hits one of the $S$ shown values with probability at most $32S/p$. For $q$ quantum queries, Lemma 2.1 of [Kiltz, Lyubashevsky and Schaffner](https://eprint.iacr.org/2017/916) gives about $256S(q+1)^2/p$ in place of $32Sq/p$. The bucket that the path reaches misses $`\mathsf{nf}_j`$. If some version has shown this value, the scan counts the note as spent once the value is recorded. Otherwise the value is uniform after the third stage, and is among the $n$ recorded ones with probability at most $n/p$. So by RF, success depends only on the servers' answers and the balance. A cache is a function of the keys, the chain and its height, apart from a witness that the release hides, and no message of a session reads a key.

(C) A listed value that some version shows is in $L_0$. For any other, the simulator draws a uniform word for each note and epoch at its first use, as JP allows, and places it by the pattern of equalities. The verdict reads only the service's bytes. A listed epoch closed at least $\mathsf{fin}$ blocks below the tip, where the note was unspent. By Theorem E2(a) only a spend of the note can show the value in an accepted version, and by Theorem E1(c) none is mined after that epoch has closed. The simulation does not use this last claim. ∎

The bound has no term for the soundness of the builder's proof, because the wallet tests the file itself. Fresh tapes are needed, as in Theorem P0: under a repeated tape, two releases of one public part would show whether their witnesses are equal, which $L_0$ omits. The theorem does not cover revealed keys: $\mathsf{ivk}$, for example, opens notes that $L_0$ says nothing about.

The extra leakage of mode C is considerable. The ranges show how many notes there are, and when each was born and spent. Decoys blur this, by no amount that we can bound. Repeated values join sessions, also after a restore or a clone. A version that was never mined names the session, the note, and every mined transaction tied to that version. And a payer can test an address by paying it and watching for a new list. None of this puts funds at risk, since a listed value can no longer be mined.

**Timing (sketch).** Theorem E4 hands the release times to the simulator, yet an old note takes longer to sync. The fixed wait of Appendix A, Section 8 allows time for $M$ notes, however many there are. Let a wallet in mode W keep that wait, and release at a fixed time after the last approval, long enough for any shape of payment and its retries. With at most $M$ live notes, its release time and success should then depend only on the chain, its sessions' ranges and mode, the number of cells, the answers that it gets and their times, and its balance.

Once there are more than $M$ notes, a flood can be seen in time and disk usage. An online wallet holding ten thousand dust notes spends 1.2 GB and 1,200 s per epoch. Both modes leave $\mathsf{nk}$ on the online host.

**Other modes.** We have built none of these four as described.

- *Validators cut the buckets (NB).* They multiply each value by a hash $s$ of block $\mathsf{cl}(j)$, and split by the top $d$ bits of the product, for the least $d$ at which every bucket fits a column and passes test CI. At height $\mathsf{cl}(j)+l/4$ they hash $d$, $s$ and a tree of the buckets' names into $T_j$. A wallet's step computes the bits of $`s\cdot\mathsf{nf}_j`$ as an integer below $p$, follows the path, and opens the bucket to a nonzero value. This is sound because the path is a function of the value, a member is a root of its own bucket, and names bind. The wallet downloads only the names, and sieves its buckets out of the buffered stream. There is no builder, and so [no evidence built in flight](../../goals.md#r24). Profile N, which is built, also gives the job to validators, with a tree of values in place of buckets.
- *A gap tree (GT; sketch).* Multiply each of the epoch's $n$ values by a hash $s$ of $T_j$, keep the top $\lceil\log_2 n\rceil+48$ of the product's 254 bits as a key, and commit in a Merkle tree to the gaps between the sorted keys. The file is these gaps, Rice coded as in [the lists of scheme FT](../sets/memoryless-sync-barriers.md#4-reading-whole-lists). A second tree lists the products whole and in order. A builder proves that the gaps end at their keys, and shows the list complete by one grand product against the polynomials under $T_j$, at a challenge hashed from $T_j$, $s$, the key length and both roots. Besides the builder's proof, a read is then one Merkle path, about as long as in profile N. But it can meet a false hit. If the builder's proof is sound, the hash that gives $s$ is random, and wallets check $s$ and the key length, the probability is at most $2^{-47}$ for each block header that classical miners can choose. Only whole values can settle a hit, and fetching them for one note leaks. The builder must wait for the epoch to close, the challenge puts another random oracle inside the relation, and Theorem T of Appendix B, which walks down single paths, does not cover a dropped value that shows only in the full product.
- *Fixed lists (sketch).* A wallet could always ask about $u$ values per epoch, filling idle places with decoys, either in the clear or by private information retrieval (Theorem 2 of the barriers). At best, that would hide the ranges from parties who hold none of its addresses. A payer can send $u$ notes and push the others out.
- *Queries at payment time (mode H; sketch).* After obtaining the signatures, the wallet sends, for each action, a list spanning all epochs since genesis, with random values for outputs. It binds the replies with FX5, then waits for a fixed time. Beyond $L_0$, the service should learn only which attempts use the same input, but such a link never heals. In the chain's tenth year, a payment involves 3,100 reads, or some 110 s of the service's time.

It remains to move from rule FX to the specification. Shorter deadlines are harmless, but rule TK repeats pads on purpose, and that slows healing. We use the terms of Appendix A, Section 9, and call a pay, lock, hold or void a *coded* position.

**Proposition (rule FX under rule TK).** Take the facts, K3 to K5, K8, A2 and H1 to H5 of Appendix A, on one branch. So $l=E\ge\Lambda+\Omega$, $`0\le\mathsf{dl}-x<\Lambda`$ and $120\le G\le144$. Each part has the hypotheses and error terms of the theorem that it names.

(r) *Range.* Witnesses of the specified facts are witnesses under rule FX. Conversely, let a host keep H1 at tip $T$. Let $x\le\mathsf{dl}$ be at least the default expiry of one of the two newest default anchors at a tip $T'\ge T-\mathsf{fin}$. Then $`\mathsf{dl}-x\le\Omega-38<\Lambda`$, and $`\mathsf{dl}-x<E/2-\mathsf{fin}`$ if $T'\ge T$.

(a) Theorems E1 and E2(a) hold, also against holders of $\mathsf{ovk}$ and of every code.

(b) Theorem E2(b) holds for a first build with drawn codes, while $`x+\Omega<2^{31}`$. Let $n_c$ ids have been approved, logged or drawn earlier under the account. With fresh randomness, and barring collisions of $\mathrm F$ with itself or with $\mathrm{B2}$, a drawn code is refused with probability at most $(n_c+1)2^{-64}+\mathrm{PRF}$. A new Build draws again.

(c) Theorem E3(a) holds with $\Lambda$ for $2E$. An approval that covers a spend or $a_F$, made under H1 at tip $T$, cannot run above $T+\Omega-\mathsf{fin}$. So Theorem E3(b) holds with $\Omega$ blocks. If no deadline is raised and $G=128$, it holds with 373 blocks at $\mathsf{sg}=64$, and 1,461 at $\mathsf{sg}=1{,}152$.

For Theorem E3(c), take versions with true facts from two honest builds with distinct randomness, and also bar collisions of $\mathrm F$ and $\mathrm G$ and a break of the PRF. If their epoch numbers differ by at least 2, the only tachygrams and descriptors that they can share are the pad of one account and code, which is a hold or void in at least one of them, and, if it is a void in both, that void's $a$ and $\mathsf{cm}$. If holds and voids are of live eras and H1 is kept, versions whose epoch numbers differ by 3 or more share none. On one chain a coded pad appears once, under the conditions on the later version's host in Lemma PW of Appendix F (retries).

(d) Theorem E4 holds, given its hypotheses on releases and RF for the steps with range $\Lambda$, under three conditions. The mempool is read wholly or not at all. Tips at Prove are as in (r). And H1 to H5 run only on the log and on data already read, so a code that needs blocks below the scan's start is refused, unless the user lowers the birthday and so resets the cache. Now $L_0$ is that of the plans that H1 to H5 produce, shown values include pads, and $\mathrm{PRF}$ also counts the calls tok, lock and void under $\mathsf{ovk}$. In mode C a shared pad also ties a mined transaction to a dead version. If $T'\ge T$ at every Prove, no renewal of a version of epoch $e$ outlives the request for epoch $e$.

*Proof.* (r) The facts differ only in the range, and $`\Lambda<2E`$. Every fact takes $\theta$ as a free witness, and reads the delivery slots only through $m$. For the converse, the anchor's height has $h\ge T'-25$, and $h+G$ is a multiple of 8, so $x\ge h+G-57\ge T'+38$. Rule H1 gives $\mathsf{dl}\le T+\Omega-\mathsf{fin}$, and $\Omega=\Lambda\le E/2$.

(a) These theorems speak of all chains that are valid under rule FX with witnesses, so (r) carries them. Their proofs use no secrecy of $\theta$.

(b) A payer picks $\theta$ freely under either rule, and crediting does not read $\mathsf{out}$, so the note has its own unrecorded nullifiers as before. The default $\mathsf{dl}=x+64+\mathsf{sg}$ lies in $[\mathsf{xp}-\Omega,\mathsf{xp}]$ for $\mathsf{xp}=x+\Omega$, and is at most $`T+133+1{,}216<T+\Omega-\mathsf{fin}`$. So A2 and H1 admit it, (r) gives the range, and H1 reads nothing below the scan's start. By Lemma PS of Appendix F (retries), with Theorem E2(a) for spend authority, a pad of any era of the code appears only after an approval under its id. The id is uniform on 64 bits, so it is 0 or one of the $n_c$ with the stated probability. Otherwise H1 to H4 find nothing. H5 reads only the log and the account's own versions, which by (a) need its approval.

(c) The first claim is proved as before. One approval puts one deadline in all its spends and in $a_F$. Add $\mathsf{fin}$ to H1's bound on it, or to the default's bound $T+G-11+64+\mathsf{sg}$.

For sharing, the nullifiers shown belong to different epochs, and $\mathsf{Col}$ covers equal values of different kinds. The blinders of spends, fee slots, own notes, dummies and common outputs are fresh, so their descriptors, pads and commitments differ. Equal coded pads have equal $(\theta,\mathsf{ak})$, and so equal codes. The $\mathsf{rcm}$ of a pay, lock or hold depends on $a_l$, a spend or dummy of its own build, and a void's has its own tag. So $\mathsf{cm}$ and $a$ differ unless both are voids.

By A2, the approval of a coded position also covers a spend or the fee slot, so $`x\le\mathsf{dl}<x+\Lambda`$ for its deadline. A pay or lock has $\mathsf{xp}-\Omega\le\mathsf{dl}\le\mathsf{xp}$, which puts $x$ in $(\mathsf{xp}-\Omega-\Lambda,\mathsf{xp}]$. That interval has length at most $E$, while epoch numbers that differ by 2 need expiries more than $E$ apart. For a hold or void, A2 gives the same lower end, and $\mathsf{xp}+\mathsf{fin}>T$ with H1 gives $`x<\mathsf{xp}+\Omega`$. The length $2\Omega+\Lambda$ is below $2E$.

(d) Follow the proof of Theorem E4. The scan's start is a function of the birthday and H1 to H5 cause no read, so reads and verdicts are as before. Honest witnesses meet the range by (r), so Theorem P0 of Appendix B and RF apply. The host rules affect only success, times, $c$, $\mathsf{dl}$ and the choice of inputs and lines, which reach the view only through $L_0$ and the lists' ranges. The values that rule TK adds are computed from $\mathsf{ovk}$, $\mathsf{ak}$, $`\mathsf{pk}_0`$, the build's randomness, addresses and descriptors. They read no $\mathsf{nk}$ or $\mathsf{mk}$, so the reduction to JP under $\mathsf{nk}$ can compute them from its answers. The KEM seed hashes $a_l$, so builds that repeat a label still have independent seeds. The $\mathsf{rcm}$ of a lock, hold or void has the tag lock or void. So barring a collision of $\mathrm F$, it is never credited, and no list names it.

Last, if a version of epoch $e$ was shown, then $x\le\mathsf{cl}(e)$. By (r), any version of its txid is mined below $\mathsf{cl}(e)+E/2-\mathsf{fin}=\mathsf{rd}(e)-\mathsf{fin}$. So if one is mined, no list for epoch $e$ counts the note as unspent. ∎

Holds do need the third epoch. At $\mathsf{sg}=1{,}152$, in any era but the first, a payment with $x=\mathsf{xp}-3{,}200$ and a hold with $x=\mathsf{xp}+1{,}344$ keep every rule, and lie 4,544 blocks apart. That is more than $E$, so their epoch numbers can differ by 2.

Part (d) bounds only what sync adds to $L_0$. Appendix F (retries), Section 3 lists what we know the host rules to put there.

#### 5. Costs

Each mode runs on top of the scan. Even the stream, which omits memos, amounts to 1,805 bytes for every payment with L34, or 55 GB / 28 TB in each epoch. No mode is usable, then, at 50,000 transactions per second. The table's times for a note were [measured](../../code/systems/lattice-node-design/times/year_cap_times.out) across 103 epochs, including column pads and the cap, and are medians of three runs. [A script](../../code/systems/lattice-node-design/sync_costs.py) derives the rest of this appendix's figures from the design's constants and the per-value times.

| Mode | Download per epoch | Checking it | Wallet's proving, per note and year | Work of others |
|-|-|-|-|-|
| W, from the file | 4.2 GB / 2.1 TB | 15 / 7,400 s | 3.7 s at once, or 12 s epoch by epoch | Builder: [1.0 / 1.2 ms](../../code/systems/lattice-node-design/models/builder_network.out) per payment |
| W, from labels | 0.23 / 184 GB | 190 / 96,000 s | The same | The same |
| C | One slim form, 0.3 MB, per note and session | | 0.15 s at once, or 9.7 s epoch by epoch | Service: 3.7 s, or 23 s, per note and year |

The times for mode W leave out the Pair steps, which serve all of a wallet's notes and take 2.7 s for a year at once. Labels also call for a buffer of 3.9 GB / 2 TB. Given the same buffer, NB would download just 1 MB / 0.5 GB of names, while GT's file, which needs no such buffer, has 0.76 / 382 GB at [49.7 bits per value](../../code/sets/memoryless-sync-barriers/forward_tags.out). Restoring a year means reading 0.43 / 216 TB of files, alongside 5.7 TB / 2.9 PB of stream.

The files are large, but the stream is much larger. Labels or whole files add only 0.4% to 7.6% to it, and that is all the download that mode C saves in return for its leakage.

#### 6. Related work and open problems

[Flat evolving tags](../sets/flat-evolving-tags.md) also tie a spend's tags to its expiry. Can a NOTE be carried across a change of $\mathsf{vk}$? Does F5 hold in the random-oracle model? Can evidence files be paid for? And can a wallet learn privately which of its notes are spent, without reading the stream?

### Profile N

Residue evidence makes every wallet wait for an unpaid builder. Profile N gives the job to validators. As before, the results on funds are given witnesses, outside the event $\mathsf{Col}$ of Appendix B, and an epoch records $n=1.23\times10^8$ / $6.1\times10^{10}$ values.

#### 0. The idea

Suppose that an epoch recorded the values 3, 8, 14 and 20. To show that 11 is absent, it is enough to show that 8 and 14 are neighbors in the sorted list. If the list is hashed into a tree, that takes one Merkle path. The hard part is to know that the list really is sorted and complete. With residue evidence, a builder proves the corresponding claim. Here every validator sorts and hashes the list itself, outside any circuit, so consensus vouches for the root.

A path has 1.4 / 1.9 kB, against 120 kB for a bucket, and one step extends a note by 3 / 2 epochs without anyone else's proof. The builder goes, with its routing steps and the test of its file, and so does proving history again after an upgrade. Spends, stamps and rules K1 to K4 are unchanged. In exchange, every validator does more work, and light wallets must trust that they do it.

#### 1. The rule

Appendix A, Section 8 specifies the tree. Its list $`V_j=(v_0,\dots,v_{N-1})`$ holds, in rising order, the distinct values of $`\mathsf{Base}_j`$ and four *sentinels*: $0$, $2^{253}$, $2^{254}$ and $p-1$. We set $v_i=p-1$ for $i\ge N$. Leaf $i$ is $`H_{\mathsf{gap}}(v_{3i},\dots,v_{3i+3})`$, so leaves overlap, and any two neighbors share a leaf. The tree is quaternary, with each level padded by $`z=H_{\mathsf{empty}}(0)`$, and K0's limit on chunks keeps its depth at most 18. Its root is $s_j$, and $`\mathsf{lf}_j`$ is a plain $\mathrm{B2}$ hash of the list.

Validators get a quarter of the next epoch, 1,024 blocks, for this work. At its end, block $\mathsf{fl}(j)$ must carry the right $`(s_j,\mathsf{lf}_j)`$, and the chain of epochs advances by the *tick*

```math
T_j=H_{\mathsf{fil}}\big(T_{j-1},\,j,\,s_j,\,H_{\mathsf{leaf}}(\mathsf{lf}_j,r_j)\big).
```

Wallets read the tree a further quarter later, at $\mathsf{rd}(j)$. Chunks, their names and the tree $r_j$ of names all stay, to prove that notes exist. The anchor keeps its form, with $`H_{\mathsf{empty}}(1)`$ for a $T_j$ that is not yet set. Its last word is $\mathrm{B2}$ of the 4-byte epoch and 32-byte $\mathsf{lh}$ of each chunk in the block, by epoch and then in K5's order, followed by the 8-byte pool counter, all little-endian.

#### 2. Steps

The basic gadget is a *read* of a value $x$, switched by a bit $g$. Its witness is the four words of a leaf, two bits that pick neighbors $(\mathsf{lo},\mathsf{hi})$ among them, and a path of $D$ levels, each on or off. It hashes the leaf up to a root $\mathsf{rt}$ and checks

```math
g(x-\mathsf{lo}-1)=a,\qquad g(\mathsf{hi}-x-1)=b,\qquad a,b\in[0,2^{253}).
```

If $g=1$, it then replaces a running word $T$ by $`H_{\mathsf{fil}}(T,j,\mathsf{rt},\cdot)`$, with a free last input, and adds one to the epoch $j$. The read never compares $\mathsf{rt}$ with the true root. That happens once for all epochs, when the spend finds the final $T$ in its anchor.

| Step | Depth $D$ | Child | Permutations | Constraints |
|-|-|-|-|-|
| Ext3; Ext2 | 14; 18 | NOTE with $\mathsf{ok}=1$, optional | 50; 42 | 608; 407 |
| Seg3; Seg2 | 14; 18 | SEG, optional | 49; 41 | 618; 414 |
| Init | | SEG | 51 | 229 |

The trailing digit of a step's name counts its reads. The table's figures are [the prototype's sizes](../../code/systems/lattice-node-design/times/trees_cap_times.out). In profile N+, Init has 243 constraints instead. Depth 14 holds $8.1\times10^8$ values, a capacity that covers 655 transactions per second.

- *Ext* is the wallet's step. It takes $\mathsf{cm}$, $\mathsf{mk}$, $e_0$, $T$ and the first unread epoch $e$ from its child. Read $i$ is of $`\mathsf{nf}_{e+i}`$, with the switches $1\ge g_1\ge g_2$. The output is a NOTE with $\mathsf{ok}=1$ and the new epoch and $T$.
- *Ext without a child* starts a note, with $e_0=e$. Read 0 is then off, and instead has $\mathsf{lo}=\mathsf{cm}$ and the same root as read 1. Read 1 is on, and read $i$ is of $`\mathsf{nf}_{e+i-1}`$.
- *Seg* is the service's step. With a child it takes $e$, $T$ and the sponge from there, and keeps the segment's $T'$ and $e_0$. It reads free values $x_i$, with the switches $g_0=1\ge g_1\ge g_2$, and adds $g_ix_i$ to word $(e+i)\bmod4$ of its sponge. It also keeps $\mathsf{mid}$, the $T$ after the segment's first read.
- *Init* is the NoteInit of residue evidence, for a service's clients. It shows that $\mathsf{cm}$ is a root of a named chunk under $r$, where $`\mathsf{mid}=H_{\mathsf{fil}}(T',e_0,s,H_{\mathsf{leaf}}(\mathsf{lf},r))`$, and binds the segment to the note, with room for 61 to 64 epochs.

Ext, Init and Bind mix freely on one note.

#### 3. Proofs

The collision event $\mathsf{Col}$ of Appendix B loses the tags st, op and ec. It gains collisions under gap and fil, across {gap, node, empty, name}, across {fil, empty, gen, ep}, and between fil and the words $\mathrm G(\nu,i)$ of ATTEST. It also gains a preimage term with four targets: an output of $`H_{\mathsf{cm}}`$ or $`H_{\mathsf{nf}}`$ that is a sentinel.

A field has no order, so we must first check that a read cannot wrap around.

**Lemma G (gaps).** Let $`0\le\mathsf{lo}\le\mathsf{hi}<p`$ and $`0\le a,b<2^{253}`$ be integers. If $x-\mathsf{lo}-1=a$ and $\mathsf{hi}-x-1=b$ in $\mathbb F$, then $`\mathsf{lo}<x<\mathsf{hi}`$ as integers.

*Proof.* We have $`2\le a+b+2\le2^{254}<p`$. This number is congruent to $\mathsf{hi}-\mathsf{lo}$, which also lies in $[0,p)$, so the two are equal. Then $`\mathsf{lo}+1+a<\mathsf{hi}<p`$, and $\mathsf{lo}+1+a$ is the integer that represents $x$. ∎

This is `gap` in [Lean](../../lean/systems/lattice-node-design/LatticeNode/Arithmetic.lean); the other proofs of this section are on paper. The sentinels give the converse. They keep every gap at most $2^{253}$ wide, so every $x$ outside $V_j$ has a witness, however the values are spread.

**Lemma RD (reads).** If $\mathsf{rt}=s_j$, then $`(\mathsf{lo},\mathsf{hi})=(v_i,v_{i+1})`$ for some $i$. So such a read with $g=1$ shows that $x\notin V_j$. And if $\mathsf{lo}$ is an output of $`H_{\mathsf{cm}}`$, it is a commitment in $`\mathsf{Base}_j`$.

*Proof.* The levels that are on form a chain of $`H_{\mathsf{node}}`$ calls from an $`H_{\mathsf{gap}}`$ output to $s_j$. Going down, each call has the same inputs as in the validators' tree, so the word chosen is a node, a leaf or $z$. The tags make the chain end at a true leaf, whose words are consecutive, and the bits pick two neighbors. No member of $V_j$ lies strictly between them, so Lemma G applies. (A padded pair has $\mathsf{lo}=\mathsf{hi}$, and admits no $x$.) An output of $`H_{\mathsf{cm}}`$ is neither a sentinel nor a nullifier. ∎

**Lemma I for profile N (invariants).** Lemma I of Appendix B holds with these changes. The types PCL, TREE and PAIR go, since their steps are unsatisfiable.

- In clause (0), epochs are below $2^{20}+3$, and the $T$ of a NOTE or SEG is an output of $`H_{\mathsf{fil}}`$.
- A NOTE with $\mathsf{ok}=1$, a canonical $T$ and first unread epoch $\mathsf{te}$ has $`T=T_{\mathsf{te}-1}`$, $`\mathsf{cm}\in V_{e_0}`$, and $`\mathsf{nf}_j\notin\mathsf{Base}_j`$ for $`e_0\le j<\mathsf{te}`$. With $\mathsf{ok}=0$ this holds for the epochs already bound, as before.
- For a SEG, "does not occur exactly once in $`\mathsf{Base}_j`$" becomes "is not in $`\mathsf{Base}_j`$".

*Proof.* Every Ext and Seg ticks at least once, and Init and Bind copy a segment's $T$. So $T$ is an $`H_{\mathsf{fil}}`$ output, and is neither $`H_{\mathsf{empty}}(1)`$ nor a word from before genesis. Ext sets the note's pending words to 0, as Bind requires.

For Ext, apply Lemma W of Appendix B to each tick, last first. It shows that the tick has the chain's own $`(T_{j-1},j,s_j)`$, and that the child has $`T_{e-1}`$. The reads that tick are consecutive, and range checks give $e$ only one quotient and remainder by 4. So the tick at $j$ reads $`\mathsf{nf}_j`$, and Lemma RD excludes it. At a start, reads 0 and 1 both have the root $`s_{e_0}`$, which puts $\mathsf{cm}$ in $`V_{e_0}`$.

For Seg the reads are the same, and it remains to check the sponge. Let $o=e\bmod4$. The values with $o\ge1$ and $`o+i<4`$ are added before the permutation, and the others after it. It runs if there is a child and $o=0$, or if a read that is on has $o+i=4$, and these cases are disjoint. So the state is the one that residue evidence reaches on the same values.

For Init, the segment makes $\mathsf{mid}$ canonical, and Lemma W gives $`r_{e_0}`$. The rest is as before. A spend opens $\mathsf{cm}$ as an $`H_{\mathsf{cm}}`$ output, which takes it from $`V_{e_0}`$ to $`\mathsf{Base}_{e_0}`$. ∎

Theorems F, D, S, U, Y and A of Appendix B follow as before, and so does Theorem SN of residue evidence, for a $\mathsf{cm}$ that opens. Absence now comes directly, even if a value was recorded twice. But the uniqueness of $(\mathsf{cm},e_0)$ still uses $\mathsf{Fwd}$, and supply integrity still needs every recorded value to be proved or recomputed. The binding of names serves only inclusion, though for notes of every age, since any prover may use Init. In Lemma Aim, the aims on routed sets go, and the aim on a note carries the opening of $\mathsf{cm}$ down with it.

**The tree is ready in time.** A default version of epoch $e$ has an anchor height

```math
h\ge x-G\ge\mathsf{cl}(e-2)+E+64-G\ge\mathsf{fl}(e-2),
```

because $3E/4+64\ge G$. So its anchor holds $`T_{e-2}`$. The values of epoch $j$ are final at $\mathsf{cl}(j)+128$, which leaves validators 896 blocks for a tree that they never have to redo.

**Finding a path in private.** A wallet in mode W cannot ask for its path, which would show roughly where its nullifier lies. But it has seen all the values in its scan. So it downloads one whole level of the tree, the *top*, which is $t$ levels above the leaves, for a $t$ that the branch fixes from the depth. It then hashes the $3\cdot4^t+1$ values around its nullifier to get the bottom of the path.

A setting chooses whether the wallet buffers the streamed values until $\mathsf{rd}(j)$, or downloads all of $V_j$ again. It cannot just keep the values near its nullifiers, since a note may arrive after they have gone by. If the buffer is lost, the cache height falls back to $\mathsf{cl}(j-1)-G+1$, for the oldest unread epoch $j$.

By Theorem F no value repeats, and outside $\mathsf{Col}$ none is a sentinel, so $N$ is 4 more than the number of values streamed. Level 0 has $n_0=\lceil(N-1)/3\rceil$ words, and $`n_{l+1}=\lceil n_l/4\rceil`$. The wallet accepts exactly if the top has $n_t$ words and hashes to $s_j$, the word $T_j$ opens in a header's anchor, and any downloaded $V_j$ hashes to $`\mathsf{lf}_j`$. Wallets in both modes accept the top before Build or Prove.

**Theorem E4 for profile N (privacy of sync).** Take the game and hypotheses of Theorem E4 of Appendix E (windows and sync), and let the mode in $L_0$ include whether the wallet buffers the values or downloads them again. In mode W an efficient algorithm that holds the advice simulates the view from $L_0$, with error

```math
q\,(2\varepsilon_H+\varepsilon_s)+\mathrm{JP}+\mathrm{PRF}+\mathrm{CR}+(n+4)Mq/p+\mathrm{RF}.
```

The tests need no private challenge and no $\mathsf{hk}$. Mode C shows what it showed before, and the public read of the top. As before, the theorem says nothing about time.

*Proof.* The stages are those of Theorem E4. Every verdict is a predicate of public bytes. Barring a collision, the accepted bytes are the validators' own, so no choice of a server reaches a note. The wallet knows exactly which notes are spent, so a live $`\mathsf{nf}_j`$ lies outside $V_j$ unless it hits one of the $n+4$ values by accident. It then has a path, by the converse of Lemma G. Hypothesis RF covers the refusals of Ext. ∎

Ext is a private step with column pads that reads no column, so Lemma R2 of Appendix C bounds its refusals, with $H$ and the commitments modeled as random.

A service may also return bare paths for the nullifiers that it is sent, again under one verdict for all. Its client then runs Seg and Init, so that it never needs to ask about a commitment.

**The wallet's schedule (a sketch).** To hide its timing, a wallet always takes as long as $M$ notes would. The branch fixes $M$, the time $\nu$ allowed for a step, and the time $\rho$ allowed to compute two paths. Our figures take $\nu=55$ ms and $\rho$ = 8 / 32 ms, a little above the times of Section 4. Sorting or scanning the buffer takes a time fixed by $N$.

- The wallet computes and keeps the paths of its first $M$ notes, each with the last input of its tick. At a note's birth it adds the path of $\mathsf{cm}$ and $`T_{e_0-1}`$. For further notes it copies the nearby values (25 / 98 kB per note and epoch) under a fixed quota, and uses idle time on them in order. Past the quota a note waits for a rescan, which shows.
- It runs Ext when $w$ epochs are waiting, where $w=3$, or 2 if one of their trees is deeper than 14. A session that reads $k$ epochs and proves $k'$ lasts $M(k\rho+\nu\lceil(k'+1)/w\rceil)$, or just $Mk\rho$ if $k'=0$. The cache height and the buffer move only when that time is up.
- A note is spendable exactly if $e_0\ge e-1$, or one more Ext brings $\mathsf{te}$ to $e-1$. So both modes wait a further $(4c-1)\nu$ at Build and at every Prove. This adds 0.17 s to the reference payment.

[A model of the schedule](../../code/systems/lattice-node-design/models/wallet_schedule.py) goes through all histories of sessions of up to 12 epochs each, for each sequence of depths and each birth. For a wallet with at most $M$ live notes, each history stays within the step budget, and in each one all notes can be spent.

#### 4. Costs

With $2^{20}$ values in memory, sorting in [the prototype](../../code/systems/lattice-node-design/node/gap_files.cpp) costs 0.17 µs per value, hashing the list 0.06 and hashing the tree 4.9, or 2 when each level is hashed in one batch. Since each payment records four values, it adds 8.8 to 21 µs to a validator's load, over and above around 62 (Appendix H, Section 3). These figures do not include the cost of sorting on disk.

Ext3 is the step Ext with three reads. It runs in 36 ms at a start and in 51 ms after that. The 103 epochs of a year amount to 35 steps and 1.8 s locally, or 39 steps and 2.1 s through a service. Some 10 ms of each private step goes to column pads, under either kind of evidence.

| | Residue evidence | Profile N |
|-|-|-|
| Builder, per payment | 1.0 / 1.2 ms | None |
| Each validator's tree, per epoch | None | 270–630 core-seconds / 37–88 core-hours |
| Each validator's extra state, before space to sort | None | 5 GB / 2.5 TB |
| Mode W download beyond the scan, per epoch | 4.2 GB / 2.1 TB | A top of 5 / 640 MB, with $t$ = 4 / 5 (mode C too) |
| Mode W buffer | None | 6.0 GB / 3.0 TB, or a further download of 3.9 GB / 2 TB |
| Mode W checking, per epoch | 15 / 7,400 s | The top 0.6 / 74 s, the values 7.1–28 / 3,600–14,000 s |
| Kept per note and epoch | 120 kB | 1.4 / 1.9 kB, computed in 4 / 15 ms |
| Local work per note and year | 3.7 s at once, or 12 s epoch by epoch | 2.2 / 4.2 core-seconds, for 35 / 52 steps and the paths |
| Service, per note and epoch, in long runs | 35 ms | 18 / 24 ms, and the path |
| New circuits, per year of history | $3\times10^6$ / $2\times10^9$ core-seconds, then the notes | Only the notes |

A wallet that stays up to date waits $M$ times 4.6 / 9.0 s per year under the fixed schedule. Filled to K0's limit, an epoch would cost each validator 4 TB and some 78 to 310 core-hours, with the higher end of that range applying without IFMA.

Full nodes keep every top, 0.5 / 66 GB a year, and apart from its scan a buffering wallet needs nothing but the tops. Other wallets, sync services and fast restores depend on an unpaid archive of the values, growing by 0.4 / 200 TB a year. None of this matters at one transaction per second, since a wallet can sort and hash an epoch's 39 MB on its own in 6.3 s.

#### 5. Profile N+

Profile N still uses lattice commitments in one part of consensus: chunks have names, by which new notes and Init prove inclusion. Profile N+ replaces those too. A chunk holds up to 1,024 sorted values, and its name is the root of an $`H_{\mathsf{node}}`$ tree of depth 5. The tree $r_j$ has depth 11 over these roots. Unused leaves are $z$, and an empty chunk or epoch is a tree of such leaves. A spend or an Init then walks 16 fixed levels up from $\mathsf{cm}$, and reads no column. That takes as many permutations as a name and its path of 13. Stamps remain polynomials.

The proofs change little. Lemma W gives $`r_{e_0}`$. At a fixed depth every level has the validators' inputs, so the leaf is a recorded value or $z$, and Lemma I allows a NOTE's $\mathsf{cm}$ to be either. A spend opens it as an $`H_{\mathsf{cm}}`$ output, which is neither $z$ nor a nullifier. So $\mathsf{Col}$ gains collisions across {cm, empty}, and loses its terms for names.

A validator spends roughly 3.7 µs per value hashing chunks, which is 8 µs more per payment than naming them, and this work falls on the block's critical path. A wallet stores every chunk root: 3.9 MB per epoch at 100 transactions per second, compared with 1.2 MB of names. To hash its own chunk the wallet needs 341 permutations, and the path above it another 11, so the fixed wait at Build and Prove covers that many for every position. A mode C wallet computes and stores this 1.5 kB path at $\mathsf{rd}(e_0)$; otherwise a change of circuits would force a rescan. Proving time is roughly unchanged (Appendix H, Section 3).

The depth is fixed for the life of the chain, and 16 caps the pool at 3,300 transactions per second. Depth 18 would reach 50,000, with one more step per payment and K0's limit raised from 8,192 chunks to 15,650.

Refusals can no longer come from a named column, since none remains. Two notes from the same chunk, however, repeat 11 to 16 hash calls within one step, and a payer can grind the siblings of a note. [1,600 honest releases](../../code/systems/lattice-node-design/tests/refusals_nplus.out) in this profile drew not a single refusal.

#### 6. Upgrades, joining and limits

A new verifying key voids every NOTE and SEG, while the trees and the kept paths remain valid. A mode W wallet therefore regenerates its proofs from its paths, under the announced key and before that key takes effect. The time this needs is fixed: $M\nu\lceil(k+1)/w\rceil$ for a scanned range of $k$ epochs, or 2.6 / 3.9 hours for five years at $M=1{,}000$. Restoring a range of that length needs 3.8 / 8.5 hours. Mode C wallets resend all their lists, and doing so links their sessions.

A joining validator needs the same range of blocks as before, and it checks old tops the way a wallet does. As with a light wallet, it cannot determine whether an old $s_j$ was computed honestly. Only a replay reveals this, and replaying costs 7.7–31 core-hours / 0.4–1.8 core-years for each year of history. If a validator is down near $\mathsf{fl}(j)$, it stalls until it has computed the tree, a job of 4–18 core-minutes / 1.6–6.2 core-days. Each range's upper end is the figure without IFMA.

If servers withhold a top, a wallet that has the values can rebuild it, at a validator's cost. That takes minutes at 100 transactions per second, and days at 50,000. So profile N removes the wait for a builder, and the bad file of Appendix J, at the first load but not at the second. Even then, the length of a rebuild shows the speed of the host, and a wallet's own server can delay it. A stalled mode C wallet must wait or change modes. The common wait is still voluntary, and a wallet's work is still linear in the age of its notes and in the chain's traffic.

#### 7. Tests and related work

The prototype has the steps and trees of both profiles, and its end-to-end run passes in modes W and C. In profile N+, with epochs of 16 blocks, it refuses [152 scripted attacks](../../code/systems/lattice-node-design/attacks_gaps.out), some of which overlap. They include overflowing range checks, skipped epochs, false trees and invented notes. For 142 of them we can delete the checks that stop the attack, and 139 then succeed. The prototype does not test the root in block $\mathsf{fl}(j)$, and has no tops, buffer, schedule or reorganizations in these profiles.

[Aztec](https://docs.aztec.network/aztec/concepts/storage/trees/indexed_merkle_tree)'s indexed Merkle trees, a structure of [Tzialla, Kothapalli, Parno and Setty](https://eprint.iacr.org/2021/1263), also prove absence by showing two neighbors in a sorted list. Penumbra keeps its commitments in a tiered tree, as profile N+ does.

## Appendix F. Keys, delivery, retries and relay

### Keys and delivery

The ledger's theorems say that nothing is spent without a signature. A user wants more: that a payment costs no more than the device's screen said, that the payee can find it, and that co-payers do not learn each other's shares. Here we prove these, the last under further assumptions, for the rules of Appendix A, Sections 7 and 9, and one kind of asset.

The results on funds are given witnesses. They exclude the collision event $\mathsf{Col}$ of Appendix B, any collision between $H$ and a hash used outside the circuit, and any collision within or between $\mathrm F$, $\mathrm G$ and $\mathrm{H2}$. Theorems AP and J1 to J3 cover the core of the device and session rules. We have not extended them to the clauses on dust, the choice of $w$ and $\mathsf{cap}$, idle positions, the log, the session's KEM and the default deadlines. They are proved for the prototype's payments, which have no codes, and the transfer lemma of Appendix B carries Theorems AP(a) to (d), J1 and J3 to rule TK.

#### 0. What the rules give

The reference payment has 374 bytes and one delivery slot. That makes 2,466 bytes to a reusable address, against 2,250 in the cell design, and 966 to a one-time invoice. A threshold account adds no bytes, whereas the cell design needs a cell for every two signers. Under the hypotheses of Theorem J2, up to 91 co-payers can hide their shares up to the honest parties' sum, with nothing added on chain and no cost to those who pay alone.

We expect one version to show several accounts or co-payers only through their extra change notes and dummies, though this is part of Problem P. A rebuilt payment shows more. Whoever saw the dead version can compare where the spends sit in the two.

#### 1. Keys

The keys form the chain of [the cell design](cell-design.md), from the seed down to addresses, and never change. The full viewing key $(\mathsf{ak},\mathsf{nk},\mathsf{vr})$ has 96 bytes, however many members the account has. The members' ML-DSA public keys sit above it in the chain, so outside the account only a prover of the Sig step sees one.

One shortcut deserves a comment. The key of a note's nullifiers is $`\mathsf{mk}=H_{\mathsf{mk}}(\mathsf{rcm}+\mathsf{bl},\mathsf{nk},\mathsf{cm},e_0)`$, where adding the first two secrets lets five values fit in one permutation. The address's blinder $\mathsf{bl}$ is there for an attacker who holds the proving key $(\mathsf{ak},\mathsf{nk})$ and also knows $\mathsf{rcm}$, as the payer does, and as everyone does for a mint. We assume that $\mathsf{bl}$ alone keeps $\mathsf{mk}$ pseudorandom, under these known shifts. That protection is gone at an address once the attacker has proved a spend from it.

#### 2. Sizes and consensus rules

Appendix A, Section 3 gives the wire format. Most of a transaction is its delivery slot, so its size depends on the branch's KEM option. The table is in bytes, and the *stream* is the part of a transaction that a scan must read.

| KEM option | Ciphertext | Address | Reference payment | Each further cell | Stream |
|-|-|-|-|-|-|
| [Diversified, at our parameters](../delivery/lwe-diversified-addresses.md) (L34) | 1,488 | 1,507 | 2,466 | 2,476 | 1,805 |
| Wrapped ML-KEM-1024 (MK) | 1,616 | 1,667 | 2,594 | 2,604 | 1,933 |
| [Diversified, on ML-DSA-87's instance](../delivery/lwe-diversified-addresses.md) (D87) | 2,384 | 2,563 | 3,362 | 3,372 | 2,701 |
| One-time invoice (IV), with no code | 16 | 53 | 966 | 976 | 333 |

With MK, an account's addresses fall into 8 linkable classes. After decapsulating, its wrapper must check that the sender used the right randomness. Our prototype does so by recomputing the shared key, without encapsulating again, which adds a collision term to the bounds ([the cell design](cell-design.md), Section A.3).

An invoice needs no KEM, and without a memo its payment has 438 bytes. But it is a secret that the payee must send out of band, and it is not [a reusable address](../../goals.md#z20). The payer could instead send the note's opening out of band, at 382 bytes and the memo. Then receiving would depend on more than [keys and the ledger](../../goals.md#z18).

The proofs use the following parts of consensus, mostly from K1, K6 and K7.

- **C1.** Words are below $p$, the list $L$ has no repeats, and $\lvert\mathsf{vbal}\rvert$ and $\mathsf{fee}$ are at most $\mathsf{MAX}$.
- **C2.** The fixed fee $\varphi$, which is $\mathsf{vbal}$ plus the transparent inputs less the transparent outputs, is not negative. Without a transparent input, $\mathsf{vbal}+\mathsf{fee}>0$.
- **C3.** Without a transparent input, the lock time and transparent expiry are 0. A transaction's branch is that of its block.
- **C4.** Any transaction that a stamp covers may carry it.
- **C5.** A coinbase has no bundle, and at most 16 public *mints* $(\mathsf{pk},d,v)$ of 56 bytes, whose commitments validators compute.
- **C6.** The pool counter gains the mints, loses $\mathsf{vbal}+\mathsf{fee}$, and is never negative at the end of a block.

In C5, $d$ is the *diversifier* that picks one of an account's addresses, and a fresh one hides the miner, even from a holder of the proving key if the assumption of Section 1 holds. Since a mint publishes $\mathsf{pk}$, wallets must never mint to an invoice.

#### 3. Delivery

A payee finds a note by recovering a *note key* $k$, which unmasks the value and gives $\mathsf{rcm}$, and then recomputing $\mathsf{cm}$. The formats are those of the cell design, Section B.6. What changes is the *label* $\mathsf{ad}$ to which each ciphertext is bound. If that were a free nonce, anyone could copy a ciphertext and its label into a transaction of their own, and the payee's decryption would accept the copy. The cell design builds its label from a nullifier, but ours change between versions. So we use $\mathrm{B2}$ of the output's pad, which by Theorem AP(a) below only the payer's approval can put on chain.

There are three ways to get $k$.

- For a *payment*, the sender derives a seed $\mu_s$ from the outgoing key $\mathsf{ovk}$, encrypts it, and hashes it to $k$. For an invoice, $k=\mathrm G(\mathsf{note};\mathsf{ad},d,\mathsf{pk})$, where $d$ is fresh for each request and travels in the clear, and $\mathsf{pk}$ is the secret (Theorem KE of [the cell design's delivery proofs](../delivery/cell-labeled-kem.md)).
- An *own note* has $k=\mathrm F(\mathsf{chg};\mathsf{note},\mathsf{ad})$ and goes to $`\mathsf{pk}_0`$. If it takes a payment's place, $\mathsf{ct}$ and $\mathsf{out}$ are filler.
- The *fee slot* is an own note with no pad, so its label hashes the descriptor $`a_{4c-4}`$. Its header holds $w$, and the wallet credits $w-\mathsf{fee}$ if $`\mathsf{cm}_F`$ recomputes.

Under rule TK a payment's blinder $\theta$ comes from its code. The prototype takes $\theta=\mathrm F(\mathsf{ovk};\mathsf{th},a_l,i,\mathsf{fs})$ for position $i$, where $l$ is one of the account's label positions, and $\mathsf{fs}$ is 0 unless the payer wants no record.

A scan must try each header $\mathsf{hp}$ both as a receipt and as an own note. Otherwise a malicious host could use a valid ciphertext as filler, and the wallet would never find its change. The trials take 4 permutations per cell, about 45 µs of the 0.12 ms that scanning a cell takes with L34. A third trial, *Sent*, recovers the account's own payments. It opens $\mathsf{out}$, and requires that $v>0$ and that both $\mathsf{cm}$ and the pad recompute.

For payments without codes, Lemma U(1) and (2), Lemma S and Theorem F of those delivery proofs carry over, with the pad in place of their label's inputs. The uniqueness of $(\mathsf{cm},e_0)$ replaces their Lemma U(3). Under rule TK a retry repeats the pad, so a label no longer fixes its build. That is why $\mu_s$ also hashes $a_l$.

Theorem AP(e) covers invoices too, so a stateless wallet finds every payment to one. But a second payment to an invoice shows the same $d$, and anyone who holds the invoice, including a delegated prover, can read all payments to it.

#### 4. The device and the provers

The device reads no chain, no nullifier and no spent note. The host simply tells it what each input is worth. Why should it believe that? It need not. It hashes the claimed value into the descriptor that it signs, and if the value is false, nobody can prove that descriptor's spend.

Recall from rule A6 that a screen sorts value into what comes *in*, what is *kept*, what is paid to *named* payees, the fees $\varphi$ and $\mathsf{cap}$, and the *rest*. We say that a screen is *executed* if its message $\mathsf{msg}$ is the one behind a mask of an accepted version.

**Theorem AP (what an approval can cost).** Assume the hypotheses of Theorems F, D and A of Appendix B. Take honest accounts, each with fewer than $t$ keys that were leaked or made by the adversary, and suppose that no signature is forged.

- (a) Take a nullifier of such an account's note, or a commitment, pad or descriptor made with its policy as $\mathsf{au}$. If an accepted version shows it among its pairs, as $`\mathsf{cm}_F`$ or in $L$, then that position lies in a mask approved on an honest device.
- (b) The kinds and values behind an executed screen are true. If its mask holds a spend or $a_F$, the version is mined at a height of at most $x\le\mathsf{dl}$. If it holds $a_F$, then $\mathsf{fee}\le\mathsf{cap}$.
- (c) A chain executes a txid at most once.
- (d) Any set of these accounts loses at most $\sum(\text{in}-\text{kept})\le\sum(\text{named}+\varphi+\mathsf{cap}+\text{rest})$ in shielded value, where the sums are over its executed screens. No mined position lies in the masks of two executed screens. The same bound also covers the accounts' transparent coins that are spent beside a bundle, if transparent signatures are unforgeable and, outside APPROVE, the coins' keys sign only transactions with no bundle.
- (e) Let the KEM meet conditions DK1 and DK3 of the cell design (Section A.3), so that decryption rarely fails and a ciphertext has one reading. Let each wallet run its own scan, and start it early enough. In every version, the account's scan finds every kept output. If the screen showed the fingerprint of an address that the payee's wallet issued, then the payee's scan finds that named output, unless decryption fails. For a wallet that reads whole bodies, Sent lists exactly the named shielded payments with $v>0$ and $\mathsf{fs}=0$.

*Proof.* Part (a) is Theorem A. For (b), a descriptor has one opening, which the device shares with the fact $d_i$ or $f$. So a false value, $\mathsf{id}$ or $\psi$ from the host cannot be proved.

(c) Without a transparent input, C2 and balance give $\text{spends}=\text{outputs}+w+\mathsf{vbal}\ge\mathsf{fee}+\mathsf{vbal}>0$. So $L$ names a note, which by Theorem D is spent once. Otherwise the transparent input is spent once.

(d) The executed masks of a version are disjoint. Each is one screen, since $\mathsf{msg}$ fixes the mask, $\mathsf{com}$ and $\mathsf{flo}$ for all $t$ devices. With (c), a mined position therefore belongs to one screen. A host cannot declare a position differently to two of them: a dummy has value 0, and a payment and an own note differ in $k$, which $\mathsf{cm}$ binds. Nor can it lie about the account's record $Z$, which $\mathsf{ak}$ binds. By (a) and (b), every note that the set spends counts as in, and what is kept comes back to its account. Accounts outside the set keep no more than they put in, by A4, so leaving them in the totals only raises the bound.

A transparent signature beside a bundle comes only from a call whose mask holds $a_F$, and its digest covers the bundle. As $a_F$ has one opening, the executed mask that holds it was approved under the same account. There A3 either counts every transparent input or refuses, and the amounts are true because $m$ and all transparent digests cover them (K6).

(e) The sighash fixes the slot and the position. The fact $d_i$ forces the pair to be $(\mathsf{cm},\psi)$, and $f$ forces $`\mathsf{cm}_F`$ at any fee. Theorem F(b) and (c) of the delivery proofs then apply. If Sent opens a position, then by (a) the device gave it a type. It is no dummy, since $v>0$, and no own note, whose $k$ comes from another function. So it is a payment, and $\mathsf{cm}$ binds $k$, then $\mu_s$, and then the address and $\mathsf{fs}$. Conversely, the device derives a payment's $\theta$ just as Sent does. ∎

In the model of Appendix B, Lean proves the bounds on the height and the fee in (b), and part (c) when $\mathsf{vbal}+\mathsf{fee}>0$, as K6 requires with no transparent input ([`Ledger.deadline`, `Ledger.fee_cap` and `main_txid_once`](../../lean/systems/lattice-node-design)). For lines with codes, (e) also needs A2's tests on the form of a code, and we have only a sketch. The theorem does not promise that an approved payment is mined. A host that gets another approval can repeat in it the pad of a pending version's dummy or own note, and so kill that version.

**The device's work.** An approval takes [about 73 Poseidon permutations](../../code/systems/lattice-node-design/device_costs.out) in the Poseidon variant, and 40 in the standard one. Only 9 of them check the payment. About 30 depend on the keys alone, and could be cached. In the Poseidon variant each signing attempt takes 9 more, and there are 3.9 attempts on average. Appendix D estimates the cycles for both variants, leaving out one encapsulation per payee.

**Who can renew.** Every version needs a root $f$ for its own expiry, so renewing a payment or raising its fee takes the fee slot's blinder $\theta_F$. This blinder is drawn from fresh randomness as well as the keys, since otherwise a past viewer or host could raise every fee. A delegated prover of spends needs the proving key, its notes, $\theta_0$, $\mathsf{dl}$ and $x$. It sees no $\theta_F$, and no sighash, payee, public key or threshold. That it then cannot renew is the assumed part of Theorem V of Appendix B. But whoever renews, Theorem AP(b) keeps them within $\mathsf{dl}$ and $\mathsf{cap}$.

To change the fee, a holder of $\theta_F$ releases a stamp of the new $f$ alone. In the default profile anyone can swap it into an aggregate, by a cut and a merge. A miner may pick any fee released for one expiry, so lowering the fee has to wait for the next.

#### 5. Co-payers

Let three payers put the net values $v_1$, $v_2$ and $v_3$ into one bundle. Each pair agrees on a random field element, and their parts show

```math
z_1=v_1+r_{12}-r_{31},\qquad z_2=v_2+r_{23}-r_{12},\qquad z_3=v_3+r_{31}-r_{23}.
```

These add up to $v_1+v_2+v_3$. The third payer can remove its own pair pads, but is left with $`v_1+r_{12}`$ and $`v_2-r_{12}`$, which show only $v_1+v_2$.

A pad that did not cancel would create money. So each pad comes with a second secret $s$ and a tag $`g=H_{\mathsf{ed}}(s,r,M)`$, where $`M=H_{\mathsf{sc}}(m,\mathsf{com},\mathsf{flo})`$. A step that adds $r$ multiplies a polynomial $A$ by $X-g$, and one that subtracts it does the same to $B$. A part with the bit $\mathsf{pd}=1$ carries these as its columns $(\mathsf{lo},\mathsf{hi})$. It can drop them, and set $\mathsf{pd}=0$, only when $A=B$, and only then can it make the root $b$. Anyone can be the *joiner* who merges the parts. Appendix A, Section 7 has the steps and the session.

**Theorem J1 (balance).** Barring a collision, in any derivation a part with $\mathsf{pd}=0$ has $z=\mathsf{val}$ in $\mathbb F$, where $\mathsf{val}$ is the signed sum of the values opened below it.

*Proof.* Barring a collision, a tag $g$ fixes its pad $r(g)$. For a product $S$ of factors $X-g$, let $\rho(S)$ be the sum of $r(g)$ over its roots, with multiplicity. We claim that a part with $\mathsf{pd}=1$ has such products as its columns, and $z=\mathsf{val}+\rho(\mathsf{lo})-\rho(\mathsf{hi})$. If the claim and the theorem hold for a step's children, then its output has $z=\mathsf{val}+\rho(A)-\rho(B)$, because one bit controls both a pad and its factor. With $\mathsf{pd}=1$ that is the claim. With $\mathsf{pd}=0$ we have $A=B$, so $\rho(A)=\rho(B)$ by unique factorization. ∎

Lean proves this for closed parts ([`PP_inv` and `good_eq`](../../lean/systems/lattice-node-design/LatticeNode/Pads.lean)), and from it that the root $b$ of a joint bundle is true (`pad_close_fact`).

Hiding is harder, because a stateless wallet can be made to replay a session. If it ever used the same pads for two different nets, it would reveal their difference. [The joint session that we borrow](../wallets/session-memory-joint-payments.md) prevents this by binding each pair key $`k_{pq}`$ to the context $\mathsf{ctx}$, a hash of the layout and of everyone's first two messages. Its Theorem 9 is proved for the cell design's messages. We assume that the part about key agreement carries over to ours.

**Assumption (session keys).** Take the session of Appendix A, Section 7, and let $K$ be the set of its honest parties.

1. Games 1 to 4 in the proof of that Theorem 9 cost at most $5\,\mathrm{PRF}+\mathrm{CR}+n_e(\mathrm{CCA}+\delta)+Q^2(2^{-255}+2\mu)$, in the terms of the bound below.
2. After them, the values of $`k_{pq}`$ for pairs inside $K$ are uniform and independent of everything else, one for each context, pair and label. They are equal at both ends if both answer that context.
3. Except with probability $\mathrm{EUF}+\mathrm{CR}$, a session passes its Gate on $m$ only after every planned signer whose key has not leaked has approved $m$.

Theorem J2 adds that what the parties go on to release, their proofs, tags and padded sums, shows no more of their nets than the sum.

**Theorem J2 (hidden nets).** Assume Assumption (session keys), and from Appendix B, Section 5, take Theorem P0, conditions W2 to W4, and Lemma Sim with the assumption on its rate. Suppose that the users compare $\mathrm G(\mathsf{show};\mathsf{sid})$ away from the relay. Consider a coalition, fixed in advance, of any parties and the joiner. It is no honest party's delegated prover or sync service, holds no key of an honest party's account beyond its addresses, and does not see what passes between an honest host and its device. It may replay sessions, randomness and messages. Beyond the bodies and versions that the parties send, mined or not, it learns only:

- the layout, the *rosters* of hellos, and which hellos and drafts are equal;
- whether each Hello succeeds and each Gate passes;
- whether each party sends its facts once $`\{b\}`$ verifies, which tells whether its inputs are still unspent, and under which of its two anchors;
- the opening of $\mathsf{com}$, if it includes a party, and the inequalities that the floor implies;
- the sum of the nets over $K$, for each session id whose honest parties all released their parts under one context, which they do only after approving it.

Its advantage is at most

```math
q(2\varepsilon_H+\varepsilon_s+\varepsilon_{\mathsf{adm}})+6\,\mathrm{PRF}+\mathrm{PRF}_{\mathsf{seed}}+3\,\mathrm{CR}+\mathrm{EUF}+n_e(\mathrm{CCA}+\delta+2^{-127.9})+\mathrm{PRF}_{\mathsf{ed}}+Q^2(2^{-255}+2\mu),
```

where the computational terms are for attackers with the simulator's advice on the commitment key. The advantage is between the real game and an ideal one, simulated from the bodies, the versions and this list, as in that Theorem 9. So two real runs that agree on these are within twice the bound.

Here $q$ counts releases, and $n_e$ bounds the encapsulations and the pairs, a pair being counted once for each context answered. The session's KEM fails with probability $\delta$, and produces any given public key, or any given ciphertext to an honest key, with probability at most $\mu$. The term $`\mathrm{PRF}_{\mathsf{seed}}`$ is for the provers' seeded randomness, as in Appendix B, Section 5, and $`\mathrm{PRF}_{\mathsf{ed}}`$ is for $`H_{\mathsf{ed}}`$ keyed by $s$, and $Q$ counts the fields in all calls and answers. Last, $2^{-127.9}=2(p-2^{254})/p$ pays for treating the 254-bit words $s$ and $r$ as uniform in $\mathbb F$. Under Assumption (rate of Sim), $\varepsilon_s\le2^{-136}$, and $`\varepsilon_{\mathsf{adm}}`$ is the bound of condition W3 on refusals caused by private data, taken here together with the computational terms of Theorem RF. As on the page of the joint session, the PRF terms, $\mathrm{CR}$ and $\mathrm{EUF}$ are advantages over all instances at once, while $\mathrm{CCA}$ here is for one key and one ciphertext.

The statistical parts of the terms in $q$ [come to](../../code/systems/lattice-node-design/losses.out) less than $2^{-129.5}$ per release, or $2^{-128.8}$ with the challenge cap. One session of 91 parties can have $n_e=8{,}190$ encapsulations, which turns $2^{-127.9}$ into $2^{-114.9}$. The bound is classical, because $`\varepsilon_{\mathsf{adm}}`$ is (Appendix B, Section 6). Whether the theorem holds under rule TK is open.

*Proof.* Play Games 1 to 4, at the cost in item 1 of the assumption. From Game 1 on, the game halts at a collision. By item 2 each $`k_{pq}`$ inside $K$ is uniform, fresh for its context, and equal at both ends if both answer. Replace its expansion by a uniform pair $(s,r)$ in $\mathbb F$, at one more PRF term and $2^{-127.9}$ per pair.

Next make the provers' randomness true ($`\mathrm{PRF}_{\mathsf{seed}}`$), set aside refusals caused by private data ($`\varepsilon_{\mathsf{adm}}`$ each), and replace every release by the simulator's output on its public part ($2\varepsilon_H+\varepsilon_s$ each). This removes the values, policies and signatures from the proofs. Now $s$ is used only as a key, so the tags inside $K$ become uniform, and equal exactly when they are the two ends of one pad.

Each $r$ inside $K$ is then left only in the sums $z$. Every two members of $K$ share a pad, so Lemma 8 of the session's page applies, with the same proof over $\mathbb F$: the $z$ are uniform subject to their sum. The sighash and the layout fix a party's net, so a replay repeats the same public part. Whether $b$ verifies is public, and the decision to send the facts is on the list. Removing the halt costs a second CR, and item 3 gives the last clause of the list at $\mathrm{EUF}+\mathrm{CR}$. ∎

Another roster means another session id, another sighash and another approval. The joiner's release has the same public part as a lone payer's. But the joiner sees which positions belong together. And a peer gets the honest parties' tachygram pairs even if its own inputs are invented, since $b$ does not say that a note exists. It can also hold back its own facts for up to $G$ blocks. The exposed nullifiers link to a later spend of the same notes, unless that waits until epoch $e+2$.

Some of the session's cost is forced, in the models of our barriers for [value commitments](../commitments/value-commitment-barriers.md) and [stateless wallets](../wallets/memoryless-wallet-barriers.md). Hiding needs key agreement. If each of $k$ parties approves all the parts, they need $2k-1$ turns in all, against our four sends each. And under replay, linear pair pads need $\binom k2$ commitments or checks, and we use exactly that many tags. Ours cost no bytes on chain, because they end below a release.

Hidden nets leave room for a swindle. If the payers put in more than the price, one of them could pocket the surplus unseen. The *floor* is there to stop this.

**Theorem J3 (floor).** Suppose that an executed screen has the floor on, and shows common outputs of total $T$. Then those outputs are made. No part other than $\mathsf{com}$ takes out more than it spends, except that the part with $a_F$ may take $\mathsf{flo}-1$ more. The honest parts together pay at most $T+\mathsf{vbal}+\mathsf{flo}-1$.

Here what a part *pays* is its net, so its own named lines, its $\mathsf{cap}$ and its dust come on top.

*Proof.* All parts share $M$, and so one $(\mathsf{com},\mathsf{flo})$, which a part's first step ties to the signed message. The facts $d_i$ and $f$ keep every net below $2^{59}$ in absolute value. So by Theorem J1 the nets sum to $\mathsf{vbal}$ as integers, and the floor's range check means that each is at least 0, or $1-\mathsf{flo}$ for the part with $a_F$. Join cannot bypass the check, since it needs a full mask. The only exempt part is one whose mask is $\mathsf{com}$, and its net is $-T$, by A5 and the uniqueness of openings. If there is no such part, all the nets are bounded below. Either way the honest parts' sum is at most as stated. ∎

Lean checks the step from the range check to the sign of a net (`floor_row`).

**Costs.** For at most seven parties, the pair pads add no step. According to the [prototype timings](../../code/systems/lattice-node-design/times/tables.out), a party needs roughly 0.15 s after approval, over 3 steps, plus one additional step for every six further peers. The maker of $\mathsf{com}$ has 3 extra steps, and 2 more and a third upload for the facts of the common outputs, and a party's other facts need around 0.14 s for a single spend. Each party uploads two proofs, 46 ms apiece in the slim form, together with some 1.5 kB of ciphertext for each peer, and downloads a single proof. The joiner spends about 30 ms checking an object, 55 ms on each merge and 0.16 s closing and sending the result. In the case of common outputs the number of objects is $2k+1$, for a total of 0.5 s with two parties and 1.3 s with seven, before $`\{b\}`$ is released separately.

We could have used a lattice value commitment in place of the tags. We estimate it at about 30 words, against the 16 of a header, or 0.9 to 1 kB per action on chain. It would need the same pair keys, and would save no step up to seven parties.

#### 6. Disclosure

As in the cell design (Section B.8), revealing $(\mathsf{pk},k)$ opens one output, and revealing the address and $\mu_s$ proves delivery. An account can also prove a claim about itself with no new circuit, by proving roots of a pretend bundle (the call ATTEST of Appendix A, Section 9).

No validator accepts these roots. We therefore assume, as Theorem F does of an accepted stamp, that the proof has a derivation. Next we apply Lemma I of Appendix B, substituting the words that the verifier computes for those of the chain, and obtain the facts behind the proof's roots. Unless there is a collision of $\mathrm{B2}$, the word $m'$ equals no sighash, and an attestation thus approves no payment.

To show that it made the payment $a_i$, the account proves a root $b'$ over $a_i$, a spend that balances it and an empty fee slot. By the bundle fact, the policy in $a_i$ has signed.

To show that it owns an address, it spends a pretend note $`\mathsf{cm}^*`$ of value 1 there, under a pretend anchor that holds only this note. The bundle has one action and the fee slot, and $\mathsf{vbal}=1$. The facts put $v$ and $w$ in $[0,\mathsf{MAX}]$, so the balance $\pm v-w=1$ makes the action a spend. The anchor's other words are hashes of the verifier's nonce, which $q$ queries to an ideal $H$ open with probability at most $6q/p$. So the spend reaches the verifier's own tree $r_k$, and the note spent is $`\mathsf{cm}^*`$. The verifier must check the fee root too. Without it nothing bounds $w$, and an output of value 0 with $w=-1$ balances.

[A test](../../code/systems/lattice-node-design/tests/attest.out) builds both proofs, taking 2 and 3 steps. Each is a final proof of 84 kB that verifies in 14 ms. It rejects three forced proofs of false attestations, each of which passes once the check that stops it is deleted. The forgery above passes if and only if the verifier omits the fee root.

#### 7. Tests and related work

The prototype mines joint payments and rejects each of the [20 attacks on the pair pads and the floor](../../code/systems/lattice-node-design/joint.out). [A search](../../code/systems/lattice-node-design/models/theft_search.out) of a small model with ideal signatures and proofs looks for ways a host could take more than the screens displayed. The model covers one cell with values up to 2, and two cells with values up to 1 and fewer kinds of position, with at most 4 honest positions, and under the rules above the search turns up nothing. The host can pocket value, however, if each account on a screen signs only its own positions rather than the full mask of that screen, or if A3 allows a transparent input to be declared as belonging to another party.

The chain of full, incoming and outgoing viewing keys is that of Sapling and Orchard. [Bonawitz et al.](https://eprint.iacr.org/2017/281) use pads that cancel pairwise to aggregate private data, and [Ruffing and Moreno-Sanchez](https://eprint.iacr.org/2017/238) use them to sum the blinders of a joint confidential transaction. Both relate such pads to Chaum's dining-cryptographers networks, and Bonawitz et al. name the scheme of Ács and Castelluccia, with a later modification, as closest to theirs. With Zswap, [Engelmann, Kerber, Kohlweiss and Volkhov](https://eprint.iacr.org/2022/1002) allow parties to merge their transactions non-interactively.

It is open how to handle parties who are corrupted during a session, to hide the partition from the joiner, or to identify a party who aborts. Ruffing and Moreno-Sanchez exclude a disruptive party by opening the pads of a failed run, which shows a difference of each party's blinders and none of its values. Opening ours would show the nets.

### Wallet prototype

[The prototype](../../code/systems/lattice-node-design) implements delivery, the device's rules, the wallet and undo according to Appendix A, Sections 3 and 7 to 9 and rule K6. No circuit is altered by any of this. Because it has no codes, it binds each retry to the inputs of the first attempt instead of applying rule TK.

#### 1. What is built

- **Identifiers and transparent coins:** the txid and the sighash, a set of unspent coins and rule K6, where transparent inputs are signed with ML-DSA-87.
- **Keys, addresses and slots,** for single and shared accounts, with memos, sent records and mints. The KEM options are L34, MK and IV.
- **Approval:** rules A1 to A5, the numbers on A6's screen, and A7's signatures, for up to 15 cells. It is a pure function of the seed, the request, the device's randomness and the user's answer, and its checks can be deleted one at a time. Both signature variants run, but the standard one is verified here only outside the circuit.
- **The host:** Scan, Build, Prove, fee rungs, the retry rule below, and the joint session, with all parties in one process.
- **Mode W,** with its test of the evidence file, and **undo** records for validators, with pruning of the window. The test on commitments uses one random linear map for the whole process, where the specification draws one per file.

Constants are scaled down, to $E=32$, $G=8$ and a finality depth of 6, with shorter grids and deadlines.

**The input-tied retry rule.** If a retry spends one of the notes that the first attempt spends, Theorem D of Appendix B lets only one of them run. The cell design builds on this in its Section B.7, and we follow it. Before each approval the host logs an *entry* for the build, and a retry *names* the entries that it replaces. An entry is *tied* if the retry spends one of its inputs. It is also tied if the retry spends an *heir*, an own note that descends from some other spend of those inputs. In outline, there are four rules.

- **Y1** refuses if a named entry has been executed.
- **Y2** spends the named entries' inputs, or else their heirs. It waits while one of them is pending and untied, unless that entry is *empty*, with no inputs at all.
- **Y3** lets a delegated prover have this build's signatures only if each named entry that is untied and nonempty was already dead $\mathsf{fin}$ blocks below Build's anchor.
- **Y4** refuses if a pending entry that is not tied, or a recent transaction, pays the same payee, or might. The user may *waive* this.

Let $C$ be the chain that Build reads, $h$ its anchor height and $u=4c-1$. At full size $\mathsf{fin}=128$, and deadlines range over $`0\le\mathsf{dl}-x<2E`$. Since our nullifiers change between versions, the terms need new definitions.

- *Entries.* An entry holds the txid, $m$, $a_F$, its mask's descriptors, its input notes $(\mathsf{cm},e_0)$ and its transparent inputs. Before logging it, the host recomputes each input's $\mathsf{mk}$ and each $\psi$, and checks that $`x\le\mathsf{dl}<x+2E`$ for the default $x$ of $h$. A deadline above the default needs the user's act. A descriptor is *logged* if it lies in a logged mask, under that mask's $m$.
- *Status.* An entry is *executed* if $C$ holds its txid, which a wallet that reads only the stream sees as $a_F$ if $u$ is in the entry's mask, and otherwise as $a_F$ beside an input's nullifier. Otherwise it is *dead* if $\mathsf{dl}\le h$, its branch has ended by $h$, or any nullifier of an input is a $`\mathsf{tg}_0`$ by $h$. Otherwise it is *pending*.
- *Own positions and heirs.* A position is *own* if it is logged, shows a held note's nullifier as $`\mathsf{tg}_0`$, or is opened by Sent. A version with an own transparent input is own too. The trial Own alone only credits a note. An heir of an entry is a held note that sits at a logged descriptor, or is a $`\mathsf{cm}_F`$ whose position $u-3$ is own. In both cases its version has another txid than the entry and spent an input or an heir of the entry.
- *Seen entries.* A version with an own position and no logged $m$, such as a clone's, becomes a *seen* entry. For the least expiry $x$ read, it gets the deadline $x+2E-1$ and the height $x-2E-G$. Its inputs are skipped until the greatest expiry read, and then spent first.
- *Windows.* Y1 reads the chain from $\mathsf{dl}-2E-G$, or for a seen entry from its height. It also refuses if $C$ holds a named entry's logged payment descriptor. Y4 reads from $h-G-1{,}152$, or from the least named height if that is lower, and also reads the payees of executed entries until their deadlines. Elsewhere $G+1{,}152$ replaces the cell design's 1,216.
- *Prove* releases only on a chain that holds block $h$, at an anchor no lower than $h$. It stops if $C$ holds any nullifier of an input, and builds again if $x>\mathsf{dl}$. Relays refuse a rebuild over a live version, so it waits until 15 blocks below the greatest expiry proved or read for a tied entry.

**Lemma TY (input-tied retries).** Take the hypotheses of Theorem AP above. As in Lemma Y of [the cell design](cell-design.md) (Section C.8), assume valid chains, hosts that read whole bodies, a scan that starts early enough, uncorrupted hosts and members, and no version with two approved masks on accounts of one host or seed. Let joint sessions use fresh randomness. Suppose that a build $B$, not a cancellation, is made under Y1 to Y3 at block $h$ of $C$, and names a nonempty entry $A\ne B$.

- (a) If $A$ is tied, no chain executes both.
- (b) Otherwise, (1) no chain that holds block $h$ of $C$ executes both. (2) If a delegate got the signatures of $B$, none that holds block $h-\mathsf{fin}$ does. (3) If they and the blinders of $B$ stay with hosts that run Prove, and the mask of $A$ holds an output or $u$, no chain at all does, assuming clause (iii) of Theorem V of Appendix B.
- (c) Two distinct builds that name $A$ exclude each other if both spend all the inputs of $A$ that they hold, and one input is listed, held and unspent in both views.

*Proof.* (a) A shared note is spent once by Theorem D, and a shared transparent input by K6. An heir's commitment fixes $\psi$, and so its descriptor, which has $\mathsf{au}=\mathsf{ak}$ and was approved, by Theorem A(b). (For a $`\mathsf{cm}_F`$ that is not logged, this is because Hello gives $u$ and $u-3$ one owner.) The blinder is fresh for each intent $V$, so a chain that executes $B$ also executes the build that made the heir, and that build's masks ran. Induct down to a build other than $A$ that spends an input of $A$, which leaves no room for $A$.

(b) A nonempty entry's mask holds a spend or $u$, so by Theorem AP(b) it can run only at heights up to $\mathsf{dl}$. The end of its branch acts in the same way (K3). It cannot run below $\mathsf{dl}-2E-G+2$, or below $x-2E-G+65$ if it is a seen entry, so Y1 would have read it had it run by $h$. By Y2 it is dead at $h$, and by Y3 at $h-\mathsf{fin}$ if a delegate proves. So either its deadline has passed, or a nullifier of an input has been published. In the second case that input is spent, by Theorem A(a), and not by $A$, so Theorem D bars $A$. This gives (1) and (2). For (3), the assumed clause says that an accepted stamp's anchor descends from one at which a root $d_i$ of $B$ was released. Only hosts hold its blinder, and Prove takes that anchor at or after block $h$ of $C$. So any chain $C'$ that executes $B$ records the same values as $C$ up to $h$, though perhaps by other transactions. If $C'$ executes $A$ by $h$, then $C$ records the commitment of an output of $A$'s mask, or its $`\mathsf{cm}_F`$. Only the txid of $A$ can record that value, since the blinder is fresh, so $C$ holds the txid, against Y1. If $C'$ executes $A$ above $h$, then $A$ is dead at $h$ through a nullifier, which $C'$ also records by $h$, and Theorem D bars $A$.

(c) By Y2, both builds spend the common input. ∎

The condition on the mask in (3) cannot be dropped. When $A$ is a joint payment in which the account only spends, co-payers can make $A$ and a second spend of the same note record the same values, then mine one of the two on each fork.

Two of the definitions look arbitrary, but the obvious alternatives can pay twice. First, an entry is not dead merely because its transparent input was spent. The anchor does not cover purely transparent transactions, so a fork without the spender has the same anchors, and can mine both attempts. Second, a co-payer's $a_F$ counts neither as logged nor, by itself, as a sign of execution. The co-payer can have it mined alone, which would otherwise fake an execution, or with the account's change key fake an heir.

The rule has two costs. A seen entry lasts 7.1 days, against one day in the cell design. And a reorganization that changes an input's epoch or fee unties the entry, so the retry must wait for its deadline.

#### 2. Measurements

Delivery adds very little to the time that it takes to make a payment. The sizes below come from [the delivery test](../../code/systems/lattice-node-design/delivery.out). [The times](../../code/systems/lattice-node-design/times/tables.out) are for one account, and each is the lowest median of 14 runs.

| | L34 | MK | IV |
|-|-|-|-|
| Address, bytes | 1,507 | 1,667 | 53 |
| Body of the reference payment without a code, bytes | 2,454 | 2,582 | 966 |
| Scanning someone else's cell, ms | 0.12 | 1.6 | 0.05 |
| Scanning a cell that pays the account, ms | 0.13 | 1.6 | 0.07 |
| Build on the host, ms | 0.32 | 0.51 | 0.30 |

MK scans slowly because it makes eight decapsulations per cell, in portable code. With L34, we compute that scanning 100 transactions per second takes about 17 core-minutes per day for each account.

With real L34 slots, the wallet sends 288 kB for the reference payment, counting the slim form and the body. Delivery changes no circuit, and Appendix H, Section 3 gives the proving times.

For the device we [count operations](../../code/systems/lattice-node-design/device_costs.out), averaging over 300 approvals with nothing cached. The counts move with the number of signing attempts, from 69 to 76 Poseidon permutations across the six runs of the Poseidon variant, so we give means over the runs. A whole approval takes about 73 Poseidon and 170 Keccak permutations in the Poseidon variant, or 40 and 250 in the standard variant. Both variants also need about 156,000 products modulo $q$, one encapsulation and, with L34, 68 BLAKE2b blocks beyond those of the transaction's identifiers.

#### 3. Tests

The delivery test runs on real proofs, under each KEM option. It pays, shields and unshields, and it spends from a 2-of-3 account, from two accounts and jointly. It also renews a payment after a reorganization and spends old notes. The wallets are then restored from their seeds (all three, for the 2-of-3 account), and the notes that they find add up to the shielded pool.

[Three adversarial tests](../../code/systems/lattice-node-design/fuzz.out) need too many transactions for real proofs, so they check the facts of Appendix A, Section 2 directly. They use ideal signatures and a toy KEM, and the first runs again with real signatures under each real KEM option. Several hundred runs also execute the steps themselves, on ideal objects with real signatures, and the verdicts agree.

**Scripted attacks.** All 67 attacks, each aimed at a single rule, fail. Once the targeted rule is removed, the script counts 55 as successful. One of them succeeds only because the user approves a screen that displays the loss. Another is scored solely by its screen, which shows a user's transparent coin as kept when it goes to a shared account. Three others cost no funds: a needless prompt, a release whose expiry is not the default for its anchor, and a joint payment whose deadline, within the user's bound yet not the default, marks it to a prover. The test of the branch id is attacked on a second branch that keeps no deadline.

**A malicious host.** The host edits its plans at random and asks for up to seven approvals in a session. In 7,000 sessions, 1,916 of them mined, no account lost more than its executed screens showed, every line shown was delivered, Sent was exact, and no false note was credited. The test, over runs of 4,000 sessions, [detects 20 of 33 deletions](../../code/systems/lattice-node-design/tests/fuzz_deletions.out) of a device rule. Of the others, twelve are among the deletions of Section 4 and the last is the one scored by its screen. The host never edits a request's KEM seed, text or deadline.

**Malicious disks and network.** Here the hosts are honest, but the adversary wipes, clones and rolls back their files, replays their randomness, controls delegated provers and reorganizes the chain. In 4,819 builds, no note was lost, no cache disagreed with a fresh scan, undoing blocks matched a full replay, and no wallet stayed locked out. But some requests were paid twice (Section 4).

**Evidence files.** Mode W's test of an evidence file, run with real proofs, rejects every one of the [35 attacks](../../code/systems/lattice-node-design/tests/file_attacks.out) aimed at it.

#### 4. What the tests show

**Paying twice.** The test with malicious disks and network counts one double payment per pair of mined builds settling the same request. Its 4,819 builds yield 169, a rate of 3.5%. The simulated user had waived the host's warnings in 102 of them. For 31, the first payment recorded no payee; for 20, it was not in the window that rule Y4 searches; and for 16, the host knew nothing of it. Run on [16 seeds](../../code/systems/lattice-node-design/tests/fuzz_seeds.out), its rate varies between 3.4% and 4.3%.

The output lists the 169 as `unnamed doubles`. Its other counter, `DOUBLE PAY`, is for the narrower case in which the earlier attempt is logged under the id that the retry names, and it finds none. Yet a log can hold attempts at one request under several ids; a retry in the test names only the first. Each of the 16 runs has 4 to 16 named retries that paid twice although the other attempt was in their log, at most two of them with no waiver. The rule joins all the entries that a retry names under one id, and the code does not (Section 5).

**The other 12 deletions.** [A list](../../code/systems/lattice-node-design/fuzz_kept.txt) gives the reason for each rule whose deletion scores no win.

- An address must be payable. Otherwise a malformed MK key produces an all-zero ciphertext and the payment is burned; the run under MK demonstrates this. Under L34 every string of the right length is payable, so the rule does not catch an address that the host has altered. Only the user does, by comparing the fingerprint on the screen with the payee's (duty U3).
- We argue that nine device rules are implied by other rules, a fact or the ledger.
- No guarantee needs the zero lock time and expiry of A3. The deadline binds the mask that holds $u$, and an expiry only ends the payment sooner, as a host can by withholding it.
- No guarantee needs the device's test that $u-3$ lies in the mask with $u$. A descriptor repeated there repeats the key of the fee note, which loses nothing, and a malicious host could repeat an own dummy as well. What Lemma TY uses is Hello's test that $u$ and $u-3$ have one owner. Without it, a co-payer who holds the user's viewing key passes its fee slot off as an heir, a request is paid twice, and the device would sign.

#### 5. Departures from the specification

The wallet prototype runs in one process, at scaled constants, on one branch but for the attacks on the branch id, and with no reorganization deeper than $\mathsf{fin}$. It is not constant time, it lacks the KEM option D87, and it tests almost nothing about privacy.

**The device** implements only APPROVE, leaving out the call ATTEST and the cell design's ENROL, SHOW and EXPORT. Screens, paging and the double run are absent, and it draws its randomness without first waiting for the approval. Refusals come back before the approval and identify the rule that failed. Kept notes are counted in a single total, while the specification counts them per account. The simulated user does not compare the banner, nor the branch.

**Derivations** differ in three places. An account's index has 8 bytes instead of 16. The intent $V$ and the standard variant's signing randomness omit the text that identifies the implementation. And the point at which an evidence file is tested hashes the branch in place of the network.

**The host** has no cancels, birthdays or reading at stream level, and it does not prune refused entries from its log. Of the tests on a received plan it runs only $\mathsf{id}=\mathsf{mk}$. It keeps none of the timing rules: the wait until 15 blocks before expiry, the time of a renewal, the fixed release delay, and the sync waits with their cap $M$ (Appendix A, Section 8). There are no private links between hosts, and in profile N the test harness reads the ledger's epoch trees in place of the wallet. The rules that the host does have differ as follows.

- A retry names one id, and the entries that it names are not joined under that id.
- Rule Y4 does not refuse when a named input's spender is no entry or a seen one. Heirs are taken in search order instead of by position.
- In a joint session, Hello tests neither the floor nor any label position but $u-3$. The host does not test $\mathsf{com}$ separately, and Prove does not stop when an own input is spent.
- The fixed fee is $`\varphi=4c\,b_{\min}`$, with no term for transparent actions. Neither $G\le144$ nor the limit of one renewal is enforced.

### Retries: the pad as a one-time token

We show that under rule TK (Appendix A, Section 9) at most one payment runs under one code, and that honest hosts can carry this guarantee past the end of the code's range. We then show what a fixed release delay hides.

The results on paying once hold given witnesses. They exclude forgeries, the collision event $\mathsf{Col}$ of Appendix B, and collisions of the PRF $\mathrm F$ with itself or with $\mathrm{B2}$, and they assume that fewer of the account's keys have leaked than its threshold. We write $t$ for the height at which a version is mined and $T$ for the tip in a host's view. The constants are $\mathsf{fin}=128$ and $\Lambda=\Omega=2{,}048$, and an epoch has $E\ge\Lambda+\Omega$ blocks. Here a chain *records* a pad when a mined version publishes it, although a pad joins no epoch's set.

#### 0. The idea

Rule K4 already refuses a repeated pad, and only the account's own approval can get one of its pads recorded (Theorem A(b) of Appendix B). So if every attempt to pay a debt has the same pad, the validators will refuse the second, and no stranger can use the pad up first. Rule TK derives the pad from a *code* $\mathsf{rid}=(\mathsf{xp},\mathsf{id})$ that the device shows on its screen.

The difficulty is that validators forget. They keep a pad for at least $E$ blocks past its version's expiry, and may prune it after that. The height $\mathsf{xp}$ confines all attempts to a stretch short enough to remember.

Take $\mathsf{xp}=10{,}239$. The device approves a payment under this code only if its deadline lies between 8,191 and 10,239, a range of $\Omega$ blocks. The circuit keeps a version's expiry less than $\Lambda$ blocks before its deadline, so at 6,144 or later. Whichever attempt is mined first, the validators therefore remember its pad at least through height $6{,}144+4{,}096=10{,}240$. By then every other attempt is past its deadline. The device needs no clock, no memory and no view of the chain, and hosts may be cloned or malicious. This is Theorem 1.

A debt may outlast its code's range. The code then moves on to its next *era*, with $\mathsf{xp}$ raised by $\Omega$ and a new pad. While an attempt from the old era might still be mined unseen, a retry publishes both pads. With honest hosts, this makes all attempts of one account under one id exclude each other for good (Theorem 2). A retry, an edit and a cancel all follow that one rule, and nothing remains of the input-tied rule's heirs and seen entries, or of its assumption in Theorem V(iii) of Appendix B.

The rule costs 12 bytes per cell and no hashing in the circuit. Each transparent payee, each joint deal with a floor, and each extra pad takes a position of its own.

The rule does not prevent every double payment. Theorem 2 has hypotheses on hosts, users and forks, and we know of four further cases that it leaves open.

- A retry names no code. (A code that is absent from the chain is lost along with the host's log, as happens for transparent payees, joint deals and payments that keep no record.)
- A code is dropped or lost from the list that a host keeps for a debt.
- Two clones each draw a new code after a payee's reference has run out.
- The payment spends transparent inputs under keys of another seed.

#### 1. The rule

Appendix A, Section 9 states the rule in full. Four kinds of line carry a code's pad. A *pay line* or a *lock* pays under the code, a *hold* repeats an older pad beside a payment, and a *void* uses a pad up to cancel. Rule A2 has the device check $\mathsf{xp}-\Omega\le\mathsf{dl}$ for all four, and $\mathsf{dl}\le\mathsf{xp}$ for the two that pay.

Era $k$ of a code has the height $`\mathsf{xp}_k=\mathsf{xp}+k\Omega`$, and $k(y)$ is the first era with $`y\le\mathsf{xp}_k`$. The era is *live* at a tip $`T<\mathsf{xp}_k+\mathsf{fin}`$. A *reference*, which is a code supplied by the payee, has era 0 only. The proofs use these parts of the host's rules.

- **H1.** Spend only notes that the host holds, or its own transparent inputs. Keep $\mathsf{dl}\le T+\Omega-\mathsf{fin}$. Read the account's own versions, and publish no pad that is already recorded.
- **H2.** Stop if a pad of the debt is recorded, unless it is a void or the user calls it *foreign*, another debt's. Once such a pad is $\mathsf{fin}$ deep, its era is *closed*.
- **H3.** Raise $\mathsf{dl}$ until era $k(\mathsf{dl})$ is closed for none of the debt's drawn codes (those that are not references), and is below no era that the host has logged or read or the user has typed. Wait if the deadline cannot be raised that far. Pay under era $k(\mathsf{dl})$. Hold era $k(\mathsf{dl})-1$, and both these eras of the debt's earlier codes, where they are live and not closed.

Rule H4 serves privacy. A retry that repeats a pad also spends an input of the earlier attempt. If none is left, it waits for the era to end, unless the user says to go on.

**Option I** shortens that wait, in a code's first era, from about 2,300 blocks to about 246. Its idea is that an attempt whose inputs are spent for good can no longer be mined, so its era may as well be closed. The option is off in the specification, and the parameter text turns it on for all hosts or none.

The host that draws a code logs the set $I$ of that build's own inputs. Every later build spends, for each drawn code, the unspent members of $I$ that fit, in order of position and at least one. Members that are not on chain are skipped, and never count as spent. If none is left, the host waits until all are spent $\mathsf{fin}$ deep, the last at height $s$, and then treats the eras up to $k(s)$ as closed. If all of $I$ was spent below the block of a cancel, the cancel is complete only if it voids an era above $k(s)$.

The user may *override* this and build without $I$, as happens automatically if only members off chain are left. Any build under a code with no logged $I$ counts as an override, and so does a rebuild without $I$ in an override's era. An override reopens no closed era, but spending $I$ does not close the era of a logged override. The option's price is that an override which another host has not read can pay twice.

#### 2. Theorems

We assume that every chain held later agrees with a host's view up to height $T-\mathsf{fin}$. An executed mask was approved by an honest member's device (Theorem A of Appendix B), so it obeys A2. If it holds a coded line, then by Theorem Y there and the lemma that transfers it to rule TK,

```math
t\le x\le\mathsf{dl}<x+\Lambda.
```

Theorems 2 and 3 also assume that an account's hosts hold the same notes, and that a drawn $\mathsf{id}$ serves one debt. Among $n$ codes that an account draws with fresh randomness, two share their 8-byte $\mathsf{id}$ with probability at most $n^2/2^{65}$, which is [below](../../code/systems/lattice-node-design/losses.out) $2^{-25}$ for a million codes. Such a repeat pays neither debt twice. But H2, or rule H5 of Appendix A, Section 9, can stop one of the payments until the user calls the pad foreign or drops the codes, which risks paying twice as any drop does.

**Lemma PW (the window).** If one chain records a pad in version 1 and then in version 2, then $t_2>x_1+E$. If the second host keeps H1, and its reading finds every recording of the pad up to $T-\mathsf{fin}$, the pad is not recorded twice at all.

*Proof.* Let version 1 have epoch $j_1$. The set $\mathsf{Fwd}$ keeps its pad through height $\mathsf{cl}(j_1+1)\ge x_1+E$, where $E$ is the lesser length if epochs change length. Within one version, K4 probes position by position. For the second claim, either $t_1\le T-\mathsf{fin}$, and the host reads the pad and stops, or $`t_2>T-\mathsf{fin}+E>\mathsf{dl}_2`$, which is too late. ∎

Lean proves both claims from the effect of K4 ([`window` and `once_lt`](../../lean/systems/lattice-node-design/OnceToken.lean)). For epochs of one length, it also derives the first from K4 itself, in the model of Appendix B (`Ledger.window`).

The next lemma says that a host can trust what it reads of a code, and that reading its own versions is enough. In particular, viewers, payers, provers and co-payers cannot change a code's status.

**Lemma PS (status).** A recorded pad of the code $\mathsf{rid}$ under $\mathsf{ak}$ sits at a pay line, lock, hold or void that was approved under $\mathsf{rid}$. It is a void exactly when $`\mathsf{tg}_0`$ is the code's void commitment $`\mathsf{cm}_{\mathsf{void}}`$. If a signer's host kept H1 and the account's hosts hold the same notes, each of them recognizes the version as its own.

*Proof.* Theorem A(b) gives an approved output with this $(\theta,\mathsf{ak})$. A dummy or own output takes its $\theta$ from $\mathrm{B2}$, so it would make $\mathrm{B2}$ collide with $\mathrm F$. The commitment has one opening, a false $\psi$ cannot be proved, and only a void derives $\mathsf{rcm}$ under the void tag. Last, A2 makes the account spend a note or a transparent input beside a coded line, and by H1 its hosts hold that input. ∎

**Theorem 1 (one code).** Suppose that a chain records the pad of a code $(\mathsf{xp},\mathsf{id})$ of some account, with a deadline $`\mathsf{dl}_1\ge\mathsf{xp}-\Omega`$. Then it records no later line under that account and code with a deadline $`\mathsf{dl}_2\le\mathsf{xp}`$. So at most one pay line or lock under the code is executed, whatever the hosts do.

*Proof.* By Lemma PW, a later line would have

```math
\mathsf{dl}_2\ge t_2>x_1+E>\mathsf{dl}_1-\Lambda+E\ge\mathsf{xp}-\Omega-\Lambda+E\ge\mathsf{xp}.
```

This contradicts $`\mathsf{dl}_2\le\mathsf{xp}`$. ∎

The margin here is small: two lines sharing a pad can both run as soon as their deadlines are $E-\Lambda+65$ apart. It matters, too, which range the circuit accepts. The prototype's default build allows any $`\mathsf{dl}-x<2E`$, and under that range the theorem fails: two attempts with deadline 8,255 can be mined at heights 4,095 and 8,192. The theorem has a Lean proof ([`no_later_line` and `code_once`](../../lean/systems/lattice-node-design/OnceToken.lean)), and Lean also checks both examples (`grid_sharp`, `wide_range_twice`). On K3's grid of expiries the first is sharp (`once_by_deadline_grid`).

**Theorem 2 (all eras of a code).** Let two builds $A$ and $B$ of one account pay under one id, and let all its hosts that use this id keep H1 to H3. The hosts may be clones, have stale views, take typed codes or delegate their proofs, but users call a pad foreign only when it is. Under option I, assume also that there is one set $I$, and that if either build is an override, one of the two is in the other's log. Then at most one of $A$ and $B$ is executed.

*Proof.* Suppose that both are, under eras $a\le b$. If $a=b$, Theorem 1 applies. Otherwise we show that $t_A\le T_B-\mathsf{fin}$. Then $B$'s host *read* $A$, and H2 would have stopped it.

If era $a$ is not live at $T_B$, then $`t_A\le\mathsf{xp}_a\le T_B-\mathsf{fin}`$, so $A$ was read. If it is live, H1 gives $`\mathsf{dl}_B<\mathsf{xp}_{a+1}`$, so $b=a+1$. By H3, $B$ then holds era $a$ or saw it closed.

- *$`B`$ holds era $a$.* If $B$ is mined first, Theorem 1 bars $A$. If $A$ is first, Lemma PW and H1 give $`t_A<t_B-E\le T_B-\mathsf{fin}`$.
- *A recorded pad closed era $a$.* That pad is $\mathsf{fin}$ deep, so it is on every later chain. If it precedes $A$, Theorem 1 bars $A$. Otherwise $A$ is $\mathsf{fin}$ deep too.
- *Option I closed era $a$,* so $a\le k(s)$. If $A$ spends a member of $I$, it is that member's one spender, which is $\mathsf{fin}$ deep. If $A$ saw all of $I$ spent, it saw the same $s$, and paid above $k(s)$. If $A$ is an override in $B$'s log, era $a$ was not closed. If it is an override with $B$ in its log, then $a\ge b$.

It remains that $B$'s host might not look for era $a$ at all. A host that takes a code from an earlier build logs it from the preceding era on. So that earlier build had an era of at least $a+2$, and by H1 era $a$ was no longer live for it. Its host would have read $A$ and stopped, unless it too took the code from a still earlier build, and we finish by induction. ∎

Lean proves the theorem, with option I off or on and with typed codes, but without overrides ([`pays_once`](../../lean/systems/lattice-node-design/EraTokenRule.lean)).

A cancel is covered too, because it acts as $B$ or as the closing pad. A debt may also switch codes, and the holds of H3 then keep the guarantee in force across the switch. Paying from another account is one such switch, even with the same id, as the pad varies with the account.

**Theorem 3 (a change of code).** Under the hypotheses of Theorem 2, let $B$ hold an earlier code of its debt as H3 requires. If that code is a reference, let its one era still be live at $T_B$. Then no other build $A$ that pays or holds under that code, for the account that the code belongs to, is executed along with $B$.

*Proof.* For a drawn code, $B$ records the pad of era $`k(\mathsf{dl}_B)`$: by H3 that era is not closed, and it is live because $`\mathsf{dl}_B>T_B`$. The deadline lies in that era's range, the line is not a void, and $B$ keeps the rules for that code. The same holds for $A$ and era $`k(\mathsf{dl}_A)`$, whether $A$ pays or holds. The proof of Theorem 2 uses nothing else about a payment, and neither does `pays_once`, which counts such a hold as a payment.

For a reference, $B$ holds era 0 or saw it closed. If $A$ pays under it, the first two cases of that proof apply. If $A$ holds it, its deadline may be past $\mathsf{xp}$, but by Lemma PW it cannot record the pad after $B$ or after a closing pad, nor $B$ after $A$. What is left is that $A$ precedes a closing pad. Then $A$ is $\mathsf{fin}$ deep at $T_B$, and H2 would have stopped $B$. ∎

At times, safety involves waiting. The two propositions that follow work out how long, using the defaults of Appendix A, Section 9, which place a version's expiry 54 to 117 blocks above the tip at which it is drawn. The figures come from [a script](../../code/systems/lattice-node-design/waits.out).

**Proposition L (waits).** A retry can meet three waits. Each needs an approval by the account or a fork, so no stranger can lock a debt out.

- *A closing.* The host waits 128 blocks for era $k$ to close, and H1 lets it reach the next era only when $`T>\mathsf{xp}_k-\Omega+\mathsf{fin}`$. For era 0, that tip comes at most 246 blocks after the first Build. Closing a later era can cost up to $\Omega$. Where the deadline shows, as in a joint session, it is never raised, and the host waits until $`x+1{,}216>\mathsf{xp}_k`$. That takes at most 896 blocks in the first era, $\Omega$ in later ones, and less than $2\Omega-1{,}216$ if an era reached by a raised deadline has closed.
- *Inputs spent elsewhere.* The wait of H4 lasts at most $\Omega+\mathsf{fin}+G$ blocks, about 2,300, after an attempt in the code's first era. A later era stays live for up to $\Omega-64+\mathsf{fin}$ blocks past a default deadline, and $\Omega-1+\mathsf{fin}$ past a raised one. The wait is then at most 2,357 blocks by default, 3,445 for a shared account or a joint session, and less than $2\Omega=4{,}096$ after a raised deadline. The input-tied rule waits only 10 to 17 blocks here.
- *Relays* refuse the retry until the earlier version has 15 blocks left, which takes at most 102.

The user can skip the second wait by accepting a link (leak L1 below). The user can skip the first by dropping the codes for a new one, at the risk of paying twice. After that, as after a closing or a change of era, the screens alone no longer show that the attempts exclude each other. A user who distrusts the host must then treat each earlier approval as live until its deadline, which is duty U1 of [the cell design](cell-design.md). In a shared account, a malicious co-signer who gets approvals from enough members with no log can record the pad on a line that the others cannot read. That stops the debt until the user drops its codes.

**Proposition H (horizons).** For someone with no log, an earlier payment can no longer be mined after the following heights.

- $T+181$, if its first release was drawn at tip $T$ and its session stays with that honest host, on default settings. This assumes that strangers cannot renew it (Theorem V(ii) of Appendix B).
- Its deadline, if another holder of $\theta_F$ keeps renewing it. For a Build at tip $T$, that is at most $T+245$ by default, $T+1{,}333$ for a shared account, and $T+1{,}920$ if raised.
- $x+2{,}047$, if all that is known is a version's expiry $x$.
- $\mathsf{xp}$, if all that is known is the code on the screen.

So a retry that names nothing is exposed for 118 to 181 blocks from that tip, even when everyone is honest.

The last theorem concerns release time. In a *round*, a wallet draws the default anchor height $h$ and expiry $x$, proves, and sends exactly $\Delta$ after the draw. If it overruns, it starts a new round. Extra work then only moves the last draw, which matters little to an observer who has only a vague idea of when the wallet began. Call the time from the start to the last draw the *delay*. It consists of the work before the first round, and $\Delta$ for each round that overruns.

**Theorem 4 (time).** Compare two wallets that have the same $\Delta$ and the same lag behind the tip, that prove fresh roots in every round, and whose rounds succeed with positive probability. Given all blocks, reads and requests that the observer sees, let the start be uniform on an interval of length $W$, the same for both wallets. Let the work and its success be independent of the start, of block arrivals and of $(h,x)$. If the delays are $D_1$ and $D_2$, then the two distributions of $h$, $x$ and the time of sending, together with the block times, are within statistical distance

```math
\mathbb E\min(1,\lvert D_1-D_2\rvert/W),
```

where the expectation may be taken under any joint distribution of $D_1$ and $D_2$.

*Proof.* Rounds read blocks only at the draw, so the delay is independent of the start $S$ and of the blocks. Fix the blocks, reads and requests. Both $h$ and $x$ are functions of the tip at the moment $S+D$, and the version is sent $\Delta$ later, so all that is seen is a function of $S+D$. For fixed delays $d_1$ and $d_2$, the uniform variables $S+d_1$ and $S+d_2$ are at distance $\min(1,\lvert d_1-d_2\rvert/W)$. Average over the delays and the blocks. ∎

Thus the work can be seen only against the observer's uncertainty about the start. With a one-hour window, a 0.3 s difference yields a distance under $10^{-4}$. Following a wait that ends on a block, the specification spreads the draw of the start over 8 blocks, which puts $W$ at about 600 s for anyone aware of the wait.

The specification also rebuilds a payment if its first release falls too many blocks after its Build, or if that release leaves no room for a renewal. Both tests look at the tip at Build as well, and for that reason the theorem does not cover them. Either test can give different results for two delays only if some specific block arrives between the two draws, and by default the first has a margin of 64 blocks. The specification lets earlier roots be reused, and this too falls outside the theorem.

#### 3. Leaks

On chain, the pads link nothing. They are PRF values, independent across eras and recorded once. Holds, locks and the inputs that H4 adds can, however, raise the visible number of cells.

The mempool and the payee also see attempts that are never mined. Builds of one era share a pad, which links the dead version to the mined one. If the builds come from one log, H4 normally makes them share a nullifier too. Repeated pads further show which positions carry codes, and so the number of payees. They show edits, cancels and changes of era, and the time of a change shows how long a deadline the account uses. We know of four more leaks. Whether the list is complete is part of Problem P.

- **L1.** A pad repeated on different notes links the mined payment, through the dead version, to whichever transaction spends the dead version's notes. This happens when the user skips the wait of H4, with a reference or a typed code, and when two hosts retry without reading each other.
- **L2.** A payee who gives out one reference twice can test whether the two payers are the same, for 2,176 blocks.
- **L3.** A repeated void also repeats its descriptor and commitment. Joint masks hold no voids.
- **L4.** A renewal looks different from a rebuild, so it shows that the session file survived, and in a joint payment that everyone's did. The delay of a rebuild or of a requested renewal shows the threshold and the signature variant, blurred only by the time that approval takes. So does the first release, to anyone who knows when the payment began. Provers and holders of $\theta_F$ see $\mathsf{dl}-x$, and a raised deadline tells them the first Build's expiry.

Leak L1 is the rule's real price: two hosts that would have paid twice are linked instead. Other ways to choose ids have prices of their own. Ids numbered from the chain would link a dropped version to every later payment to that payee, and fresh ids after a closing would avoid L1 but could pay twice.

Pads also slow healing a little. A hold or void can repeat a dead version's pad two epochs later, when no nullifier repeats any more. It cannot do so three or more epochs later, if its era is live and H1 is kept. This is part (c) of the proposition on rule FX under rule TK in Appendix E (windows and sync).

#### 4. Sizing the delay

The fixed delay plugs a small leak. The default anchor changes once per 8 blocks (600 s). If two wallets' times from draw to send differ by $\delta$ seconds, the slower one's probability of sending under an anchor that has already changed is then higher by about $\delta/600$, no matter how little the observer knows about the start.

The next question is how long $\Delta$ should be. Steps that use column pads can fail and be tried again. Model the hash and the commitments as random. Lemma R2 of Appendix C (column pads) then bounds the probability that a try fails by 0.439, or by 0.464 with the challenge cap. We prove no better bound, although no stored run of the prototype gets to a second try. A round for one cell is made up of three steps like these plus two others. For steps that last $\tau$, the round overruns only if fewer than three of $\lfloor\Delta/\tau\rfloor-2$ tries succeed. The default build has the cap, so we take 0.464, and [the probabilities](../../code/systems/lattice-node-design/bounds.out) come out as follows.

| Time per step | $\Delta=1$ s | 2 s | 4 s | 10 s |
|-|-|-|-|-|
| 60 ms | $2^{-8}$ | $2^{-25}$ | $2^{-59}$ | $2^{-167}$ |
| 95 ms | $2^{-3}$ | $2^{-13}$ | $2^{-34}$ | $2^{-101}$ |
| 400 ms | 1 | 0.85 | $2^{-3}$ | $2^{-17}$ |

The table gives the two other steps a fixed time, but the masking step repeats its last round and can restart. The prototype makes [roughly 2.3 attempts](../../code/systems/lattice-node-design/tests/release_counts.out) per run, each shorter than a step. If each further attempt took a whole step and failed with probability 0.56, the entries for 60 ms [would be](../../code/systems/lattice-node-design/losses.out) $2^{-19}$ at 2 s and $2^{-130}$ at 10 s, restarts apart. The PRF term for the pads comes on top, and against a co-signer's host that shares the pad key each entry is multiplied by the number of hash queries, as for Lemma R2.

Theorem 4 is valid for all values of $\Delta$, and an overrun lengthens the delay by just $\Delta$. Our choice is $\Delta=2c$ seconds for $c$ cells, compared with 0.2 to 0.4 s of measured work. The margin of 2 s shrinks quickly when a round has more to prove. At 60 ms per step, the bound on an overrun is $2^{-15}$ with six padded steps in place of three, and 0.6 with 18. At 400 ms per step it guarantees almost nothing even for three. For that reason, such wallets prove for two anchors instead.

An observer who knows the start does notice overruns. At 60 ms per step, hiding them as well as Theorem RF hides refusals calls for 8.3 s, or 10.4 s with the further attempts counted in this way. Even a delay that long would leave a threshold visible, as the signature steps come before the round and have no fixed duration.

The sync wait of Appendix A, Section 8 needs spare tries for the same reason. For an overrun probability of $2^{-40}$ it must allow about 3.9 tries per step over 40 steps, 2.2 over 1,000 and 2.0 over 4,000. For $2^{-136}$ the figures are 6.8, 2.5 and 2.2. Over $10^5$ steps, either probability needs about 1.9. An overrun there moves no clock; the note is simply not yet spendable. An online wallet has 1,931 blocks between reading an epoch and first needing it, or 779 for a joint session, so it is wallets back from sleep that wait.

#### 5. Lean and simulations

Two Lean files check the arithmetic of heights and eras. [The first](../../lean/systems/lattice-node-design/OnceToken.lean) has Lemma PW and Theorem 1, and [the second](../../lean/systems/lattice-node-design/EraTokenRule.lean) has Theorem 2 without overrides. Both take as hypotheses the effects of K3 and K4, Lemma PS, the ranges, the host's rules and the bound on forks. The second also takes Lemma PW, and that a note is spent once. Instances at the constants above show that the hypotheses can be met (`nonvac`, `nonvac_hold`, `nonvac_typed`). Others show a double payment if a live era is not held (`needHold`), if a void counts before it is $\mathsf{fin}$ deep (`needDepth`), or if option I closes an era on one member of $I$ (`needAll`).

The rule is run with ideal facts, with and without option I, in [a simulation](../../code/systems/lattice-node-design/models/retry_rule.out). Its adversary mines any legal version of any approval, forks the chain, and clones, wipes and rolls back the hosts. The model omits references, locks, foreign pads, several accounts or payees, transparent inputs and joint sessions. Across 230,000 builds of each kind, 30,000 of them at the specified constants, no double payment is of a kind excluded by Theorems 1 to 3. Each traces to a retry that names nothing, to a code dropped or lost, or, under option I, to an override. Each of 14 changes to the rules admits an excluded double payment or a payment after a cancel. Leak L1 between hosts turns up in 0.7% of default builds at the specified constants, with three hosts that are often cloned and wiped, and in 0.3% when they are calm.

When the proofs are real, [K4 rejects](../../code/systems/lattice-node-design/tests/retry_pad.out) a second attempt that reuses a pad with other inputs. [Another test](../../code/systems/lattice-node-design/tests/deadline_range.out) mines both attempts of Section 2, at heights 4,095 and 8,192, under the wide range. Narrowing the range to $\Lambda$ leaves the first attempt without a proof.

#### 6. What the rule uses

The guarantee needs little of the design. Beside spend authority it uses the output fact, K3, K4, the range of $\mathsf{dl}-x$ and A2. Rule K8 therefore fixes the pad and its derivations, $\Lambda$, $\Omega$ and the inequality $E\ge\Lambda+\Omega$ for good. The cell design has no pads, so a token there would take an input slot. Whether the rule fits the pads of [the hash-node design](hash-node-design.md) is open.

The transfer lemma of Appendix B carries the integrity results over to rule TK, and Appendix E (windows and sync) does the same for its own results. Neither gives privacy for the whole design, where one $\theta$ now keys a pad and several descriptors, and L1 to L4 join the leaks. That Sent lists exactly the right payments when it works by code is only sketched.

#### 7. Related work and open problems

A token that is unique within a period recalls the serial numbers of [Camenisch et al.](https://eprint.iacr.org/2006/454), which limit how often an anonymous credential can be shown in each period. The fixed delay answers a leak of the kind that [Tramèr, Boneh and Paterson](https://eprint.iacr.org/2020/220) found in Zcash, where the time to make a proof depended on the amount paid.

Must two hosts that retry unseen either be linked, pay twice or wait? Theorem (link or wait) of [the page on paying once](../wallets/paying-once.md) is a barrier of this kind for one signer in the recursive design, and we do not know whether every rule here faces the same choice. Other open cases all involve hosts with no log: a retry that names nothing, members of a shared account who are given two codes for one debt, and one debt paid from two accounts.

### Relay: gossiping single versions only (rule SV)

Rule SV (Appendix A, Section 10) is relay policy, and changes no consensus rule. We bound the traffic that it lets an attacker force on one relay, and ask when that traffic has to be paid for. A version is *valid* if its object, a slim form, passes the check $\mathrm{DecideS}$ of Appendix G. That check runs $\mathrm{Dec}$ on the decoded object, so under Assumption X its roots are true and approved (Theorems F and A of Appendix B). Each object costs every relay 288.5 kB, body included, and 29 ms (Appendix H, Section 3), and [a script](../../code/systems/lattice-node-design/waits.out) computes the loads below from these figures.

#### 0. The idea

Any subset of a stamp is a stamp, so anyone can merge or cut without paying a fee. Suppose that a relay saved memory by giving up its single payments for an aggregate that covers them. Strangers could then change its pool for free, and one eviction would remove a whole aggregate. In [a simulation](../../code/systems/lattice-node-design/models/replacing_relays.out) of 20 such relays, an attacker keeps all honest versions out, or empties 19 of the 20 pools, for one fee. A relay can defend its pool by cutting the conflicting root out, but the attacker then forces 20 to 136 cuts for that fee. [The page on relaying merged proofs](../wallets/merged-proof-relay.md) explores such rules further.

So under rule SV relays gossip only single versions, and their pools never read an aggregate. An aggregate is just a cache, which a block prover may pull over one hop. No merge or cut can then replace a version, evict it or keep it out (the sketch on caches, below). This costs no bandwidth, since wallets release alone and each version floods the network once anyway. It costs memory.

It remains to stop a spender from sending version after version at no cost. For that, a relay keeps a *record* of each version that enters its pool, even after the version has left. The record bars other versions of the same notes until it is nearly expired, apart from two fee bumps. Expiries are 64 blocks apart, so a funded note buys three entries per 64 blocks. The spender can end records sooner by getting a conflicting position mined, but each position takes block space and a fee, and ends at most six.

#### 1. The rule

We recall what the proofs need of clauses S1 to S8.

- A version's *keys* are $a_F$, each $`\mathsf{tg}_0`$, each $`\mathsf{tg}_1`$ and each transparent input. ($`\mathsf{cm}_F`$ needs no key of its own, since it fixes $a_F$.) Its last usable height is $`x^*`$, the lesser of $x$ and the end of the branch, and it has $`\mathsf{left}=x^*-\text{tip}`$ blocks left.
- It pays $2^r\varphi_0$ on *rung* $r=0,1$ or $2$, where $\varphi_0$ is its base fee. The base fee of one cell is $`\varphi_1=4b_{\min}`$.
- By S2, it can enter only with an anchor block $h$ at least 8 deep and with $\mathsf{left}\ge24$. A block prover asks only $\mathsf{left}\ge2$ of versions from the peers that it chose.
- By S3, it must *pass* every live record on its keys. It passes the record of $W$ either **(a)** as a bump, with the same txid, a higher rung and no lower $`x^*`$, or **(b)** as a successor, with a higher $`x^*`$ once $W$ has under 16 blocks left (12 for the same txid). Case (b) also needs no lower rung if $W$ is pooled or has the same txid.
- A pooled version that is passed leaves the pool, but keeps its record. A record is *live* until the tip reaches $`x^*`$, a block shows one of its keys, or a reorganization invalidates its version.
- By S4, an entry that overfills the pool of $N$ versions evicts another at random, with weight $2^{-r}$. An evicted version keeps its record and may *return* once.
- By S5, a relay fetches in two *intakes*, from chosen and from inbound peers. Each admits $\rho$ cells per block interval and has a budget for wasted bytes.

For blocks of $B$ cells we take $N=16B$ and $\rho=2B$. A *mined position* is a position, fee slot or transparent input of a connected block. It costs $`b_{\min}`$ and block space.

The rule needs $8\mid G$ and $120\le G\le144$. A default version has at least $G-74$ blocks left when drawn. Allowing 8 for the delay, 8 for a joint session's older anchor and 2 for lag still leaves 28, above the 24 of S2. Wallets must send a renewal at a tip between $x-11$ and $x-7$. They must prove a cancel or rebuild ahead, and send it at 15 blocks left on the highest rung that they have read, which gives it four blocks' start on a renewal.

#### 2. Lemmas

These concern one relay. We read $\mathsf{left}$ at the greatest height that it has seen, and assume that its tip never falls 48 blocks below that.

**Lemma SV1 (stability).** Let a version pass S1 and S2. On every chain through its anchor block $h$, it can be mined at every height above the tip at its entry and up to $`x^*`$, unless a block above $h$ shows one of its keys. If one does, S2 fails. (We leave aside the test of the shielded pool's total in K6.)

*Proof.* At such a height $t$, the inequality $`x-G\le h<t`$ gives K3 and K2. The rules on transparent inputs read only spent sets and data at or below $h$, and K4 can fail only on a newly shown value. Conversely, an equal $`\mathsf{tg}_1`$, or a $`\mathsf{tg}_0`$ equal to a $`\mathsf{tg}_1`$, meets $\mathsf{Fwd}$ or $\mathsf{Bw}$ because $t\le x$, as in the cases of Theorem D of Appendix B. Equal values of $`\mathsf{tg}_0`$ give equal values of $`\mathsf{tg}_1`$, and S2 tests $a_F$ directly. ∎

So a reorganization of depth at most 8 removes no pooled object's anchor, whoever lifted it. At the greatest height seen, every pooled anchor also lies at or below the height $`h^*`$ to which a block prover lifts.

**Lemma SV2 (records).** One key has at most 3 live records for each $`x^*`$, at most 3 with $\mathsf{left}\ge16$, and at most 6 in all. At most one of their versions is pooled.

*Proof.* Order the records by entry. Each passed all earlier ones, so $`x^*`$ never falls, and any earlier pooled version left the pool. At equal $`x^*`$ only case (a) passes, and there are three rungs. A record with $\mathsf{left}\ge16$ has always had that many, so among those too only (a) applied. The others lie within fewer than 64 heights. So they have one $`x^*`$, or else one expiry and the end of the branch, and then no record lies above them. A return makes no record, and adds no second pooled version: one that entered after the returning version passed its record, and so cannot be passed by it, while an earlier one left the pool for good. ∎

**Lemma SV3 (mined positions).** One mined position ends at most 6 records, and it ends all the records of a txid together.

*Proof.* The versions that an output hits share its pad. Those hit by a fee slot share $a_F$, and those hit by a transparent input share that input. Those hit by a spend all spend the same note. Their expiries and that of the mined version lie within fewer than $E$ heights, so in two adjacent epochs $j$ and $j+1$, and all of them show $`\mathsf{nf}_{j+1}`$. Apply Lemma SV2 to the shared key. Versions of one txid share $a_F$, their outputs and their transparent inputs, and by the same argument a nullifier of each note that they spend. So they are hit together. ∎

**Lemma SV4 (returns).** A returning version passes no pooled version, though it evicts like any other entry.

*Proof.* Let $V$ return. A later record on a shared key passed $V$, so $V$ cannot pass it. An earlier version left the pool when $V$ first entered, and cannot pass $V$ to come back. ∎

#### 3. Theorems

**Theorem IN (ingress).** Let a relay start with no records, and make $e$ of them over some period. Then at most $2e$ objects enter its pool, and all other objects that it fetches fall within the waste budgets of S5. Moreover

```math
e\le6\,\mathsf{mined}+3\sum_x n_x+A+\mathsf{live}.
```

Here $\mathsf{mined}$ counts mined positions, each time that their block is connected, and $n_x$ counts the funded notes and transparent inputs used at expiry $x$. The term $A$ counts records lost to deep reorganizations and restarts, and $\mathsf{live}$ those still live. Each $3n_x$ may be replaced by $1.75/\varphi_1$ times the value of those inputs.

*Proof.* A record is made by one entry and allows one return. A request reserves its size from its intake's budget, and only an entry or unsent bytes are refunded, so failed, dropped and canceled fetches all count as waste there, although S5 charges a canceled one nothing from the peer's own budget. A record is live, or lost, or ended by a mined position (Lemma SV3), or it expired at $`x^*`$. A version pays at least $\varphi_0>0$, so it has a funded input. Versions with one $`x^*`$ on one input share a key, so by Lemma SV2 there are at most 3. Those on rung $r$ have disjoint inputs, worth at least $2^r\varphi_1$ for each version, and $1+\frac12+\frac14=1.75$. ∎

The bound on waste is only as good as those budgets, which we have not sized. An invalid object travels just one hop. But links are free, so an attacker with many identities can use up the inbound budget, at the cost of its own upload.

Theorem IN lets traffic grow with the notes that an attacker merely owns. We would rather tie it to fees paid, and we can near an honest block prover whose blocks have room. Whatever is offered there is soon mined, or ended by something else that is.

**Theorem PT (paid traffic).** Let $M$ be an honest block prover. Let $V$ be pooled, at $M$'s tip, at a peer that $M$ chose and that is not a block prover, and let it be announced to $M$. Let the peer serve what $M$ requests at that tip, and let $M$'s intake stay within $\rho$ and its budgets. Suppose that $M$ then finds a block with room while $`\mathsf{left}_V\ge16`$, from a template made after its fetches at that tip. Suppose also that $M$ holds no record of $V$'s txid at a lower $`x^*`$, and that no reorganization ends a record meanwhile. Then by that block a mined position has ended $V$'s record, unless $M$ or the peer evicted $V$, or a version or purely transparent transaction that bars it.

*Proof.* The version leaves the peer only by a mined position, an eviction or a bump, and after a bump we call the new version $V$. The peer serves it, so at $M$ it enters, or the record of some $W$ bars it. If $`\mathsf{left}_W<16`$, that happens only if $W$ is pooled. Otherwise $W$ is pooled or was bumped, and the highest rung of its txid is pooled (Lemma SV3 and S3). Pooled versions are valid, disjoint and anchored at or below $`h^*`$ (Lemmas SV1 and SV2), so the block holds them all. Transparent transactions under S8 are treated alike. ∎

A version enters with at least 24 blocks left. If a share $a$ of all blocks are as in the theorem, and fetches end within a tip, it escapes them with probability at most $(1-a)^7$. A version mined on rung $r$ has then bought at most $r+1$ records, each with one entry and one return, for $2^r\varphi_0$. An attacker does better by killing its own versions with mined positions. That buys 3 entries per position, or 12 per $\varphi_1$, which cost each relay 3.5 MB and 0.35 s. Expiring records and returns can multiply this by 4, and the largest bodies multiply the bytes by 1.5. A miner gets it free, up to its share of positions.

Only Theorem IN applies when blocks are full, or at relays behind a *barrier*. For a barrier, the attacker places one 60-cell version that spends 239 notes at every peer of the block provers. It does so with just 24 blocks left, the last tip at which ordinary relays accept it. Its records keep other versions of those notes from reaching a block prover. The attacker then floods the remaining relays with 717 entries, or 207 MB per relay, and ends the barrier with one mined position. It can do this once for each expiry.

**Theorem EV (eviction).** An entry evicts a given version with probability at most $4/(N+3)$, or $1/N$ on rung 2, independently at each relay. A full pool refuses no rung, and a block prover's full pool fills its block with paying versions. With $N=16B$, a version survives the $4B$ entries that the intakes admit in 75 s with probability at least $1/\mathrm e$, re-entries under S7 apart.

*Proof.* The weights of the $N$ versions other than the new one lie in $[1/4,1]$, and the draw is private. So a version of weight $w$ goes with probability at most $w/(w+(N-1)/4)$, and $(1-4/(16B+3))^{4B}\ge1/\mathrm e$. Clause S4 reads no rung at entry, and pooled versions are valid and disjoint (Lemmas SV1 and SV2). ∎

So censoring by flood means paying for full blocks. An attacker who will pay is hard to stop, because our rule has only three rungs: a flood on the top one costs $4\varphi_1B$ per block and cannot be outbid (Section 5). Large versions suffer most. Intakes and block templates weigh a version by one over its cells, so that it cannot crowd out small ones, and under a flood it waits about $16c$ blocks. For $c>3$ that can outlast it, unless it is bumped.

Eviction comes sooner. Let the intakes admit $4B$ one-cell versions per block on the same rung, and let a block take $B$ from the pool. Then $3B$ of the $16B$ pooled versions are evicted per block, while a version of $c$ cells is mined with probability about $1/(16c)$. So we [estimate](../../code/systems/lattice-node-design/losses.out) that a stay in a lone block prover's pool ends in a block with probability only $1/(1+3c)$: a quarter for one cell, and a tenth for three. An evicted version may return once.

We give the next three claims as sketches.

**Sketch (who can block a version).** These rest on Theorem A of Appendix B.

- **(i)** *Strangers.* Only a valid version changes a relay's state, and one that shares a key with $V$ was approved by one of $V$'s accounts or signed by one of its transparent keys. So a stranger cannot keep $V$ out with a conflicting entry. A stranger can evict it, and its record then bars its own keys until 15 blocks are left, apart from its bumps and, if at least 32 blocks were left, one return. A stranger can also swap its object for another valid one anchored at least 8 deep, and can delay a fetch. With 125 links that delay is at most 18 s from the arrival of the offer's head, 16 s until it falls due and 2 s for a fresh rival request, if intakes, slots and budgets permit.
- **(ii)** *Parties.* A party to $V$ can bar $V$'s keys until a position is mined or 15 blocks are left. It can extend the bar by two bumps per txid, by a renewal if no cancel on that rung or a higher one entered in the four tips before, or by another approved txid, but never past the deadline. A purely transparent transaction bars only its own inputs.
- **(iii)** *Honest peers* are never disconnected. The tests that end a link read only the message and block $h$ under a known branch, and an overloaded peer answers "busy". Strangers can still use up such a peer's budget.

**Sketch (liveness).** Suppose that every honest relay reaches a holder of $V$ over $d$ chosen links, that intakes and peers stay within $\rho$ and their budgets, and that $V$ keeps at least 24 blocks left. Then within $d$ hops every honest relay pools $V$ or holds a live record that bars it, unless a relay on its path holds such a record, or it or a relay on its path has evicted $V$ or pools a purely transparent transaction that bars $V$ (S8). A hop takes at most one tip, or 8 if an offer was lost, and the wallet's own hop needs an inbound slot. After a reorganization of depth at most 8, S7 restores $V$ at any relay that pooled it and saw it mined. But if a conflicting block killed $V$ and was later dropped, only the wallet still holds it.

This says nothing under saturation. We expect rung 0 to stop spreading at more than $8\rho$ distinct valid versions per block. At $B=760$, about ten payments per second, that is 12,000 one-cell versions. It would cost the attacker 47 MB per second, 33 cores of proving, and the fees of every block.

**Sketch (caches).** Pools, records, announcements and the choice of a template never read an aggregate, and aggregates have a traffic budget of their own. So a bad aggregator can cost a block prover work, but never a version. A block prover with no aggregates owes a check for each entry, and one cut and $G/8$ lifts per template. While blocks have room it owes one merge for each entry. When they are full, each template is drawn afresh and takes up to $B$ merges. At 81 ms per entry, an honest load of $B$ entries per block takes 0.8 cores at $B=760$, or 8 at 100 transactions per second. The intakes admit up to four times as many.

Caches help less when blocks are full, since an aggregate rarely fits the random template, and a block prover may cheat toward the ones that it has. And without identities, a miner that proves nothing can be crowded by decoy block proofs, so it must hire a prover.

**Memory.** A relay holds up to $N+10B$ objects: its pool, and ten blocks of mined objects in case of a reorganization. At $B=760$ that is 3.5 GB for the pool (5.3 GB if every version has 60 cells), 2.2 GB for mined objects, 0.1 GB for records and under 3 MB per peer, so 6 to 8 GB in all. At 100 transactions per second it is ten times that, on disk. All of it is a cache. Losing it loses the order of arrival, and readmits the versions that had live records. The intakes admit $4B$ of them per 75 s and a record lives for at most $G-9$ blocks, so there are at most $(G-9)N/4$, about $30N$, when blocks come on time.

**Privacy.** We have no theorem here. Gossip shows neither the groups in which payments are merged nor the roots that a cut keeps, and a payment's own anchor does not reach the chain. But a spy that hears a version first can guess its origin, and every new offer gives it another sample. Observers see the anchor among 8 heights and the rung, and can tell a renewal from a rebuild. Peers can probe a relay's links and records with conflicting or unproved offers, trace links by re-releasing or lifting an object, and spot block provers. A pulled aggregate shows a pool.

#### 4. Design choices

**Gossip contents.** Gossip of single versions loads each relay with 288.5 kB for every payment and ceases to scale around 300 transactions per second, at which rate a relay receives 87 MB each second. Every cheaper option sacrifices something. Bare bodies occupy 2.5 kB, but they carry no authentication, which makes flooding costless. Final proofs occupy 84 kB, yet they leave aggregation in the hands of the party serving the mergeable proof (Appendix G (slim form), Section 7). Batches from an aggregator chosen by the wallet would scale better, but, like aggregates, they change pools, and no rule for them has been settled.

**Why the clauses have this form.** Several simpler clauses seem to fail. If a bump could change the txid, a spender could cycle versions and leave block provers with a record whose version nobody serves. If the lowest rung were evicted first, unminable versions on rung 1 would keep out rung 0. Refusing entries when full would make a race on latency, and a priority by hash could be ground. Asking one peer at a time for a version lets silent peers stall it, while asking all at once wastes fetches on conflicting copies, so S5 fixes each offer's deadline on arrival. And block provers draw afresh for each template, since a priority fixed at entry would take the force from bumps.

**Free filler.** A miner pays fees to itself, so its own positions cost it only proofs, and no relay rule reaches them. It can fill its share of block space, which bloats scans, evidence files and windows. In profile N every validator pays for that filler, which can also push the epoch tree past depth 14 (Appendix E (profile N), Section 4). Consensus could require the base fee and burn a fraction $f$ of it, so that a position costs even a miner $`f\,b_{\min}`$. Appendix A does not.

**Why the price does not move.** The same filler would [drive up a price](../../code/systems/lattice-node-design/models/moving_price.out) that follows the load. Take the price of [the cell design](cell-design.md) (A.9), which targets half-full blocks, without its burn. If a miner with hash share $a$ fills its own blocks, and other blocks are filled to a fraction $l$, the price keeps rising while $a+(1-a)l>1/2$. At $a=0.3$, any load above $2/7$ is enough. Wallets would pay the rise to miners, and a rise past the signed cap would kill slow approvals or mark them on chain.

In that simulation one moving price fares better. It is read at height $x-G$, burns the excess, stores its state in the header and puts a cap on the cells in a block. In the runs, miners with 10 to 40% of the hash rate gain nothing by filling blocks under it, and the price remains stable for demand with elasticity up to 3. After a twentyfold step in demand, 48% of the payments of the following 500 blocks are lost, or 44% if wallets renew once, against 80% at a constant price. Appendix A nevertheless holds $`b_{\min}`$ constant, so that no renewal finds the price above its signed cap. Even with a constant price, a prover or co-signer that holds $\theta_F$ and also mines can bump a payment to its cap and pocket the difference, which is at most $3\varphi$.

#### 5. Simulations

[An exhaustive search](../../code/systems/lattice-node-design/models/relay_search.out) enumerates every offer, draw and block for S2 to S4 at one relay, with up to three notes and three expiries. Across 27 configurations, six of them with reorganizations, it finds no counterexample to Lemmas SV2 to SV4, and the bound $2e$ of Theorem IN is attained. If records do not outlive their versions, a free cycle appears, and if the limit of one return is removed, a free entry appears every 8 tips.

[A simulation of networks](../../code/systems/lattice-node-design/models/relay_network.out) models 8 to 40 relays, with blocks of 5 to 20 cells. Each scripted scenario runs on one seed at each of three sizes. When blocks are not full, scripted scenarios lose no honest payment to junk, stalls, slow offers, false bumps, cycling or barriers. The median wait is one block and the maximum 9, or 16 and 37 under reorganizations of depth 8 and 20. Randomly generated networks whose blocks are not full also lose no payment, but their maximum wait is 18 blocks, or 96 with deep reorganizations.

Floods that fill the blocks, however, cause losses. The table below lists the fraction of honest payments that expire unmined, renewal included, with $4B$ hostile versions per block, over 12 seeds.

| Flood | Honest payments on rung 0 | On rung 2 |
|-|-|-|
| On rung 0 | 72% | 0% |
| On rung 2 | 99% | 69% |

The simulations omit the budgets, uploads, aggregates, purely transparent transactions, proving time, epoch boundaries and real sizes, and use simplified forms of a few tests in S1 and S2. Wallets pass their payments to honest relays with an open inbound slot, and the attacker holds at most 4 inbound links into any relay.

#### 6. Related work and open problems

Most clauses have close analogues in deployed relays. Records extend first-seen relay. Zcash's ZIP 317 charges per action and draws block templates at random by fee weight, and its ZIP 401 evicts at random. Bitcoin Core's `txrequest` schedules fetches across peers, and its pool of extra transactions retains recently replaced or rejected ones. The cell design's mempool (A.9 and A.10 there) faces the same questions.

Several questions are unresolved: the sizes of the S5 budgets, an answer to floods on the top rung and to barriers, a rule for batches, a way to pay for aggregation and uploads, and a stem phase to hide a payment's origin.

## Appendix G. Smaller proofs and cheaper steps

This appendix makes mergeable proofs smaller and steps cheaper, and shows that our changes to the fold fit together. It works inside the fold, so it uses the notation and the theorems of [the lattice merge proof](../recursion/lattice-proof-node.md).

### Slim form

#### 0. Result

A release in its ordinary *loose form* has 497 kB. The *slim form* brings it down to about 286 kB by proving one more step. The result is still an ordinary object, which anyone can merge, lift, cut or rerandomize. To go into a final proof it must first be released again, which takes two more steps.

The extra step takes 46 ms, nearly a quarter of the time for a payment from new notes. We win some of that back by making a step cheaper when it lacks a child, and by not computing any commitment twice.

#### 1. A step that the receiver can mostly rebuild

How can one more step make a proof smaller? A proof pays twice for each column $s_j$ that the receiver does not know. It must send the column's commitment $U_j$ and its evaluation $V_j$ at the sumcheck's last point $r$, which take 10.2 kB together. The column also widens the spread of $z=\sum_jc_js_j$, so that each entry needs more bits. A column that the receiver does know costs nothing. But most columns of a release are masked.

So let $C$ be a public identity step whose only child is the release $o$. The columns of $C$ are mostly the trace of a circuit that verifies $o$. If we show the receiver the short transcript of $o$, it can run that verifier and rebuild the trace. Five columns stay unknown. Two hold the bytes of the child's $z$, and three *stage columns* hold the child's commitments and evaluations. The receiver also lacks 928 wires that depend on these, and they lie in a sixth column, $W_0$.

The slim form $\mathrm{Slim}(o)$ is this encoding of $C$. The sizes are [the prototype's](../../code/systems/lattice-node-design/models/half_width.out).

| Part | kB |
|-|-|
| The *residual*: $z$, less the fold of all entries that the receiver can rebuild | 204.0 |
| The pairs $(U_j,V_j)$ of the five unknown columns, and the child's commitment $U_Y$ | 58.9 |
| The scalars of both transcripts, $C$'s nonce, and the child's messages, challenge shifts, norm and two output claims | 11.9 |
| $C$'s challenges $c_j$, and the column $Y$ of its shortness test | 6.7 |
| The vector that closes $C$'s wiring claim | 4.1 |

The receiver computes the child's digests from the commitments, and runs the child's verifier with the unknown words set to 0. It keeps the entries that do not depend on those words, folds them, and adds the residual to recover $z$. It then commits to and evaluates every column that it has rebuilt in full, which is why those pairs need not be sent. That leaves the pair of $W_0$, which it finds by solving

```math
Az=\sum_jc_jU_j,\qquad \tilde z(r)=\sum_jc_jV_j.
```

These were the verifier's checks, but as with a Schnorr signature sent as challenge and response, the check has only moved. The solved pair goes into the transcript, whose hash must give the $c_j$ that were sent.

The residual is entropy-coded with rANS, and each entry is predicted from those before it. The coder uses integers only, and its model is fixed by the $c_j$, the circuit's layout and the child's norm. The sender must also use the best of 64 nonces, by a fixed integer estimate of the length. The coder comes within 0.3% of the ideal length for its model.

The slim form's verifier, $\mathrm{DecideS}$, decodes the bytes and runs $\mathrm{Dec}$. It also requires the prescribed nonce, the least rank allowed, and at most 290,000 bytes beside the set. And the child that is shown must have the shape of a release: it passes the parser, has the right key, selects no rule, has a child of its own, and has $\mathrm{mb}=1$, the bit that marks a masking step. Public objects of types STRETCH, PCL and TREE may be slimmed without a release, but their encoding is then not unique.

We need to know that the shown child is the real one, that slimming leaks nothing, and that a relay cannot alter the bytes. A release carries some claims of its blinding step, and its verifier multiplies these by the release's challenges $r_i$, $x_i$, $\gamma$ and $\eta$, and by one sumcheck value $m$. Call those its *multipliers*.

**Lemma SL (slim form).** For (a) and (a′), suppose that the conclusion of Theorem C″ (Section 3) holds for the decoded step, and that extraction meets no Module-SIS solution.

- (a) Bytes that decode and pass $\mathrm{Dec}$ are an identity step in mode P, over a child that satisfies the proof relation $`\mathcal R^*_H`$ and has the same header and set.
- (a′) If $\mathrm{DecideS}$ accepts, that child has $\mathrm{mb}=1$. If its multipliers are nonzero, every word shown for it is its true word, except for the carried key claim $v_B$ and the words that a release holds constant. Of those only two linear combinations are bound, so the child's true constants need not pass the parser.
- (b) $\mathrm{Slim}(o)$, and whether it fails, depend only on the bytes of $o$, on $\mathsf{vk}$ and on whether the set is sent, except with probability $65/p$ over the private randomness that checks $o$. So the hiding bounds of Theorems H and H″ pass from a release to its slim form, for every hash $H$. If slimming fails and the sender releases again, each further release adds its bound.
- (c) Prescribing the nonce changes no bound.
- (d) Fix whether the set is sent, and let the child be honest, so that its multipliers are nonzero except with probability below $2^8/p$. If they are, two different strings that $\mathrm{DecideS}$ accepts as the same object $C$ give a Module-SIS solution for $A$.

*Proof.* (a) Decoding produces an object that selects the identity rule, the sent $c_j$ are compared with the real ones, and acceptance is that of $\mathrm{Dec}$.

(a′) By binding (Lemma L1 of the lattice merge proof), a column that the receiver committed itself is the column that the extractor finds, so the constraints hold on it. These columns and $C$'s messages contain the S-box values of the child's transcript hash, which fix all its scalars and its nonce. They contain its challenges, which then fix its shifts, and also its norm, its header and the product of its $\mathrm{mb}$ with the flag that says it is present. Setup checks that this last wire is among those rebuilt. For the carried claims, which we mark with an $A$, they contain

```math
r_{A,i}\,r_i,\quad x_{A,i}\,x_i,\quad m\,\alpha_A,\quad \gamma^2v_A,\quad \varrho_A^2,\quad\varrho_A^3,\quad \eta_A^2,\quad\eta_A^9,
```

and these determine each marked word. The verifier's two sums over the child's messages then fix one combination each of $v_B$ and some of the constant words.

(b) The step $C$ is public and deterministic, so this is data processing. For several attempts, apply it to all the releases together: what is sent, and the number of attempts, are functions of them.

(c) The nonce of a step in mode P was already the prover's choice, and Fiat–Shamir bounds count every query.

(d) The multipliers are 28 uniform challenges and $m$, a nonzero polynomial of degree 15 in the $x_i$, 11 in the $`r_{A,i}`$ and below 160 in $\varrho_A$, which gives the probability. Equal objects have equal commitments, so the rebuilt columns are equal or give a solution. The multipliers are nonzero, so these columns determine the shown words as in (a′), with its two exceptions. But $\mathrm{DecideS}$ fixes the constants, and then the sum over the messages determines $v_B$, whose coefficient is a power of $\eta$. So all shown words are equal, and so are the residuals. Finally, each field has only one encoding. Flags, widths and escapes leave no choice, the coder's states must lie in range and end at a fixed value, and no bits are spare. ∎

So a relay cannot encode $C$ differently. It can still release $C$ again and slim the result, in about 0.16 s, and so mark a copy, as it could in loose form. Peers recognize such duplicates by the version's identifier, and the limit on length keeps any growth to 2%. The maker of a slim form can also hide data in the unbound words and unread entries, as in any step of mode P.

Slimming fails if a word of a commitment or a sumcheck round reaches $2^{254}$, which has probability $2^{-117}$, if the challenge of $W_0$ is not a unit, or if the result is too long. The sender then releases again with fresh randomness. Each slim form also adds one level to the recursion, through which extraction is assumed.

#### 2. Empty slots, name links and caches

**Empty slots.** The circuit has two *slots* $J=0,1$, each with a copy of the verifier, and a flag $f_J$ says whether slot $J$ holds a child. The original fold fills an unused slot with a constant *base object*, and runs the verifier on that. We instead replace the constant 1 by the wire $f_J$ in the slot's verifier, even in the round constants of the hash. When $f_J=0$ these constraints have no constant term, so all zeros satisfy them, and zeros are cheap to prove. No base object is needed. The tests that $z_J$ is short and that bit columns hold bits keep the true constant, for a reason that Section 3 gives.

The test of the child's key becomes $`f_J\cdot\mathsf{vk}=\mathsf{vk}_J`$. The child's wiring and key claims are multiplied by $f_J$, as are some of the checks tabulated in Section 3. The same trick empties the permutations that a rule does not use. Each rule has a selector bit $`t_{\mathsf{id}}`$, and we multiply a permutation's round constants by the sum of the selectors of the rules that use it.

**Name links.** To compute a name, a step spells out the commitment to its output in a column of bits, $\mathrm{Nm}$. Most rules read no name. So we weight the checks on that column by $`\lambda_N=1-\mathrm{mb}-\sum t_{\mathsf{id}}`$, summed over those rules, in which the column is then zero or holds free bits. A release has no name, so the verifier of a final proof must be given the set itself.

**Caches.** A parent needs the commitments and digests of its child's stage columns, which the same process has usually just computed in proving, decoding or checking that child. We keep them in memory, under a checksum whose keys are private to the process. No bytes change. The checksum is affine and forked workers share its keys, so it is not a MAC, and must never be stored or sent.

#### 3. One step of the fold

This section specifies the fold as [our code](../../code/systems/lattice-node-design) runs it, including all of its changes. We prove that a single interactive step is knowledge sound under Condition (T) on the tables and a hypothesis on ideals, both tested by programs, up to the probability of finding a short kernel vector of the commitment key $A$ or the digest key $B$ (Theorem C″ for our fold), and that a release of a true step of shape (a) or (b) in Appendix C, other than Kec, over children that $\mathrm{Dec}$ accepts, hides its witness under the hiding hypotheses of Appendix B, Section 5 (clause B). The changes must be considered jointly. A Keccak step, for instance, stores its integers in the $z_J$ of an empty slot, and emptying a slot therefore must not disable the check that $z_J$ is short.

**What differs.** The table compares our fold with that of Part 4 of [the lattice merge proof](../recursion/lattice-proof-node.md), before its pads.

| Change | Effect on what is verified |
|-|-|
| Empty slots | There is no base object. A child's claims and some links carry its flag $f_J$ |
| Name links and free bit columns | The links that read bit columns carry weights $\lambda_J$ and $\lambda_N$, and there are 7 further lanes |
| Keccak lanes, in the standard variant | 11 more lanes, five of them weighted by $\eta$, and 1,920 linear constraints of a rule, of which 1,804 lie in the lower half |
| The norm relation | Four more values at $\eta$, a third identity $E_2$, and a choice $M_J$ of the child's column |
| Unlinked slots | A child's set may stay unopened, so the relation names the columns that are opened |
| Column pads | 112 coefficients in the first message, and 24 words of each child fixed to 0 |
| The challenge cap, in the Poseidon variant | Four bits for each digit of $c$, and the test $\Vert c_j\Vert^2\le170$ |
| The digest key | Its two halves are equal, so there is one Ring-SIS instance |
| The rank and the norm | The rank is 0, or is left to the rules. The bound is $b_z^2=2^{42}-1+2^{37}$ |
| Room for 52 permutations; pair pads | The placement of wires, and a rule. Only the tables change |
| The slim form; caches | An encoding of a step, and memory. Nothing changes |

**Columns and lanes.** The columns $s_0,\ldots,s_{30}$ are the bytes of $z_0$ and $z_1$ (0 to 3), the stage columns (4 to 9), the wires (10 to 17), $P_0,\ldots,P_3$ (18 to 21), the low and high columns of the three sets (22 to 27), $\mathrm{Nm}$, $Q$ and $Y$. $U_j$ is the commitment of $s_j$ and $V_j$ its value, and $(U^\circ,V^\circ)$ is the same pair for the column that joins the fold with coefficient 1. The flag $`\mathsf{ul}_J`$ is 1 when slot $J$ is *unlinked*, which switches off the link between its set and its child's. It is the flag of Lemma UL (Appendix H). Each reading of a word includes the unit $2^{-256}$.

The assignment $e(i,s)$ has 28 lanes of elements, which depend on the bit $\mathrm{mb}$.

- If $\mathrm{mb}=0$, lane $s$ is the byte reading of half $s\bmod2$ of column $4+\lfloor s/2\rfloor$, less its pad $\sum_ma_{s,m}\binom im$. Also $`z_J=s_{2J}+256s_{2J+1}`$.
- If $\mathrm{mb}=1$, lanes 0 to 5, 12 to 14 and 16 to 21 are the readings in base 16 of columns 4, 5, 7, 8, 6, 9, then 10 to 12, and then 13 to 17 and 24. The other lanes are 0, and column 25 reads the mask $\mathrm{mk}$. Also $z_0=\sum_t16^tx_t$, for the columns $x_t$ numbered 0, 2, 1, 3, 22 and 23, and $z_1=0$.

The entries of $Q$ occupy lanes 28 through 91, and lanes 92 through 131 are the virtual lanes $`t_{\mathsf{id}}\,e(i,15)`$. The remaining lanes are the 7 or 18 lanes of Appendix D, and each carries the factor $`t_{\mathsf{id}}`$ of its rule. The input $X_e$ is given by $e(\lfloor e/2\rfloor,12+(e\bmod2))$. The constraints are split in two: the *lower half* verifies child 0, and the *upper half* verifies child 1 and applies the rule.

**Messages and challenges.** The message $G_1$ is 8,192 words long. Its entries are $`U_0,\ldots,U_{29}`$, two blocks of 64 message words, 54 shifts, the selector $t$, the 112 pad coefficients and 16 *zero words*. Block $J$ starts with $`r_J,x_J,\alpha_J,\varrho_J,v_J,v_{B,J},\eta_J,f_J`$. The remainder of the blocks carries $\mathsf{vk}$, $\mathrm{mb}$, the rank $\mathsf{st}$, the header, three points for openings, and 35 coefficients, including $F_L$, $M_J$ and $\mathsf{ul}_J$. All have fixed places, none of them word 32 of block 0 or words 48 and 49 of either block. The message $G_3$, of 4,096 words, contains $`V_0,\ldots,V_{30}`$, $`\lambda^*`$, $`b^*`$, $(U^\circ,V^\circ)$ and 8 zero words. Within a column of 4,096 words, word $e$ is placed in row $\lfloor e/2\rfloor$ of its lane $e\bmod2$. Every one of the six lanes has four zero words, each in a different row. Nothing is listed in row 2,047, because the last ten words of $`U_{15}`$ are moved to a later position.

The bit $\mathrm{ma}$ selects how the messages are committed. In the case $\mathrm{ma}=0$, there are three stage commitments. A column *reads* as the byte readings of its two lanes, each after subtracting the cubic $\sum_ma_m\binom im$ that brings its zero words to 0. This cubic exists and is unique because the four rows are distinct. In the case $\mathrm{ma}=1$, there are six, each column reads as one lane in base 16, and the zero words have to be 0. A *digest* is the 11 words of Lemma Z, for the bits of one commitment.

The verifier sends uniform elements of $\mathbb F$, and each challenge but $\zeta$ is such an element plus its shift.

1. The prover sends the two or four digests for $G_1$, in the order of its lanes. The verifier sends 35 elements, whose words hold the $64\cdot136$ bits of $\zeta$ at fixed places below bit 254.
2. The prover sends the digest of $U_Y=U_{30}$. The challenges are $\eta,\tau,\gamma$.
3. The gate sumcheck has 15 rounds of degree 6 and ends at $x$. Its first 11 rounds also carry one value each: those of the three low set columns at $\eta$, then $\sigma$, those of the three high columns, and those of the four witness polynomials of the norm relation. The prover then sends the $m_t$ and $`m_{J,t}`$. The challenges are $\alpha,g,\tau'$.
4. The row sumcheck has 11 rounds of degree 3 and ends at $r$.
5. The prover sends the digest for $G_3$, or if $\mathrm{ma}=1$ those for its second lane and then its first, and a nonce. The challenges are $\varrho$ and 21 elements, whose words spell $c$ in base 5.

In a round of a sumcheck the prover sends every coefficient but the linear one, which the running claim fixes.

**The two sums.** Set $w(x')$ to 1 on the lower half and to $1-\mathrm{mb}$ on the upper. The gate sumcheck's claim is that $\sum_J\gamma^{2+J}f_Jv_J$ equals the sum, over the constraints $x'$, of

```math
w\,\tau^{x'}(m_0^5+m_1m_2-m_3)+\gamma\,w\,\tau^{32\lfloor x'/32\rfloor}(m_4m_5-m_6)+\sum_J\gamma^{2+J}f_J\,\mathrm{eq}(x_J,x')\sum_t\alpha_J^tM_t(x';r_J,\varrho_J)+\mathrm{gm}.
```

The sumcheck operates on the multilinear extensions of the $m_t$, of the $M_t$ and of the two weight tables $w\,\tau^{x'}$ and $w\,\tau^{32\lfloor x'/32\rfloor}$, each treated as a single table. The symbol $\mathrm{gm}$ denotes the gate mask. Its 90 coefficients are entries of lanes 20 and 21, and it sums to 0 regardless of their values. Define $\mathrm{gx}$ as the last claim minus the rest of this summand at $x$, computed using the sent values instead of the true ones. The row sumcheck adds up the following claims.

| Weight | Claim |
|-|-|
| $1$ | $`\sum_{i,s}\Lambda(i,s)e(i,s)=\sum_t\alpha^tm_t`$ |
| $g^{1+J}f_J$ | $`\sum_{i,s}\mathrm{eq}(r_J,i)\varrho_J^s\Lambda(i,s)=\sum_t\alpha^tm_{J,t}`$ |
| $g^{3+J}f_J$ | Child $J$'s key claim |
| $g^5$ | $\mathrm{IO}(\eta)=0$ |
| $g^6$ | If $\mathrm{mb}=0$, $\sum_iY_i\eta^i=y(\eta)$ for the $y$ of Lemma I0 on $(z_0,z_1)$, with $Y_i$ read from 36 bits. If $\mathrm{mb}=1$, $`\sum_iY_i\eta^i=y(\eta)+\sum_{i<2047}\mathrm{mk}_i\eta^i`$ for the $y$ of Lemma I0′ on $z_0$, with 56 bits. The top bit has a negative sign |
| $g^{7+l}$, $g^{13+l}$ | The values sent for the low and the high column of set $l=0,1,2$. For $l<2$ the weight has a factor $1-\mathrm{mb}$ |
| $g^{10}$ | $`\sum\tau'^i\eta^{128j+2u}b_j[i,u](b_j[i,u]-1)=0`$, where $b_0,\ldots,b_6$ are $P_0,\ldots,P_3$, $\mathrm{Nm}$, $Q$ and the first 36 or 56 positions of $Y$ |
| $g^{11}$, $g^{12}$ | $\mathrm{gm}(x)=\mathrm{gx}$, and the row mask sums to $\sigma$ |
| $g^{16+l}(1-\mathrm{mb})$ | The values sent for the four witness polynomials, which are the even and odd words of columns 22 and 24 |

Each *link* contributes one coefficient to the polynomial $\mathrm{IO}$, its left side less its right. Set $\lambda_0=f_0$, $\lambda_1=\mathrm{mb}+(1-\mathrm{mb})f_1$ and $`\ell_J=f_J(1-\mathsf{ul}_J)`$. We reuse $`\lambda_N=1-\mathrm{mb}-\sum t_{\mathsf{id}}`$ from Section 2, with the sum ranging over the rules that read no name. Within a link, each $U_j$ is the value listed in $G_1$. $`U'_{26}`$ and $`U'_{27}`$ are the two lists of 256 entries, in lanes $6J+2$ and $6J+3$ together, at the places where the child's $G_1$ lists its $`U_{26}`$ and $`U_{27}`$. For brevity, $o=1024J$ and $o'=2048(J+1)$. For every exponent $e$ up to 2,047, the left side at $e$ is $X_e$, and the right side is 0 unless the table supplies one.

| Exponents | Link | Equations |
|-|-|-|
| $o+[0,256)$ | REC | $`X=f_J(U_{2J}+256U_{2J+1})`$. If $\mathrm{mb}=1$, add $`16U_2+16^3U_3+16^4U_{22}+16^5U_{23}`$ to the right side for $J=0$, and take $X=0$ for $J=1$ |
| $o+[256,512)$ | Y | $X$ is $\lambda_J$ times the words in the low half of $`P_{2J+1}`$ |
| $o+[512,576)$ | EVAL | $X=f_J\tilde z_J(r_J)$ |
| $o+576+t$, $t<64$ | Z | $`X=\sum_{j<136}Q[\iota_J(j),t]\,\eta_J^{kj}`$, for fixed rows $\iota_J$, with $k=4$ for $t<32$ and $k=9$ otherwise |
| $[640,652)$ | OPEN | $X$ is $1-\mathrm{mb}$ times the value of a set column: 22 to 27 at the first point, 22, 23, 26 and 27 at the second, and 24 and 25 at the third |
| $o+[704,960)$ | PRE | $X$ is $\lambda_J$ times $\mathrm{pre}$ of each half of $`P_{2J}`$ and $`P_{2J+1}`$ |
| $o+[960,1024)$ | MSG | $X$ lists block $J$, except at $o+1008$ and $o+1009$, and except that $`X_{992}=1`$ |
| $o+1008$ | NORM | $X=\sum z_J[i,u]^2$ |
| $o'+[0,512)$, $o'+[768,1024)$ | PLINK | The words of $`P_{2J}`$ and of the high half of $`P_{2J+1}`$ equal $`U_{4+3J},U_{5+3J},U_{6+3J}`$, with $\lambda_J$ on both sides |
| $o'+[1024,1536)$ | SLINK | $`\ell_J(1-F_L+M_J)U'_{26}=\ell_J((1-F_L)U_{22+2J}+M_JU_{23+2J})`$ and $`\ell_J(1-M_J)(U'_{27}-U_{23+2J})=0`$. If $\mathrm{mb}=1$, these are replaced by $`f_0(U'_{26},U'_{27})=(U_{26},U_{27})`$ for $J=0$, and by nothing for $J=1$ |
| $[2560,2688)$ | NPRE | $`X_{2048},\ldots,X_{2175}`$ are $\lambda_N$ times $\mathrm{pre}$ of each half of $\mathrm{Nm}$ |
| $2688$ | CANON | With $b_l$ for entry $l$ of a word, the sum of $`\lambda_J(b_{254}+b_{255})`$ over the words of $`P_{2J},P_{2J+1}`$, and of $`\lambda_N(b_{255}+b_{254}(62-\sum_{192\le l<254}b_l))`$ over those of $\mathrm{Nm}$, is 0 |
| $[5632,6144)$ | NLINK | The words of $\mathrm{Nm}$, where $`b_{254}`$ weighs $-2^{254}$, equal $`U_{26},U_{27}`$, with $\lambda_N$ on both sides |

Because $\mathrm{pre}$ has degree less than 64, the ranges are disjoint. Each claim sums, over the rows, terms with no more than three factors. A factor is either a table of weights or a linear form in row $i$ of the columns, of $\Lambda$, of $B$ or of the tables $\binom im$. Being constants, the listed $U_j$ and the messages go into the claimed sum or the weights. The sumcheck is applied to the products of the multilinear extensions of the factors.

**The relation.** The checks $\mathrm{Ver}$ read only messages and challenges.

- (V1) $\mathrm{mb}$ and the $`t_{\mathsf{id}}`$ are bits, and $`\sum t_{\mathsf{id}}=1-\mathrm{mb}`$.
- (V2) The last claim of the row sumcheck equals its summand at $r$, with $`V_j,\lambda^*,b^*`$ in place of $\tilde s_j(r),\tilde\Lambda(r,\cdot),\tilde B(r,\cdot)$. This is FIN2.
- (V3) $E_0+\tau E_1+\tau^2E_2$ and $k_2(O_0-1)$ vanish on the sent values, in the form of Appendix E (residue evidence), Section 1.
- (V4) The message $\mathsf{vk}$ is that of the instance.
- (V5) The 35 words for $\zeta$ are below $2^{254}$. The 21 words for $c$ are *in range*, that is, below $5^{96}T$ for $T=\lfloor p/5^{96}\rfloor\approx2^{31.09}$. With the cap, every $\Vert c_j\Vert^2\le170$.

Given a set $`\Omega\subseteq\{26,27\}`$, the instance of the relation $`\mathcal R^*(\mathrm{ma},\Omega)`$ consists of $\mathsf{vk}$, the digests, the scalars sent and the verifier's elements. The witness contains the stage commitments and $U_Y$, with words below $2^{254}$ and those digests. It also contains loose openings of the stage commitments, whose views read as $G_1$ and $G_3$, loose openings of the $U_j$ for $j\in\Omega$, and $z\in\mathbb Z^N$. The relation requires that $\mathrm{Ver}$ holds, that the wiring and key claims are true at $`v=\lambda^*(\varrho)`$ and $`v_B=b^*(\varrho)`$, and that

```math
\Vert z\Vert\le b_z,\qquad Az=U^\circ+\sum c_jU_j,\qquad\tilde z(r)=V^\circ+\sum c_jV_j.
```

The relation $`\mathcal R^*_H(\mathrm{ma},\Omega)`$ further requires that the verifier's elements be the sponge outputs, with the sponge started from a constant for $\mathrm{ma}$ and fed the digests and scalars in the order given above. The rest of this page uses $`\mathcal R^*_H`$ for the union over $\Omega$. $\mathrm{Dec}$ contains the parser, with the test Adm, and the comparison of words with $2^{254}$. It runs, on values, the routine from which the constraints of a slot are recorded, and computes the remaining conditions directly. By our reading of it, and by the test described below, any object it accepts belongs to $`\mathcal R^*_H(0,\{26,27\})`$ with exact openings, unless a false commitment passes its private linear functional; for each test, this happens with probability at most $2^{-254}$.

**The tables.** The matrices on which $\mathrm{Dec}$ evaluates a wiring claim are the tables $M_0,\ldots,M_6$. The proof needs them to state what a parent must check. A *slot* obtains its child's $G_1$ and $G_3$ from lanes $6J$ through $6J+5$, its $U_Y$, digests and values $\zeta_t(\eta^k)$ from $X$, and its 156 scalars from wires.

**Condition (T).** Treat all lanes as independent variables, and take an assignment with $`X_{992}=1`$. Here $f_J$, $\mathsf{vk}$, $\mathrm{mb}$, $\mathsf{st}$ and the header mean the inputs that MSG ties to them. If the constraints and groups of the lower half hold, then (T1) to (T3) hold for $J=0$, and so does (T4). If $\mathrm{mb}=0$ and those of both halves hold, then (T1) to (T3) hold for $J=1$ too, and so do (T5) and (T6).

- (T1) $f_J^2=f_J$, and $f_J\,\mathsf{vk}$ equals the child's message $\mathsf{vk}$.
- (T2) $`X_{o+1008}=\sum_{i<42}2^ib_i+2^{37}b_{42}`$, for wires with $b_i^2=b_i$.
- (T3) Let $f_J=1$, and let $\mathrm{ma}$ be the bit $\mathrm{mb}$ for $J=0$, and 0 for $J=1$. The child's zero words are 0, and (V1) to (V3) hold on its values. Its $U_Y$ is read from the inputs $o+[256,512)$, and the sponge absorbs the digests packed from $o+[704,960)$. Its challenges are the sponge's outputs plus its shifts. For $\mathrm{ma}=1$ the sponge also absorbs the first, second and fourth digests in the inputs of slot 1, as those of lanes 2, 3 and 5, and for $J=1$ the wire $u_0$ is added to its first input. Each word for $\zeta$ is the binary reading of 254 entries of $Q$, with the bits of $\zeta_t$ at $Q[\iota_J(j),t]$. Each word for $c$ is $\sum_l5^l(d_l+2)+5^{96}(\sum_{i<31}2^ia_i+(T-2^{31})a_{31})$. Its digits are $d=b_0+b_1-b_2-b_3$ with the cap, and $d=b_0+2b_1+b_2-2$ without, and all $a$ and $b$ are entries of $Q$. With the cap, the sum of $b_0+b_2+3(b_1+b_3)$ over the digits of $c_j$ is 170 less a binary reading of 8 entries. The inputs $o+[0,256)$ and $o+[512,576)$ are the child's $U^\circ+\sum c_jU_j$ and $V^\circ+\sum c_jV_j$, and the inputs $o+[960,991)$ are its $`r,x,\alpha,\varrho,\lambda^*(\varrho),b^*(\varrho),\eta`$.
- (T4) The header less child 0's, $`\mathsf{st}-f_0\mathsf{st}_0`$, $1-f_0$ and child 0's $\mathrm{mb}$ all vanish when multiplied by $\mathrm{mb}$. In the standard variant, 1,804 linear forms in the lanes from 92 on vanish.
- (T5) $u_0=0$ and $e(0,15)=1$. Except in the ranked profile, $\mathsf{st}=0$ and each $`\mathsf{st}-f_J\mathsf{st}_J`$ is a binary reading of 40 entries of $Q$. The ranked profile leaves ranks to the rules.
- (T6) The *table* of a rule is a list of linear forms in its own virtual lane and its own lanes of Appendix D, and the tables of all rules are added up. On those sums the products and groups hold, each tie $a\cdot h=c$ to a source $h$ holds, and the header, the flags, the three points and the 35 coefficients equal the outputs. The sources are those of edit V in Part 4 of the lattice merge proof. Among them are the flags, the words of each child's $G_1$ that hold its header, $`f_J\mathsf{st}_J`$, the inputs 640 to 651, and the digests packed from the inputs 2,048 to 2,175. A rule that reads a name is not among those summed in $\lambda_N$, a rule that reads the output of a permutation scales its round constants by $e(0,15)$, and an unregistered table holds $0\cdot0=1$. The five lanes weighted by $\eta$ occur only in the 1,920 linear constraints.

We do not prove (T) by hand. [Two programs](../../code/systems/lattice-node-design/fold-check) check it in seven configurations, so the theorem below trusts them and the compiler at this point. The first finds that the tables are the rows that setup records, together with the plain rounds of Poseidon. Every variable is free, or is fixed by one constraint from earlier variables, and the lower half reads none that an upper constraint fixes. So an assignment satisfies the tables exactly if the remaining equations hold on its free variables. The program also checks the last two sentences of (T6), and that $\mathrm{Dec}$'s own run of the verifier agrees with the tables on random objects. It then solves the constraints from random free values, with the outputs of the permutations left free. The second is written from this section, and takes from the first only the fixed weights of the lanes, the sponge's constants and the list of rules summed in $\lambda_N$. It recomputes every remaining equation and every input of a permutation. These are identities of polynomials of degree below $2^{20}$, tested at fixed pseudorandom points, and [the two sides agree](../../code/systems/lattice-node-design/fold-check/tables.out). They also give 0 on honest proofs, and in the default profile the comparison fails when any one of the circuit's 45 kinds of check is deleted. The builds have epochs of 16 blocks, which changes only constants in the rules.

**The theorem.** A prover $`P^*`$ with a random tape sends $\mathsf{vk}$, goes through the five rounds, and outputs a set $\Omega$ and a witness. An *accepted* run is one that ends in $`\mathcal R^*(\mathrm{ma},\Omega)`$. A *solution* is either a nonzero kernel vector of $A$ with norm at most $652\,b_z$ (our radius, $660\,b_z$, is larger), or a nonzero ternary $x$ with $Bx=0$ in $\mathbb Z[X]/(X^{32}+1)$ for a half of $B$ (such an $x$ solves the problem of Lemma Z). The extractor outputs loose openings of $U_0,\ldots,U_{30}$ along with objects $o_J$. Recover the lanes, the sets and the $z_J$ from the views, lifting each $z_J$ to centered integers. The output is *good* when its views match the witness on $\Omega$ and every clause below holds. Each clause except the first concerns the case $\mathrm{mb}=0$.

- **M (masking step).** If $\mathrm{mb}=1$, then $`o_0\in\mathcal R^*_H(1,\{26,27\})`$. It has $\mathrm{mb}=0$, and the parent's $\mathsf{vk}$, header, rank and set columns.
- **P (present child).** Each $f_J$ is a bit. If $f_J=1$, then $`o_J\in\mathcal R^*_H(0,\Omega_J)`$ with the parent's $\mathsf{vk}$, its response is $z_J$, and the sources give the rule its header and rank.
- **U (links to sets).** Let $f_J=1$ and $`\mathsf{ul}_J\ne1`$. The slot's high column is the child's high one if $M_J\ne1$, and the child's low one if $M_J\ne0$ and $F_L=1$. Its low column is the child's low one if $M_J=0$ and $F_L\ne1$. The set $\Omega_J$ holds the child's columns that are matched in this way, and is empty if $`\mathsf{ul}_J=1`$.
- **V (empty slot).** If $f_J=0$, the inputs for the child's folded commitment and evaluation, its $U_Y$ and its digests are 0. The vector $z_J$ still has norm at most $b_z$, and $`P_{2J},P_{2J+1}`$ still hold bits. Nothing is claimed of the slot's stage columns, set, header, messages and values $`m_{J,t}`$.
- **A (the rule).** Exactly one $`t_{\mathsf{id}}`$ is 1, and that rule is registered. Its table holds on lane 15 and on its lanes of Appendix D, which read entries fixed in the first round, with true sources and outputs. The columns $P_0,\ldots,P_3$, $\mathrm{Nm}$ and $Q$ hold bits, whether they are linked or free. The 12 openings are true. If the rule reads a name, $\mathrm{Nm}$ holds bits that spell $`U_{26},U_{27}`$ as in Lemma N, and the rule gets their digests. The equations of (T5) hold.
- **E (Keccak steps).** In a Kec step each of the 1,920 linear constraints vanishes as a polynomial in $\eta$. The $z_J$ of its empty slots are integers by clause V, without which a carry could be off by $1/2$.
- **Q (set identities).** $E_0=E_1=E_2=k_2(O_0-1)=0$ as polynomials.

**Theorem C″ for our fold (one interactive step).** Assume Condition (T), and that no prime ideal above $p$ has a nonzero element of norm at most 27, which is the hypothesis of Lemma 2 of [the closed merge](../recursion/module-sis-closed-merge.md). Fix the keys and $\mathrm{ma}$. For every $`P^*`$ there are an extractor with 33 expected runs and a solver with 99, such that the probability that the run is accepted and the output is not good is at most

```math
2^{-135}+31\mu+D/p+\Pr[\text{the solver outputs a solution}].
```

The quantity $5^{64}\mu$ is an upper bound on the count of admissible $c'$ with $c-c'$ not a unit. This puts $\mu$ at $5^{-64}$ with the cap, and at $129\cdot5^{-64}$ without it. The degree sum $D$ equals 64,719 in the Poseidon variant and 64,874 in the standard one. The first three terms [sum](../../code/systems/lattice-node-design/fold-check/bounds.out) to below $2^{-134.99}$ in the capped case and to $2^{-134.6}$ in the uncapped one. The argument makes no use of any property of $H$.

The bound is for one try of round 5. If the prover may try $n$ digests or nonces, then $31\mu$, the term of item 1 in Step 3 and the runs grow by a factor of up to $n$, by part (c) of Lemma (reference run) in the lattice merge proof. At $n=64$, as many as the sender of a slim form tries, [the sum](../../code/systems/lattice-node-design/losses.out) is below $2^{-134.7}$ with the cap and $2^{-130.5}$ without it. The figures of Appendix B, Section 6 charge $2^{-134.6}$ per permutation, and each try costs at least one. So they charge 64 tries at least $2^{-128.6}$, which covers both sums.

*Proof.* Fix the tape. Let $`\mathrm{St}_1,\mathrm{St}_2,\mathrm{St}_3`$ be the states after the prover's messages in rounds 1, 2 and 5. An accepted run *reads* $\omega=(\omega_1,\omega_2,\omega_3)$: the stage commitments of $G_1$ with their views, $U_Y$, and those of $G_3$ with theirs.

*Step 0: digests bind.* Take two accepted runs with the same digest of a commitment. Suppose that the bits $x,x'$ differ. The coefficients of $B(x-x')$ have size below $2^{80}$, so each packed difference has size below $2^{243}$ and vanishes over $\mathbb Z$. As in Lemma Z, so does each coefficient, and $x-x'$ is a solution. Otherwise the commitments are equal, and so are their views, or Lemma L1 gives a solution. A reading is a function of the view. So two accepted runs from $`\mathrm{St}_b`$ read the same $`\omega_1,\ldots,\omega_b`$, or give a solution.

*Step 1: the extractor.* For a given shift, the map from the verifier's element to the word of the challenge is a bijection. A *$j$-line* is a set of $5^{64}$ last challenges that are in range and differ only in the digits of $c_j$. For each $j$ these lines partition the challenges in range. Run $`P^*`$ once. If it is accepted, rerun it from $`\mathrm{St}_3`$ with fresh challenges until it is accepted again. This *reference* reads $`\omega^*`$, and we stop with a solution if $`\omega^*\ne\omega`$. Otherwise, for each $j$, draw uniform points of the $j$-line through the first run, for the shifts in $`\omega^*`$, until one is accepted and reads $`\omega^*`$.

The reference is sought with the probability $\epsilon$ of acceptance from $`\mathrm{St}_3`$, and costs $1/\epsilon$ runs. It is independent of the first run's last challenges, so we may draw it before them. Fix it, and fix the $j$-line that holds the first run, on which that run is then uniform. Let $\pi$ be the share of the line that is accepted and reads $`\omega^*`$. Given the line, loop $j$ is entered with probability $\pi$ and costs $1/\pi$ runs. So the extractor costs $1+1+31$ expected runs, from any state up to $`\mathrm{St}_3`$.

Loop $j$ ends with $`c'_j`$ uniform on that share. For each accepted $c_j$, at most $5^{64}\mu$ accepted values make $`c_j-c'_j`$ a non-unit, counting $`c'_j=c_j`$. Without the cap this is Lemma 2 of the closed merge. With it, both challenges are accepted, so their difference has squared norm at most $680<27^2$, and is a unit unless it is 0. So a non-unit has probability at most $\pi\cdot\mu/\pi$ for each $j$.

The two runs share $G_1$, $U_Y$, $G_3$, the point $r$ and all of $c$ but $c_j$. Hence $`(z-z',c_j-c'_j)`$ is a loose opening of $U_j$, and its view has $\tilde s_j(r)=V_j$. For $j\in\Omega$ the view is that of the witness, or we have a solution. The extractor builds the $o_J$ as in Step 4. Let Bad be the event that the run is accepted, $`\omega=\omega^*`$, all differences are units, no solution was met, and the output is not good. It can be decided efficiently.

*Step 2: fixing the views in time.* Let $\Gamma_1$ be $\omega_1$ with the views of $s_0,\ldots,s_{29}$, and let $\Gamma_2$ be $U_Y$ with its view. The solver runs the extractor. On Bad, for $b=1,2$, it repeats the extractor from $`\mathrm{St}_b`$ with fresh randomness until Bad recurs, with some $`\Gamma'_b`$. The loop is entered with the probability of Bad given $`\mathrm{St}_b`$, so by Wald's identity it costs 33 expected runs, for 99 in all. If $`\Gamma'_b\ne\Gamma_b`$, Step 0 or Lemma L1 gives a solution.

It remains to bound Bad with $\Gamma'=\Gamma$. Right after $`\mathrm{St}_b`$, draw a hidden sample $\hat\Gamma_b$ from the distribution of $\Gamma_b$ given $`\mathrm{St}_b`$ and Bad, or 0 if Bad is impossible. Draw the reference right after $`\mathrm{St}_3`$, as in Step 1, which changes no distribution. Given an execution in Bad, the $\hat\Gamma_b$ have the joint distribution of the $`\Gamma'_b`$. So we bound Bad with $\hat\Gamma=\Gamma$, in an experiment where each element from the verifier is uniform given all earlier messages and samples. So is its sum with the shift in $\hat\Gamma_1$.

*Step 3: all equations hold.* Evaluate everything on $\hat\Gamma_1$, $\hat\Gamma_2$ and $`\omega^*_3`$. Each item excludes the event that a nonzero polynomial, fixed before some challenges, vanishes at them. That has probability at most the sum of its degrees over $p$, and the degrees are in parentheses. By (V1), $\mathrm{mb}$ and the selectors are bits.

1. The vectors $`\lambda^*,b^*`$ precede $\varrho$, and the two claims are true. So $`\lambda^*=\tilde\Lambda(r,\cdot)`$ and $`b^*=\tilde B(r,\cdot)`$ ($138+63$, or $149+63$).
2. With $V_j=\tilde s_j(r)$, (V2) uses the true summand, which is fixed before round 4. So the claims of the table, with their weights, add up to a true equation ($11\cdot3$).
3. That equation is a polynomial in $(g,\alpha,\tau')$. Its coefficients are fixed earlier, as are $\sigma$, $\mathrm{gx}$ and all the values sent, so they vanish ($19+6+2047$). Hence $m_t=\tilde m_t(x)$ and $\mathrm{gx}=\mathrm{gm}(x)$. If $f_J\ne0$, the $`m_{J,t}`$ and child $J$'s key claim are true. The values of the sets are true where their weight is not 0. The terms at $g^5$ and $g^6$ vanish at $\eta$, and so does the term for bits in each row.
4. So the last claim of the gate sumcheck is the true summand at $x$, since a false $`m_{J,t}`$ has the factor $f_J=0$. The summand is fixed by $\hat\Gamma_1$ and $\eta,\tau,\gamma$, so the claimed sum is true ($15\cdot6$). The mask sums to 0, and what is left is a polynomial in $(\gamma,\tau)$ whose coefficients are fixed by $\hat\Gamma_1$ and $\eta$ ($3+32767$). So the lower constraints and groups hold, the upper ones hold if $\mathrm{mb}=0$, and child $J$'s wiring claim is true if $f_J\ne0$.
5. The challenge $\eta$ follows $\hat\Gamma_1$, $\zeta$ and $\hat\Gamma_2$. So every link holds (6,143), the claim at $g^6$ is an identity of polynomials (2,047), and the columns tested at $g^{10}$ hold bits (878, for the first row that does not). If $\mathrm{mb}=0$, (V3) is about true values, and gives clause Q ($16388+2$ in $\eta$ and $\tau$, and 4,095). In a Kec step, the first linear constraint that is a nonzero polynomial in $\eta$ is excluded too (144).

The degrees sum to $D$. Finally, the $z_J$ and $\mathrm{mk}$ precede $\zeta$. An element has a given word below $2^{254}$ with probability $`1/p<2^{-254}`$, so an event about the bits of $\zeta$, together with (V5), is no more likely than that event is for uniform bits. If $\mathrm{mb}=0$, the coefficients of $y$ lie in $[-2^{35},2^{35})$, so by Lemma I0 all entries of $z_0,z_1$ have size at most $2^{112}$. If $\mathrm{mb}=1$, Lemma I0′ bounds those of $z_0$ by $2^{109}$. The exception has probability at most $2^{-135}$.

*Step 4: reading the output.* MSG has no weight, so $`X_{992}=1`$, the inputs named in (T) equal their messages, and (T) applies.

Let $\mathrm{mb}=0$. Each $f_J$ is a bit by (T1), so $\lambda_J=f_J$, and $\lambda_N$ is a bit by (V1). CANON is then a sum of nonnegative integers with total below $2^{16}$, so each term vanishes. By NORM and (T2), the integer $`\Vert z_J\Vert^2\le N2^{224}<p`$ is congruent to one in $[0,b_z^2]$, so $\Vert z_J\Vert\le b_z$ for both $J$. If $f_J=0$, the links REC, EVAL, Y and PRE have right side 0, which completes clause V.

For $f_J=1$, build $o_J$ as follows. Its stage commitments are $`U_{4+3J},U_{5+3J},U_{6+3J}`$ with the openings of Step 1, its $U_Y$ and digests come from $X$, its scalars from the wires, and its response is $z_J$.

- *Messages.* The zero words of lanes $6J$ to $6J+5$ are 0, so the parent's pads on these lanes are the cubics that define the reading. The slot therefore reads the child's $G_1$ and $G_3$.
- *Digests.* By CANON each word of $`P_{2J},P_{2J+1}`$ is an integer below $`2^{254}<p`$. By PLINK and Y it is congruent to the word that it is linked to, and so equal to it. So the four commitments have words below $2^{254}$, and PRE gives their digests, which the slot reduces and packs by linear maps.
- *Challenges.* Since $u_0=0$, the sponge is the true one. A word for $\zeta$ is congruent to an integer below $2^{254}$, and a word for $c$ to one below $5^{96}T\le p$ with $d_l+2\in[0,4]$. So both readings are the true ones. The weight of a digit is at least its square, and the weights of $c_j$ sum to an integer in $[0,512]$ that is congruent to one in $[-85,170]$. This gives (V5).
- *Checks.* The message $\eta_J$ is the child's $\eta$, so Z gives the true $\zeta_t(\eta^k)$. With (T3) and (T1), (V1) to (V4) hold.
- *Fold and claims.* REC and (T3) give $Az_J=U^\circ+\sum c_jU_j$, as each view satisfies $As_j=U_j$, and EVAL gives the evaluation. The child's two claims are those of items 3 and 4.
- *Sets.* The lanes in SLINK hold the child's $`U_{26},U_{27}`$, so each case of clause U equates one of them with a commitment that Step 1 has opened. We take that opening.

This gives clauses P and U. For clause A, one selector is 1. The lanes of all other rules are 0, so their linear forms vanish, and (T6), with the last part of (T4), speaks of the chosen table alone. Its constants are true as $e(0,15)=1$, and so it is registered. OPEN has weight 1. If the rule reads a name then $\lambda_N=1$, and NLINK, CANON and NPRE apply as in Lemma N. Clauses E and Q are item 5.

Let $\mathrm{mb}=1$. Then $t=0$, $\lambda_N=0$ and $\lambda_1=1$. By (T4), $f_0=1$, so $\lambda_0=1$ and CANON applies to all four columns $P$. Build $o_0$ from the six stage commitments $U_4,U_5,U_7,U_8,U_6,U_9$, which lanes 0 to 5 read in base 16 with no pad, and whose zero words are 0 by (T3). PLINK and Y put their bits, and those of $U_Y$, in $P_0,\ldots,P_3$, and PRE for both $J$ gives the seven digests that the sponge absorbs. REC and EVAL hold for $z_0=\sum16^tx_t$, and $`N2^{218}<p`$ makes its norm exact. SLINK ties both of the child's set commitments to $`U_{26},U_{27}`$. The other points are as above. They use only the lower half, since $u_0$ does not enter the sponge of slot 0, and (T4) gives the rest of clause M. The flag $f_1$ is arbitrary. The claims that carry it have their own powers of $\gamma$ and $g$, and no link used here depends on it.

So the output is good, which contradicts Bad. ∎

Halting the solver after $99/d$ runs increases the bound by $d$, as Markov's inequality shows. To keep $d$ near $2^{-135}$ [takes](../../code/systems/lattice-node-design/losses.out) $2^{141.6}$ runs. Their time exceeds the core-SVP cost at the digest's block size, $2^{0.292\cdot556}\approx2^{162}$, as soon as a run takes $2^{21}$ operations. Model a solver's success as at most its time over the core-SVP cost $C$, and let one run take time $T$. The best $d$ then gives $2\sqrt{99T/C}$. For the digest that is about $2^{-57}$ at $T=2^{40}$, and it passes 1/2 between $T=2^{151}$ and $2^{152}$. At the commitment key's block size of 779 it is $2^{-89}$, and passes 1/2 between $2^{216}$ and $2^{217}$. So in this model the solver's term exceeds the other three for every $T$.

The extractor rewinds, so the theorem is for classical provers. It holds for every pair of keys; its usefulness depends on how hard it is to find solutions for ours (see Appendix C). An [exhaustive search](../../code/recursion/polynomial-oracle-folding/enumerate.cpp) in integer arithmetic confirms the hypothesis on ideals. Because the theorem begins with uniform challenges but produces children with hashed ones, it cannot be chained, and beyond this point the argument relies on Assumption X of Appendix B. The theorem says that a rule's table holds, and not what the table means.

**Duties of a rule.** A prover can write any header and set into an empty slot. Beyond the slot's verifier, the constraints common to all rules touch it in just five ways: in the test of $\mathsf{vk}$, in the norm bound, through $`f_J\,\mathsf{st}_J`$, with a factor $\mathrm{mb}$, and in the ties $a\cdot h=c$ that pass a header word $h$ to the rule. A rule must therefore use $a=f_J$ in those ties, as the first program above verifies for every rule. It must treat $z_J$ and the columns $P$ of an empty slot as free. It may read a column of $S_J$ in only three ways: where clause U always matches it, under a selector bit $k$ that is 0 unless $f_J=1$, $`\mathsf{ul}_J=0`$ and clause U then matches that column, or as a declared free witness. It may set $M_J\ne0$ only when $F_L=1$. The rules that set $M_J$ are Ingest, Route and RouteStore, and no others. Each of them sets $`\mathsf{ul}_J=0`$. In each, $F_L$ is a bit and $M_J$ is $F_L$ times a bit. We checked the duties on sets by reading the rules of every profile and variant.

**Hiding.** The lattice merge proof states Theorem H″ under three hypotheses: (c″), the truth of the provers' claims, (s), about sampling, and (t), about the circuit's shape. The tables above establish (t) for our fold. By the *specified provers* we mean provers that send the true polynomial in every sumcheck round, fill the columns following Sections 1 and 2 and Appendix C, and sample as in Part 3 there with $s=154$ and $M=e^{0.281}$. They encode each word in $Q$ in one fixed way, with a fixed bit pattern per digit, of minimum weight under the cap, and with $`a_{31}=1`$ only when needed. The masks of mode A itself stay at 0: the gate mask, the free cells of its wire lanes and $u_0,\ldots,u_6$. Mode B zeroes all other entries of $Q$, along with $\mathrm{Nm}$, the low half of $P_3$, the last row and the last eight positions of $Y$, $f_1$, and each message or value of weight 0. A $c$ that misses the cap restarts the run in mode A and drops the attempt in mode B. A release is limited to $R$ runs, where $R$ is 27 with the cap and 16 without.

**Clause B (hiding).** Assume (s), and (c″) for the specified provers, with the exclusions that Theorem H″ makes. Assume also that no constraint reads a coefficient of the gate mask or a free cell, that $u_t$ occurs in one upper row of $M_t$ and nowhere else, but for one upper row of $M_3$ that reads $u_0$, and that the lower half reads no lane that is 0 in mode B except in its linear constraints of a rule. The first program checks these three facts. Take any $H$, any digest key and all but $2^{-8000}$ of keys $A$. Take any children that $\mathrm{Dec}$ accepts when its comparisons are exact, and any true step of shape (a) or (b) in Appendix C, other than Kec, where the words of shape (a) are counted in columns 22 to 27 as mode A fills them. Then

```math
\mathrm{SD}(\mathrm{Rel},\mathcal S(\mathsf{pub}))\le2R\,\delta_{\mathrm{run}},\qquad\delta_{\mathrm{run}}\le2^{-137.75}.
```

With the cap, that is $2^{-131.9}$; without it, $2^{-132.7}$. If exact samplers are replaced by Assumption (samplers), the corresponding values are $2^{-129.9}$ and $2^{-130.6}$.

*Proof.* We first show the clauses of Assumption (shape).

(t1) The scalars that mode A hashes are those of rounds 3 and 4, and the nonce 0. Each is a coefficient of a partial sum of one of the two summands, or one of the values sent in round 3. The $V_j$ and $(U^\circ,V^\circ)$ are not among them, and reach the hash only through the digests for $G_3$. With $\mathrm{mb}=0$ the scalars read the columns, the listed $U_0,\ldots,U_{29}$, the message words, the selector and the pads, and of $Y$ only the first 36 positions. The columns are functions of the input, the pads, $\zeta$ and the idle positions of $Y$. No carry of $G_1$ or $G_3$, no uniform word in their last row, no shift and no entry of $y_A$ is read. The pads are drawn and tested before any challenge, on the 24 byte columns, so they count as input.

(t2) The lanes of mode B hold A's messages, the wires of the lower half and masks, none of which depends on B's shifts. B's scalars are functions of its columns, its messages and its challenges, and neither table above reads a shift. With $\mathrm{mb}=1$, the two tables read the 22 masked columns only through the lanes, $\mathrm{mk}$ and $z_0$. No link reads $`U_{24}`$ or $`U_{25}`$, the commitments of lane 21 and $\mathrm{mk}$.

(t3) With $\mathrm{mb}=1$ we have $t=0$. Outside the row mask, the terms with two row forms are $\Lambda\cdot e$, $B\cdot P$, $z_0\cdot z_0$ and the test for bits. So a lane is multiplied only by weights and by $\Lambda$, which are functions of B's challenges. Outside that mask, the lanes and $\mathrm{mk}$ occur at the powers 0, 5, 6 and 11 of $g$, and the powers from 13 up have weight 0 or read column 27, which is public. No weight is nonzero at a free cell. The links read lanes 12 and 13 in rows below 1,088, which also leaves out the $u_t$ in rows 1,088 to 1,091, and lanes 2 and 3 in rows 1,280 to 1,535, and no other lane of mode B. The weight of $\mathrm{mk}$ is 0 in row 2,047. The gate mask lies in rows $1984+4b+k$, for $b<15$ and $k<3$, and the free cells of its lanes lie in rows that are above 2,042 or are 3 modulo 4.

(t4) The simulator draws the same items as in Theorem H, and the rest are derived as follows. The columns $P$ hold the bits of A's six stage commitments, which are among the 22, and of its $U_Y$. Columns 26 and 27 are in $\mathsf{pub}$, so their values are derived, and $\mathrm{Nm}$ is 0. The lower half reads $Q$ only for the words of A's $\zeta$ and $c$ and for the cap, so $Q$ is a function of those words. Block 0 holds A's shown challenges, its two claims, $f_0=1$, the constant 1, $\mathsf{vk}$, $\mathsf{st}$, $\mathrm{mb}=1$ and zeros. Block 1 holds the header and zeros. The selector, the pads, the coefficients, the nonce, the $`m_{1,t}`$ and eight of the values at $\eta$ are 0. The claims, the $`m_{0,t}`$, $`\lambda^*`$ and $`b^*`$ are values of fixed tables at shown challenges, whichever rule A applied.

Clause (t5) is the first two facts, together with the places read by links in (t3). Now follow steps (0) to (11) of Theorem H, conditioned on A's pads. A run finds none with probability at most $2^{-320}$, by Lemma R1 of Appendix C, in which the exact tests of (s) take the place of Assumption FP. We count that with the abort. Steps (1) to (4) use (t1), Lemma R and the bound $2^{33.52}<2^{34}$ on an honest $y_l$. In step (5) the map from $u$ to the $m_t$ is triangular, by the second fact. In step (6) the upper constraints weigh 0, and the linear constraints of a rule in the lower half read only lanes from 92 on, which are 0 as $t=0$. In step (7), Lemma L applies by (t3). Lemma U of Part 3 there applies to the 256 rows of column $`G_{1b}`$ that list $`U_{24},U_{25}`$. These are nearly uniform by Lemma R, and mode B has no pads. Step (8) has the constants of Theorem H″, so $\varepsilon\le2^{-138.1}$.

In step (9) the cap is one more filter. It reads only $c$, so the passing share is still a function of the view. A word of $`U_{G_3}`$ at $2^{254}$ or above drops the attempt, which is a filter of the same kind. Now $\Vert v\Vert\le64.9$, and clipping costs $2^{-164}$. In step (10), the marginal of $f$ on A's items is at most uniform. It is not conditioned on passing the cap, which only removes mass. The joint test (Appendix C, column pads) passes only if the tail of Lemma S is at most $2^{-140}$ for uniform $c$ on A's actual byte columns. It takes the bit columns at their worst, free bits included, and a release refuses the one rule with free integers. A response within $b_z$ has at most 4,257 entries beyond two bytes, and the prover has room for 6,400. In step (11), a miss of the cap in A, the range of B's response and Adm on B's output are events of the view. [Adding up](../../code/systems/lattice-node-design/fold-check/bounds.out) gives $`\delta_{\mathrm{run}}`$. The proof of Lemma (tail cuts) uses step (9), with the cap among the filters, and gives $`R\,(2\delta_{\mathrm{run}}+\delta_{\mathrm{cut}})`$ for $R$ runs. At our $M$, $`\delta_{\mathrm{cut}}\approx2^{-135.08}`$. ∎

The prototype does not satisfy (s), because it draws its masks from ChaCha20 under one seed and its filters work in floating point (Appendix H, Section 5). Clause B, moreover, excludes timing, and empty slots make timing more revealing: a step without children finishes sooner. In the Poseidon variant, a payment from new notes, whose first step has no children, takes about 160 ms before its slim form, against 186 ms from old notes (Appendix H, Section 3).

#### 4. Measurements

With empty slots, a step's time tracks how many children it has. Times in [the table](../../code/systems/lattice-node-design/times/tables.out) are in milliseconds.

| | Time |
|-|-|
| A public step with no child | 23 |
| An identity step | 38 |
| A merge | 49 |
| Receiving and checking the loose form | 24 |
| Receiving and checking the slim form | 28 |

Inside whole runs the check of a slim form is a little slower, at 29 to 33 ms (Appendix H, Section 3). The caches shorten each step by 3 to 4 ms. The slim form adds 46 ms of work for its sender and 4 ms for its receiver.

#### 5. Tests

[A test](../../code/systems/lattice-node-design/tests/slim_attacks.out) of Lemma SL flips single bits at 1,224 positions covering every part of a slim form, and alters its length. It also slims under a different nonce, and over a child of mode P. $\mathrm{DecideS}$ rejects every one of these. The final two are accepted when the check that blocks them is removed. The scripted attacks of Appendix H, Section 4 are run against the fold as modified in Section 2, and one of them treats an absent child as a stamp.

Section 3 is tested by [a deviating prover](../../code/systems/lattice-node-design/tests/fold_forgeries.out) that attacks 43 of the 45 checks common to all rules, every one except the row mask and the test of the flags. Each forgery is accepted once its check is deleted and refused while the check is present, also inside a final proof. Two are partial, as they waive the child's FIN2, and are kept out of final proofs: those against the test that $\mathrm{mb}$ is a bit and against the rule that a release's child is not in mode B. [The final proof](../../code/systems/lattice-node-design/tests/final_attacks.out) also refuses altered bytes, false statements and provers that deviate in a single message.

Clause B has [a test](../../code/systems/lattice-node-design/tests/shape.out) that runs both provers at fixed and at special challenges, finds full rank in the maps from the 146 masking values, and rebuilds a release from the simulator's draws. [Eleven exact tests](../../code/systems/lattice-node-design/tests/links.out) find no link in 400 releases, and each succeeds when its mask is switched off. Further tests compare [the samplers and filters](../../code/systems/lattice-node-design/tests/sampler_checks.out) with their exact laws and with explicit matrices, and [the kernels](../../code/systems/lattice-node-design/tests/kernel_checks.out) with plain code.

#### 6. How much smaller could it be?

By a count, which is not a lower bound, formats like this stop near 280 kB. The residual holds $2^{17}$ entries of about 12.4 bits each, a rate the coder nearly attains, and the pairs for the unknown columns are uniform words. Rebuilding the vector that closes the wiring claim would save at most its 4.1 kB of the 284 that the count gives for the form as built. One way to go further is to shorten $z$. If the last step uses only half the width of $A$, [the count](../../code/systems/lattice-node-design/models/half_width.out) is 239 kB, with twice as many pairs, or 229 kB with nine pairs if the stage columns are packed. The second level of the lattice merge proof is also smaller than the slim form, at [253 kB](../../code/systems/lattice-node-design/tests/second_fold.out), yet its result cannot be merged.

#### 7. Which form should relays gossip?

A final proof is smaller still, at 84 kB. Relays could gossip those, and aggregators could fetch slim forms on request, which would divide a relay's bytes by 3.3. Both forms are computed from one release, so together they leak no more than it does. But every wallet would then spend 0.34 s on a final proof. Aggregation would depend on someone serving the slim form, or else 84 kB would go on chain with no fee set for it. And a wallet that chose its aggregator would be linked to it on the network.

Rule SV therefore gossips only the slim form (Appendix A, Section 10). At 100 transactions per second, this amounts to 29 MB per second for a relay (compared with 6 MB in [the cell design](cell-design.md)) and 2.9 cores.

## Appendix H. The prototype

### Steps, ledger and measurements

This appendix is about [the prototype](../../code/systems/lattice-node-design): what it implements and at what cost, how it is tested, and where it deviates from the specification. Appendix F (wallet prototype) covers its wallet and device.

#### 1. What is built

In its default build, the prototype runs the default profile with residue evidence and the Poseidon variant, on the fold with all of our changes, including the challenge cap. Build options switch to profiles N and N+, the ranked profile and the standard variant, which alone has Keccak lanes, and which has no cap. A rule can hold 52 permutations thanks to packing slot 1's overflow wires into the space of four idle permutations.

Each of the 27 rules is written once and compiled twice: into the fold's circuit, and onto *ideal objects*, which have a header and a set but no proof. The rules that make up the life of a stamp are tiny. The fused steps of a wallet are limited by hashing, and by the constraints of the signature. These sizes are from [the full scenario](../../code/systems/lattice-node-design/end_to_end.out).

| Step | Permutations | Wires | Constraints |
|-|-|-|-|
| Merge | 0 | 4 | 2 |
| Unmerge | 0 | 19 | 14 |
| Lift | 0 | 29 | 20 |
| StretchExt: 24 blocks of anchors | 48 | 412 | 96 |
| Part: a co-payer's share of the balance | 43 | 574 | 494 |
| Act2: two spends | 52 | 459 | 252 |
| Sig with Join (the closing step): a signature, an output, the fee and the balance | 49 | 864 | 1,196 |
| Room in a step | 52 | 2,048 | 1,432 |

The test ledger implements the wire format, the identifiers, the cover rule and rules K1 to K7, with the departures of Section 5. Parties accept only the slim form of a release, which they decode, check with $\mathrm{Dec}$, and put through the test on its set. Cuts, lifts and steps on large sets run in mode P, and are then released by an identity step.

Four rules concern refusals. A commitment that the fast routine rounds wrongly, and whose check was put off, is computed again before any refusal. Every sync step of profile N has column pads. Mode W runs test CI on all buckets. And a release that fails is made again from the same inputs, with a counter in its seed.

#### 2. Unlinked slots

A step normally copies its children's sets into columns of its own, and a link ties each copy to the child. But some children carry a set that the parent never reads. The proof of a spend, for example, still carries the chunk in which it found its note. If its parent is the blinding step, that chunk goes through the blinding step's test, and whoever shaped the chunk might cause a refusal. Dropping the set first would cost a step. So we let a rule *unlink* slot $J$ with a flag $`\mathsf{ul}_J=1`$, and fill the slot with the constant 1.

**Lemma UL (unlinked slots).** Give the set link of slot 1 the weight $`f_1(1-\mathrm{mb})(1-\mathsf{ul}_1)`$, and that of slot 0 the weight $`f_0(1-(1-\mathrm{mb})\mathsf{ul}_0)`$. Let a rule unlink slot $J$ in only two ways. It may set $`\mathsf{ul}_J=1`$ if none of its identities or openings reads $S_J$, or set $`\mathsf{ul}_J=1-k`$ if it reads $S_J$ only under a selector $k\le f_J$. A rule that keeps $`\mathsf{ul}_J=0`$ always has that child, or declares $S_J$ a free witness.

- (a) Theorem C″ carries over with the same error, except that the set $S_J$ need not be the child's when $`\mathsf{ul}_J=1`$ (clause U in Appendix G (slim form), Section 3). In that case no constraint depends on $S_J$.
- (b) In a release, the flags are hidden messages of the blinding step and are 0 in the masking step. The blinding step's tests on sets, and its openings, do not read the set of an unlinked child.

*Proof.* Each $`\mathsf{ul}_J`$ is a first-round message, which at $\mathrm{mb}=0$ is tied to the value that the rule outputs. The two flags take the places of two coefficients in the identities on sets, where they multiply 0. A scalar that is fixed before all challenges changes no degree, so the error is unchanged. At $\mathrm{mb}=1$, slot 0 has weight $f_0$, which (T4) makes 1, slot 1 has no link, and the parser fixes both flags to 0. The child's own claim about its set is extracted from the child's fold, as in Theorem C″. For (b), an unlinked slot holds the constant 1. ∎

Unlinking does not get rid of the set altogether, because the child's $z$ still folds it. Lemma R2 of Appendix C takes care of this. [A control](../../code/systems/lattice-node-design/unlink_controls.out) releases a step over a child whose set has constant coefficients. The step is refused if the set is carried, but not if the set is unlinked.

The prototype unlinks by default. It works out which sets a rule reads from the messages that the rule sets, counting both slots for the norm relation, and setup aborts if the result differs from a fixed table.

#### 3. Costs

[Times](../../code/systems/lattice-node-design/times) given in the appendices are medians of warm-process runs on one core of an Intel Xeon Platinum 8375C with AVX-512 IFMA, using the full constants $E=4{,}096$ and $G=128$. The time for the same job moves by about 10% from program to program and from run to run. When IFMA is absent, a payment's time is multiplied by 1.3. Setup is 0.4 s, and the first payment is about 70 ms slower than those that follow.

Entries in [the table](../../code/systems/lattice-node-design/times/tables.out) are milliseconds, assuming chunks of 3,600 values. A dagger flags a result that is forwarded, and forwarding it means building its slim form, another 46 ms. Each entry is a median of its own, so a total can differ from the sum of its parts. Step counts refer to the Poseidon variant. The first and last columns use residue evidence.

| Job | Steps | Default | Profile N+ | Standard variant |
|-|-|-|-|-|
| **Wallet** | | | | |
| New notes: before approval | 1 | 46 | 45 | 92 |
| New notes: after approval | 2 | 112 | 118 | 289 |
| New notes: the slim form | 1 | 46 | 48 | 47 |
| New notes: in all | 4 | **204** | **212** | **440** |
| Old notes, already synced † | 3 | 186 | 187 | 383 |
| A 2-of-3 account, after approval † | 3 | 171 | 172 | 480 |
| A payment of two cells † | 6 | 328 | 335 | 436 |
| Changing the fee † | 3 | 152 | 161 | 149 |
| Renewing † | 3 | 186 | 185 | 183 |
| The root $b$ alone † | 2 | 104 | 102 | |
| The other roots alone † | 3 | 158 | 156 | |
| A co-payer, who sends two objects †† | 6 | 325–342 | 328–340 | 427–448 |
| **Anyone** | | | | |
| Receiving and checking a slim form | | 30–33 | 30–34 | 28–33 |
| Joining $b$ to the other roots † | 2 | 179 | 183 | 184 |
| Joining two co-payers † | 4 | 369 | 362 | 347 |
| Rerandomizing † | 2 | 116 | 109 | 110 |
| Merging, from small sets to large | 1 | 54–57 | 53–59 | 52–55 |
| Cutting, from small sets to large | 1 | 42–51 | 42–53 | 41–49 |
| Lifting | 1 | 55 | 54 | 51 |
| **Sync** | | | | |
| Builder: Ingest, RouteStore or Pair | 1 | 29–57 | | 26–53 |
| Service: two epochs of a note, first step | 1 | 59 | | 54 |
| Service: releasing its segment † | 2 | 114 | | 106 |
| Wallet: binding the segment to its note | 1 | 59 | | 56 |
| Wallet: a note's first sync, proved locally | 1 | | 38 | |
| **A block of 7,685 roots** | | | | |
| The last merge, and the release | 3 | 172 | 176 | 167 |
| Making the final proof | | 334–353 | 334–341 | 344–383 |
| Checking the final proof | | 14 | 15 | 14–15 |

The table shows that the type of evidence hardly affects a payment, and that the signature variant doubles its time. Each row reuses the same input with caches already warm, and the large stamp consists of a payment merged with itself. When 16 distinct payments are used, the wallet time is 209 ms per payment, and an aggregator checks each one in 29 ms, or checks and merges it in 81 ms. The comparisons of the main text and the loads on relays use these two figures.

On top of the final proof, a validator hashes roots at 38 µs per payment, multiplies out 7,685 of them in 7 ms, and records 3,600 values in 9 ms (16 ms in profile N+). Once stamps and chunks are full, the sum of these and the final proof is 62 µs per payment, which leaves out parsing and the lookups and insertions in $\mathsf{Fwd}$. Sizes are 283 to 287 kB for a slim form and 83 to 85 kB for a final proof. A wallet spending a new note must have its chunk, which is 115 kB.

**Totals.** These sizes and times let us [compute](../../code/systems/lattice-node-design/times/totals.out) the resources an entire network would use, assuming the KEM option L34 and one block per 75 s. As on distinct payments, a check takes 29 ms, or 81 ms with the merge. Loads given in cores are measured in core-seconds per second. The builder's load is in Section 4 of Appendix E (residue evidence).

| Transactions per second | 1 | 100 | 50,000 |
|-|-|-|-|
| A block | 0.27 MB | 19.1 MB | 9.5 GB |
| The chain, per year | 0.11 TB | 8.0 TB | 4.0 PB |
| Validator: cores | 0.0002 | 0.006 | 3.1 |
| Validator: the window $\mathsf{Fwd}$ | 0.08 GB | 7.9 GB | 3.9 TB |
| Relay: input per second | 0.29 MB | 29 MB | 14 GB |
| Relay: cores | 0.03 | 2.9 | 1,400 |
| Relay: pool, per block held | 22 MB | 2.2 GB | 1.1 TB |
| Merging every payment once: cores | 0.09 | 8 | 4,100 |
| Evidence files, per year | 4.3 GB | 0.43 TB | 216 TB |
| Wallet: the stream and evidence files, per day | 0.17 GB | 17 GB | 8.4 TB |
| Wallet: scanning a year, at 0.12 ms per cell | 1.1 hours | 4.4 core-days | 6 cores to keep up |
| A new validator's download | 0.18 GB | 17 GB | 8.6 TB |

Validators have little to compute. The work falls on relays and aggregators, and the reading on relays and wallets. A wallet that reads whole bodies in place of the stream, to hide which memos it fetches, reads 22 GB per day at 100 transactions per second. The last row counts the mutable sections of about two epochs and 128 blocks of bodies, but not the headers or the transparent state. It relies on the stream's digest having two parts (rule K0), without which it would be 6 to 7 times larger.

#### 4. Tests

**End-to-end scenario.** [One run](../../code/systems/lattice-node-design/end_to_end.out) of 12,291 blocks, with the full constants, covers shielding, mints, new and old notes, thresholds, co-payers and every operation on stamps. It also changes a fee, and renews a payment under the same signature one epoch and two epochs later. Every honest transaction is accepted by the ledger. The same scenario is repeated in profile N+, in the standard variant and in the ranked profile. In a separate test, the blinding step does not refuse any of the [1,600 honest releases](../../code/systems/lattice-node-design/refusals.out), which span ten kinds. Appendix C (column pads), Section 5 tries shaped inputs.

**Scripted attacks.** Every one of the [103 attacks](../../code/systems/lattice-node-design/attacks.out) on the circuits and the ledger, run on the default build with epochs of 16 blocks, is refused. In 80 of these the prover is forced to output an object for a false step, which $\mathrm{Dec}$ then rejects. The remaining 23 are stopped by the ledger, the parser or the final proof.

A refusal carries little weight if the attack would have failed regardless. Each attack is therefore rerun with the checks that stop it deleted, wherever those checks can be switched off. Of those 93 attacks, 92 are then accepted, and the last is once more stopped, by the test that a set is monic. In the ranked profile [the counts are identical](../../code/systems/lattice-node-design/attacks_stamp.out). [A further 20 attacks](../../code/systems/lattice-node-design/joint.out), mounted by co-payers, are all refused, and 18 of them are accepted when their check is deleted. Dedicated tests for the signature's algebra, the sync steps and profile N+ appear in Appendices D and E.

**Gaps in coverage.** The checks that a hash output is nonzero are not isolated by any attack, because doing so would require a preimage. The attack that overflows a part's count by merging it with itself runs to several hundred steps, and is therefore tried on ideal objects only. No test runs an extractor.

#### 5. Departures from the specification

The prototype measures costs and exercises the circuits, and it takes shortcuts elsewhere. Those of the wallet and the device are in Appendix F (wallet prototype), Section 5, and the others are these.

- **Hiding.** Witnesses are masked, but the masks come from ChaCha20 and the filters work in floating point, so hypothesis (s) of Clause B in Appendix G is not met. Behavior is not hidden. Masks, column pads and keys are drawn from a seed supplied by the operating system, yet a single process acts as every party using that seed. No part of the code runs in constant time, and there are no waits to conceal timing. The stored outputs come from a fixed seed, which hides nothing.
- **Deadline range.** Like rule FX, the default build checks $`\mathsf{dl}-x<2E`$, while the specification calls for $`\mathsf{dl}-x<\Lambda`$. Theorem 1 of Appendix F (retries) is [false for the wider range](../../code/systems/lattice-node-design/tests/deadline_range.out). A build option turns on the narrow one. The prototype implements neither rule TK nor rule SV.
- **Checks on received data.** Theorem RF relies on three tests that the prototype omits: a sync service's test of buckets, and the tests of a co-payer's part and of a stretch. In addition, the ranked profile offers no retry for a release that cannot be slimmed. $\mathrm{Dec}$ tests commitments with one secret linear functional, drawn once for each process.
- **Transparent pool.** Only a minimal transparent pool exists, with a single kind of script: the hash of an ML-DSA-87 key under the shared matrix seed. In the programs that lack delivery, an input consists of a coinbase coin's number, an amount no greater than that coin's value and the signature.
- **Other users' traffic is filler.** The test drivers record its values directly, with no proof and no entry in $\mathsf{Fwd}$, which rules K4 and K5 would not allow.
- **Ledger.** The ledger is equally bare. There is no proof of work, a transaction is tested for the mempool the same way as for the next block, and each tree $r_j$ is recomputed from scratch. The full scenario uses opaque bytes instead of delivery slots and contains no reorganizations.

The code, not the specification, determines three details. Wire numbers follow the order of the statements that build the circuit, and $\mathsf{vk}$ depends on that numbering. The query counts of the final proof are computed in floating point, as is the table of cosines in the integer test of admission. Two implementations agree only if the numbering is fixed wire by wire, and the counts and cosines are given as integers.

## Appendix I. What is generic

### The interface that the design needs

#### 0. Result

The statement that we prove, and the theorems about it given witnesses, use the fold only through a small interface. Any proof system that offers this interface could take its place in them. A bound in bits asks for more, and privacy asks in addition for a hiding release. What the lattice fold contributes is a good price: cheap hidden joins, a set that shows nothing of how it was assembled, and the lattice equation of ML-DSA in 512 constraints.

#### 1. The interface

- **I1 (steps).** Steps have typed outputs and at most two children. One step can be extracted, and extraction terminates (X1 and X2 of Appendix B).
- **I2 (release).** Whatever its valid children, a release has a distribution that depends only on its public part, and there is a simulator for it.
- **I3 (a container of facts).** Steps can take unions, pass to subsets and insert members, and a validator can check the container against a set. It is *sound* if every member of a step's output is a member of a child, or was inserted by that step. It is *canonical* if its public part is the set alone.
- **I4 (history).** Under a digest that validators compute, a step can prove that a hidden value is, or is not, in a hidden set.
- **I5 (multisets).** A step can prove that two hidden multisets are equal.
- **I6 (final proof).** A proof can be compressed for the block.
- **I7 (hashes and signatures).** Steps can verify a signature, and can compute a hash $H$ that resists collisions and serves as a PRF.

Our polynomial of roots is a sound and canonical container, with products for unions and factors for subsets. A tree of tagged digests is sound too, with a public map of its shape and 32 to 44 bytes left behind at each cut, as in rule C3 of [the cell design](cell-design.md). It is not canonical, because the map shows how the facts were grouped.

**Lemma 1 (transfer).** The results of Appendix B, Sections 2 and 3, and Theorems J1 and J3 of Appendix F carry over, under their own hypotheses, to any system with I1, a sound I3, I4, I5 and I7 whose steps keep the same rules on headers. Here I4 takes the place of the cases of Lemma I that concern evidence. In a field of characteristic below $2^{254}$, a word must be carried as several canonical limbs, so that equal words are equal strings, and the steps must add and compare masks, values, counts, heights and epochs as integers, with checked carries. Pair pads, the sums $z$ that they enter and $\mathsf{rcm}+\mathsf{bl}$ are then added modulo one fixed number of at least $2^{254}$, which takes the place of $p$ in the bundle fact's sum and in Theorems J1 and J3. If I2 uses a simulation trapdoor, a step that takes its branch counts as a case of $\mathsf{Col}$.

*Proof.* The cases of Lemma I that concern stamps follow by induction on derivations, from the soundness of I3 and the rules on anchors, which read only headers. History enters only through the two conditions that a note is included and that its nullifiers are absent. Every other argument says either that two openings are equal or collide, or that a sum of integers stays below the modulus. The largest such sum is that of Lemma M, of up to 240 powers of two below $2^{242}$, and limbs make it a sum over the integers. The sums with pads need no bound: the proof of Theorem J1 works modulo any number, with multisets of tags in place of the polynomials and I5 in place of unique factorization. Theorems S and J3 need only a modulus above $2^{64}+2^{59}$. Then the balance holds in $\mathbb Z$, and no negative net passes the floor's range check. ∎

The lemma holds given witnesses. It uses only the typed steps of I1, and it reads I3 to I5 as exact in a derivation, barring collisions of the hashes that they use. It does not carry over Theorem T. That would also need I6, with X1 for its final proof, Lemma Aim proved again for the new steps, and a term for the error of any randomized test in I3 to I5. A bound on $\mathsf{Col}$ takes more than the collision resistance in I7, since the event includes preimages of 0 and a value of $\mathrm{B2}$ that equals an output of $H$.

The route to Problem P asks for more: I2, the KEM and the rules for wallets. If the container is not canonical, the grouping of the facts joins the list of leaks.

One feature of the design turns out to be optional. Stamps are lifted so that they can merge at a common anchor. But every version already shows its expiry $x$. If $x$ determines the anchor, each fact can name its own, and a stamp needs none.

**Lemma 2 (no lifts).** Let consensus fix a height $h(x)$ for each expiry $x\ge G$ in epoch $e$, with $\mathsf{cl}(e-2)\le h(x)\le x-G$, and let smaller $x$ take the first anchor. In profile N, take $\mathsf{fl}(e-2)$ for $\mathsf{cl}(e-2)$. In the roots $d_i$ and $f$, replace $x$ by a hash, under its own tag, of $x$ and the anchor of block $h(x)$. Then no fact depends on a stamp's anchor, and the anchor word, the type STRETCH and the steps Lift and Unanchor can all go.

*Proof.* The validator computes the new hash from its own chain. Barring a collision, the anchor that a step opens is then the chain's. By K3 the version is accepted at a height $`t>x-G\ge h(x)`$, so that anchor precedes it, as the first anchor does. Theorem F and Section 3 of Appendix B then read as before, with "at its anchor" meaning the anchor that $x$ fixes. The lower bound is for completeness: below it, O2 and O8 let no old note be spent. As $h$ is a function of $x$, nothing new is shown. ∎

The variant adds no bytes. It does add one permutation to each step that proves an action or fee root, and Act2 lacks space for it. A low $h(x)$ delays spends: a note can be spent only once it is recorded at or below $h(x)$, and a NOTE with $\mathsf{te}=e$ only if $h(x)\ge\mathsf{cl}(e-1)$. Taking $h(x)=x-G$ with the default expiry, the anchor a wallet draws is between 11 and 74 blocks old at that moment. In that case a reorganization could kill even a version containing no spend, and in the ranked profile a stamp on the network could be cut or given another fee only inside a larger merge or a block proof.

#### 2. What each part needs

| Part of the design | Needs |
|-|-|
| Facts, and free cuts | I3 |
| Descriptors and the bundle root | I2, I7, and integer sums of masks |
| Hidden signatures and thresholds | I2, I7 |
| Pair pads that cancel by their tags | I2, I5 |
| The epoch read from $x$, and ordered pairs of tachygrams | Consensus rules only |
| Nullifiers derived from $(\mathsf{cm},e_0)$, and the pad as $\psi$ | The hash $H$ |
| Segments of nullifiers bound by a sponge | The hash $H$ |
| Names of chunks, and their trees $r_j$ | I4 |
| Splitting buckets by residues | A field of odd characteristic, I4 by polynomials, and 8 evaluations in one step |
| The lattice equation in 512 constraints | A prime $p>2^{216}$ with $p\equiv1\pmod{512}$, and idle columns of bits |

Sums of masks come cheap in a large field, but the last two rows are the only ones that depend on a field like ours.

#### 3. A sketch on hash-based recursion

To estimate what the same statement would cost on hash-based proofs, we [count](../../code/systems/lattice-node-design/models/hash_sketch.out) the hash calls of one possible construction, where a hash call is one BLAKE3 compression inside a circuit. We use ternary trees, matching the cell design's keyed-data mode, and assume termination. [The hash-node design](hash-node-design.md) takes a different shape, one that keeps lifts and gives each release one hidden child.

The container is a tree of digests, so a merge is a public step and a cut needs no proof. Lemma 2 removes lifts. History is a hash tree per epoch for inclusion, and an epoch tree for absence. Co-payers compare their tags in a fixed order, at about $k(k-1)$ calls for $k$ payers.

| Hash calls | 100 transactions per second | 50,000 per second |
|-|-|-|
| Three positions of any kind, the fee, the anchor, the statement and the simulation trapdoor | 104 | 122 |
| The root $b$, with one of the cell design's hash-based signatures | 11 + 271 | 11 + 271 |
| A plain payment, in all | 386 | 404 |
| Showing that one nullifier is absent | 20 | 26 |
| A year of those, for one note | 2,055 | 2,671 |

A plain payment is cheap, but it must not look different from the others. Notes can be arbitrarily old, and joins must not show, so in this sketch every release has to be able to hold two children. We allow 1,750 calls for verifying a hidden child. [A hidden selector](../zero-knowledge/hidden-selector-child-proof.md) lets one circuit of 3,535 calls spend its room in three ways: on no child, on one child and 1,785 calls, or on two children and 35. A plain payment is then one proof, with room for 11 more signatures or 157 / 120 absent nullifiers. The 35 calls limit a join to 6 co-payers. The hidden selector's theorem on soundness covers only a child of another shape, whose hash calls lie outside the oracle's domain. For children that are releases of the same circuit, the sketch relies on I1.

This shape preserves signing and proving in either order, hidden thresholds, co-payers, renewal, rerandomization and evolving nullifiers. It forgoes the canonical aggregate, with the result that a fee change appears in the map unless the proof is released again. All users also pay for the circuit's full capacity, nine times what a plain payment needs.

A cheaper shape has no children at all. The wallet always sends two proofs, one of $b$ and one of the other roots, for at most two signers. That should still give either order and renewal. But it needs static nullifiers, or old notes would be stranded, so it amounts to the cell design with facts added. Of the two shapes, only this one suits [aggregation with no oracle in a circuit](end-to-end-theorem.md), which has no hidden children.

## Appendix J. Open problems and limits

### Weaknesses, leaks and state

#### 1. Three open problems

**A bad evidence file shows the sync mode on chain.** Both sync modes wait for an epoch's evidence, but not for the same event (Appendix A, Section 8). Mode W waits until it has accepted the file. Mode C waits only until the file is served, and never reads it. So a builder who works with a sync service can serve a good TREE with a bad file. Wallets in mode C carry on, while those in mode W stop once their slack of 1,931 blocks, about 40 hours, is used up. From then on every mined version is known to come from mode C, until someone rebuilds the file, which takes [8.3 core-hours](../../code/systems/lattice-node-design/models/builder_network.out) at 100 transactions per second, and 210 core-days at 50,000.

Profile N gets rid of this stall at 100 transactions per second, though not at 50,000. Two other repairs suggest themselves: mode C could run mode W's test of the file, or rule K3 could wait for a mark on chain that the evidence is available.

The wait is also voluntary, in profile N too. With no evidence at all, consensus still accepts spends of new notes. A wallet that pays before the evidence exists therefore shows that all its inputs are under two epochs old.

**A co-signer can kill a pending payment.** Only an account's own approval can publish one of its pads, but that does not protect the members of a shared account from each other. A co-signer can copy the pad of a pending version's dummy or own note into another payment from that account. If that payment is approved and mined first, consensus refuses the pending one. It can be retried under the same code (rule H1 of Appendix A, Section 9).

**Dust stalls sync.** A wallet in mode W syncs on a fixed schedule with room for $M$ live notes, which is meant to hide how many it has. Anyone who knows its address can send it more. The notes beyond the first $M$ then go unsynced, and beyond a quota they need a rescan, which servers can see. A dust floor puts a price on this attack, but does not stop it (Appendix A, Section 8).

#### 2. Two smaller limits

**A cut needs every root.** The wire format leaves out a stamp's polynomial, and Unmerge needs all of it, including the roots of versions that have expired, been mined or come into conflict. It also needs a mergeable proof, and nobody is paid or obliged to serve the one behind a block proof. So after a reorganization, the versions that survive only under a final proof all die as soon as one of them conflicts or expires.

**A mint must not pay an invoice.** A mint publishes its $\mathsf{pk}$, which for a one-time invoice is the only secret. So a mint to an invoice opens all other payments to it. Wallets must avoid this (Appendix F (keys and delivery), Section 2), since rule K7 does not forbid it.

#### 3. What observers see

These are the leaks that we have found. Showing that some such list is complete is Problem P of Appendix B.

**The chain** shows the fields of each transaction: whether it is stamped, $\mathsf{vbal}$ and with it the fixed fee $\varphi$, the number of cells, the descriptors, the ordered pairs of tachygrams, $`\mathsf{cm}_F`$, the delivery slots and the transparent data. It shows any raised fee, and one bit of choice in the expiry $x$. If transparent keys of another seed take part, the transparent expiry shows the deadline $\mathsf{dl}$. Mints are in the clear. Positions have known roles, since the last is always a payer's change, and the first two of a cell hold only spends or outputs of value 0. Each stamp shows its anchor and which transactions it covers, and one stamp per block is only a policy.

**The mempool,** with the first relay and the aggregators, sees versions that are never mined, and can compare them with those that are. It learns:

- each version's anchor, and how old that anchor was on arrival;
- renewals and raised fees, and from late renewals that the deadline is a long one, as for a shared account;
- which positions are spends, when a renewal crosses the end of an epoch and their pairs change;
- which positions a rebuilt payment keeps;
- repeated pads, and with them the counts of payees, edits and cancellations (Appendix F (retries), Section 3).

How payments were grouped in merging shows only to block provers, and in the aggregates that they fetch.

**Servers** see what a wallet reads. With residue evidence, every wallet reads headers, the names of chunks, each epoch's TREE, and either whole bodies or the stream. With the stream, the server also sees which memos it fetches. Mode W reads each evidence file, and mode C sends lists of nullifiers. A wallet that follows the mempool fetches 286 kB per version. A note that the scan did not find, or a new $\mathsf{vk}$, resets the range that the wallet reads.

**Co-payers and delegated provers** see more, as Theorem J2 of Appendix F and the views of Appendix A, Section 9 describe.

#### 4. The state that remains

We aimed at a stateless wallet, and a few things still have to be remembered.

- **The host** keeps its log of payments, and the session file of each payment until its deadline. Losing that file forces a rebuild, which the mempool can tell from a renewal. A restore loses both, and also the settings for the sync mode, the level of reading and the birthday.
- **The user** keeps the birthday, the account's banner and its record $Z$ on paper. The user must also notice when two approvals show the same sighash $m$.
- **A verifier** retains the private randomness of $\mathrm{Dec}$ and has to draw it again after a fork or a restore. A process resuming from a snapshot has no way to know that one occurred. An alternative, which we only outline, is to derive it for each object from fresh randomness, the host's key and the object's digest.
- **The evidence builder** keeps its seed and its parcels of values, and **relays** keep their records of versions.
