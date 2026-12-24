# Privacy and liveness proofs for the recursive design

A shielded payment publishes hashes of secrets, and such hashes look random. That goes a long way against someone who only reads the chain. An attacker who also *builds* chains has a second source of information, which is how wallets react to them.

Suppose that Alice pays Bob, and encrypts the new note to Bob in the transaction's memo. The attacker copies the ciphertext into a transaction of its own, and mines that in place of Alice's. If Bob's wallet reacts, the attacker has found the payee without decrypting anything. [Tramèr, Boneh and Paterson](https://eprint.iacr.org/2020/220) found leaks of this kind, since patched, in Zcash and Monero. We call a yes or no from honest code a *verdict*. Much of the work on this page is to show that verdicts follow a plain rule, such as "Bob credits the note only if Alice's payment is on the chain", however the attacker rearranges honest bytes.

Our subject is [the recursive design](../systems/recursive-design.md), which checks sums and signatures inside hash-based proofs that anyone can merge. This page continues [the recursive ledger](../systems/recursive-pruned-ledger.md), a model of that design, and [the end-to-end argument](../systems/recursive-design-end-to-end.md). It gives the full games and proofs for their privacy and liveness results, in three steps.

- **Part I takes public memos and ideal proofs.** With the hash as a random oracle, the attacker learns no more than an explicit leak, even as a hired prover or a member of a shared account (Theorem A). Without honest keys or witnesses, it can regroup honest payments and bring their proofs up to date, but cannot otherwise alter one (Lemma H5). So it cannot tell apart two histories that match in their public data and verdicts (Theorem B).
- **Part II encrypts the memos.** Matching histories remain indistinguishable, given ideal proofs and a KEM that is, among other things, anonymous and robust (Theorem D and Corollary D1). Unless one mask of the memo is changed, or the KEM's ciphertexts are unpredictable under every well-formed key, payees' keys must be ones that the KEM's key generation can output, which devices do not test. With a fixed hash in place of the oracle, a note must also be opened right after it is planned, or never. The game is narrower, and it gives up hiding whether two known addresses belong to one account.
- **Part III brings in real proofs,** those of the design's 81 kB variant. For one set of rules and no caches of earlier proofs, it reduces privacy to assumptions on the hash, the KEM and signatures, and on extraction, hiding, the circuits and the provers' programs (Section III.7). These carry no numbers, so the result is a reduction and not a level in bits. It also treats *liveness*: that an honest payment can be proved, and then carried into a block proof. There we show that witnesses exist and that the protocols are complete, and we assume that the programs follow them.

Attackers are classical, except that Theorem D for a fixed hash also covers quantum attackers whose moves are classical (Section II.5), and Statement 3 those who turn quantum after their last move. Both then need the assumptions on the hash and the KEM, and Statement 3 also those on hiding proofs, to hold against quantum programs. The wallets and the KEM are those of the recursive ledger's model, which is simpler than [the specification](../systems/recursive-design-specification.md), and the results do not cover the specification's wallets. Privacy with real proofs also needs the constant of the circuits' simulation trapdoor to be drawn at random, and the specification's is the hash of a public string (Section III.6). The proofs are on paper. [The recursive ledger's Lean](../../lean/systems/recursive-pruned-ledger/) proves variants of Theorems A and B, for fixed rosters whose seats are not sorted by key, with no malicious member, one-time key or copy step. Of Theorem D's oracle case it proves the game hops for the KEM and the masks, and a case without scanning, the move Tell, viewed accounts or exposed payees, in which the memo's keys are drawn independently. Both put the memo outside the signed data, and carry a bound other than the theorem's. [The end-to-end argument's Lean](../../lean/systems/recursive-design-end-to-end/) proves variants of Lemma 4 and Theorem 1(a) of Part III, for the base ledger's wallets and with the extractor as an arbitrary function.

## The ledger in brief

The recursive ledger extends [the base ledger](../systems/hash-signature-ledger.md), and we keep the notation of both. This section recalls what the proofs use. A *word* has 256 bits, and $H_t$ hashes a list of words under a tag $t$. A *call* is a tag with its arguments, and a *break* is a collision or a preimage of 0.

**Notes.** An account's signing keys stay on its *devices*. Its *host*, the computer that plans and proves, holds the *view root* $\mathrm{vr}$ and the *account key* $\mathrm{avk}$, which commits to those keys. For each address index $k$, the view root gives words $\beta$ and $\mathrm{nk}$. From these come $`\mathrm{ak}=H_{\mathrm{ak}}(\mathrm{avk},\beta)`$ and the address key $\mathrm{pk}$. A note $(\mathrm{pk},v,\psi,\mathrm{rcm})$ has a value $v$, a nonce $\psi$ and a blind $\mathrm{rcm}$. Its nullifier changes with each *epoch*, a fixed run of blocks. Its commitment, and its nullifier for epoch $f$, are

```math
\mathrm{cm}=H_{\mathrm{cm}}(\kappa,\psi,v)\quad\text{with }\kappa=H_{\mathrm{own}}(\mathrm{rcm},\mathrm{pk}),
```

```math
\mathrm{nf}_f=H_{\mathrm{nf}}(\mathrm{mk},f)\quad\text{with }\mathrm{mk}=H_{\mathrm{mk}}(\mathrm{nk},\mathrm{ak},\mathrm{rcm},\psi).
```

**Transactions.** An *action* spends or outputs one note, and publishes a *pair* of words $`(\mathrm{tg}_0,\mathrm{tg}_1)`$. A spend proved in epoch $e$ shows $`(\mathrm{nf}_e,\mathrm{nf}_{e+1})`$. An output shows $(\mathrm{cm},\psi)$, and its nonce is called its *pad*. The $n$ actions fill $c$ *groups* of $C$, and group $j$ publishes a *descriptor* $A_j$, a hash of its keys, actions and running sum under a blind $\gamma$. Each group's proof opens its own descriptor and the one before, cyclically, so the descriptors form a *ring*.

The *signed data* (or *effecting data*), whose hash is $\mathrm{tx}$, are $n$, the descriptors, the memo and five public fields: the value $\mathrm{vb}$ that leaves the shielded pool, the name $\mathrm{id}$ of a transparent (unshielded) input, further data $\mathrm{ext}$, a branch number $\mathrm{br}$ and an expiry $\mathrm{ex}$. A *version* of the transaction adds what can change without a new signature. That is a chain length $\ell$ with its *anchor* (a hash of the chain's state), the epoch $e$, the pairs, the fee and the commitment $`\mathrm{cm}_{*}`$ to the change. The descriptors fix the change's value $w$ before the fee, so it ends with value $w-\mathrm{fee}$, and its nonce is $`A_{c-1}`$. They also fix a cap on the fee and a last epoch $\bar{e}$.

**Checks.** Each group has a value statement, with conditions V1 to V8, and a signature statement, with S1 to S3. Among other things, the value statement opens the anchor (V1), and shows that each input is a *leaf* of the chain's commitment tree (V7). It also shows that the input's nullifier is absent from the recorded set $F_f$ of each closed epoch since the note's birth (V8). Each absence takes one *read*, a Merkle path to a gap in the *epoch tree*, which holds that set in sorted order. A group has at most $K$ reads.

Validators run checks N1 to N8, of which N1 tests a version's shape. A device recomputes the descriptors (D1), and checks that it is shown the whole transaction and that this balances (D2′, in place of the base ledger's weaker D2). It also checks that there is a deadline (D3), that the account's threshold is within the allowed limit and the room that the groups have for signers (D4), and the memo (D5). A host's test *Accept* credits a note that is its own, is a leaf and is unspent.

**Plans.** The host turns a request $\mathrm{req}$ into a *plan*, a payment laid out for approval, and a device *runs* on it by approving and signing. All of a plan's randomness comes from *seeded words* $`H_{\mathrm{co}}(\mathrm{hk},z,\mathrm{req},\cdot)`$, where $\mathrm{hk}$ derives from the view root and $z$ should be fresh. They give the blinds ($\zeta$ for $\gamma$, $\theta$ for an action, $s$ for a pad), the order of the actions and a mask for the running sum $\sigma$. A plan without inputs is signed under a *one-time key* of the host's.

**Accounts.** An account's *roster* has a label, a threshold $\mathrm{thr}$, a digest $\mathrm{lz}$ of transparent keys and up to 16 *seats*. From its seed and the label, a seat's device derives a signing secret $r$ with public key $\mathrm{vk}$, and a second secret $\mathrm{ask}$ whose hash is the *token key* $\mathrm{tk}$. Seats are sorted by $\mathrm{vk}$, and their leaves $`H_{\mathrm{lf}}(\mathrm{vk},\mathrm{tk})`$ form a tree with root $\mathrm{kr}$. Then $`\mathrm{avk}=H_{\mathrm{pol}}(\mathrm{thr},\mathrm{kr},H_{\mathrm{hv}}(\mathrm{vr}))`$. A shared account's view root hashes one *part* from each member. A device *enrolls* a roster by checking it and returning a MAC.

**Modes.** An upgrade table has a *row* of parameters for each branch number. A row picks one of four modes, in which each signer fills a *slot*. Mode Qu checks a quorum of signatures in each group. Sp lets a *wide* quorum, too large for one group, continue in the next, above a hidden *bound* on the seat (conditions W1 to W3). Cy counts signatures over several steps. Eo allows [signing and proving in either order](../../goals.md#r6). There a signer gives a *token*, a signature under the blinded key $`H_{\mathrm{ot}}(\eta,\mathrm{tk})`$, and a *link* replaces the signature statement. A version shows one such key $\mathrm{ot}$, which is the device's if the plan is *linked* and otherwise the host's.

**Merging.** The instances of a group's two statements are hashed into *items* $`\mathsf{v}_j`$ and $`\mathsf{s}_j`$, and a *join* hashes two words. A *stamp* covers one or more versions by proving a *root* $`H_{\mathrm{it}}(\mathrm{wd},\mathrm{an})`$, where $\mathrm{wd}$ joins all their items and $\mathrm{an}$ is an anchor. Roots are derived in steps. The step *pay* proves $`\mathsf{v}_j`$ from a witness. The step *val* does the same with a *cache* in place of reads: an earlier proof of *facts*, each saying that a note's nullifiers are absent over some epochs. The step *mix* joins proved words, takes joins apart (a *cut*), adds *authority words* such as $`\mathsf{s}_j`$ from their witnesses, and *lifts* a root to a later anchor. A *mint* is a leaf made in the clear.

The circuits also accept a preimage of a public constant. This is the *simulation trapdoor* of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010). Nobody generates the preimage, and whoever found one could forge proofs. With ideal proofs, we count it as a break.

**Numbering.** The results of Parts I and II are named by letters, and numbered results there belong to other pages. Theorems 3 and 6, Corollaries 1 to 3 and Proposition 1 are the base ledger's, and Theorem 7 is in [the base ledger's supplement](../systems/hash-signature-ledger-games.md). Theorems 11 to 13 are the recursive ledger's, and Proposition 3 and Theorem 14 are in [the recursive ledger's supplement](../systems/recursive-pruned-ledger-privacy.md). Those pages state Theorem A, Lemma H5 and Theorem B in short form as Theorem 12(a) to (c), and Corollary D1 as Theorem 13 for a random oracle and as Theorem 14 for a fixed hash, which also covers the game of Theorem B. Part III keeps the numbers of the end-to-end argument. Labels of events and stops, such as A1, B1 and S1, are local to the Part that defines them.

## I. Public memos: the leak, lifts and policies

The design's devices sign only encrypted memos. Making the memos public lets us study its other rules first.

The method is that of the base ledger's Theorem 6: run the honest code on symbols in place of values. Take an output's commitment $\mathrm{cm}$. While its blind is secret, a simulator can show a random word instead. If the note is later opened, the attacker can recompute the hash, so the simulator is told the formula and programs the oracle to match. Whatever the simulator must be told is the *leak*.

Shared accounts add a difficulty. Seats are sorted by public key, so honest code branches on a function of the secret $r$, and symbols cannot be sorted. We let the machine that computes the leak draw $r$ itself. The price is that refusals and repeats may show the order of the keys.

### I.1 The model

The hash $H$ is a random oracle, which the attacker $\mathcal{A}$ queries classically. In all three Parts, seeds and fresh words are independent and uniform. The table of rows is public. One move adds a row at any time, and the simulator is told of it. Another sets the rows that a device knows. Signing is a function of $r$ and the message, and verification is a function too. The signature scheme is perfectly correct and uses none of our tags.

An ideal *proof box* stands for the proof system. It keeps a *public record* of proved pairs (row, output) and of tokens (key, message). It evaluates each step that $\mathcal{A}$ hands in, using $H$ and this record. For a token, $\mathcal{A}$ hands in $\eta$, $\mathrm{ask}$ and the message. Honest steps run on a private record that extends the public one.

The attacker builds all chains, and drives honest parties by *moves*. A chain that a move names must be accepted by validators. Five moves are the base ledger's. **Address** shows an address key, **Open** a note and **List** one nullifier. **Credit** shows the verdict of Accept on a named chain. **Job** shows the witness of one group's value statement, as to a hired prover. A plan's notes are named by their role, such as "the second payee's", and never by their position.

Some of the other moves hand over keys. A *key move* on an account, or on a plan's one-time key, shows $\mathrm{thr}$, $`H_{\mathrm{hv}}(\mathrm{vr})`$, and the $r$ and $\mathrm{tk}$ of every honest seat.

- **Name** sets up a roster. It gives the label, $\mathrm{thr}$, transparent keys and $\mathrm{lz}$ as words. Each member is a seed, or a *malicious* seat whose keys and part $\mathcal{A}$ writes. Honest code sorts the seats, makes its parts, enrolls and shows one bit. A lone seed makes a *single* account, and other moves name only rosters that passed.
- With a malicious seat or a corrupt seed, Name first shows the honest $r$ and $\mathrm{tk}$, even if it then refuses. Then $\mathcal{A}$ writes its keys, sees the honest parts and writes its own, and the move ends as a key move.
- **Plan** takes $\mathrm{req}$, $z$ and the signers, named by seat or by member. The request holds $\mathrm{br}$, $\mathrm{ex}$, whether to link, and the bounds, which are written or computed from the signers. Plan refuses an unlisted branch, and refuses if an honest signer does. It also refuses a request to link, unless the account is single and the plan has inputs.
- **Request** shows a plan's request to one signer, and the reply. For a shared account this includes $\mathrm{vr}$. **Hand** supplies a malicious slot for a plan, but only after a Request on that plan and roster.
- **Release** proves a plan on a named chain, with or without caches, and shows a refusal or the version with its anchor and $\mathrm{ot}$. It makes the tests of the base ledger's Prove, on that ledger's epoch trees, and tests that the slots fit (below).
- **JobS** shows the witness of a signature statement, and under Eo **Link** shows that of a link instead. Both test the slots as Release does.
- **Cache** names a row, a chain, anchors, a first epoch and some notes, or one group of a plan. It tests that the row has the cache steps, that the facts fit the cache's tree, that the anchors are in order and that each $`\mathrm{nf}_f\notin F_f\cup\{0\}`$. It shows a refusal, or the opened cache that those steps (sync and update) make, with the key $\chi=\mathrm{mk}$ of each note.
- **View** shows $\mathrm{avk}$ and $\mathrm{vr}$. **Corrupt** shows a seed and its rosters, even refused ones. After that, **Steal** takes a plan of such a roster, and shows its openings, its slots and all its seeded words except those for the order and the mask.

Request, View and Corrupt are key moves on their accounts. JobS, Link and Steal are key moves on the key under the plan's descriptors.

Slots *fit* if the malicious ones pass on the public record, and the row's steps are satisfied in all that concerns numbers. So there are $\max(1,\mathrm{thr})$ distinct seats, Cy has $\mathrm{thr}\ge 1$, Qu and Eo have no wide quorum, W2 and W3 hold, and any cache has its steps in the row and room for its facts. If the plan is linked, the device must have run on it.

A plan's $z$ is fresh or replays an earlier fresh one. The attacker may even choose $z$, if that account's view root never becomes known. (Outside the event Bad below, it can tell this from its moves.) Further seeded words give the blind $\vartheta$ of a wide plan with inputs, and the word $\eta'$ from which devices derive $\eta$. In a plan without inputs they give the one-time key's $r$, $\mathrm{ask}$ and $`H_{\mathrm{hv}}`$, and its slot takes the devices' $\eta$. Separate ones give the $\eta$ and $\mathrm{ask}$ of a host's $\mathrm{ot}$.

Honest moves add only these to the public record: the root of a release under the row of $\mathrm{br}$, its token under $\mathrm{ot}$, and the honest tokens in Requests, Links and Steals. A shown cache is not recorded, since $\mathcal{A}$ can derive it.

In all three Parts the attacker sees verdicts, but not the time that they take. That matters, since a wallet that is seen to reject a copied memo more slowly than others do has named itself as the payee, as in the timing attacks of [Tramèr, Boneh and Paterson](https://eprint.iacr.org/2020/220). Nor do we model replies from services that prove absence for wallets.

**Leak and Sim.** The machine Leak runs the honest code on terms. A *node* is a seed, a $z$, or a hash of nodes, plain words and numbers. A hash node is *open* if all the nodes among its arguments are known. A node is *known* if it is open or was shown, and otherwise it is *secret*. A *handle* is a shown node that is not open, like the commitment above before its opening. Leak tests known nodes by value, and answers "unequal" when a secret node is compared with anything else.

At each move Leak outputs the numbers, plain words and verdicts shown. For each node shown it outputs "new", or a pointer to an earlier showing, or a *recipe* that computes the node from words already seen. It also outputs a recipe for each handle that opens. The simulator Sim sees these outputs and the attacker's calls to $H$ and the box, but not the moves. It draws a uniform word for "new", evaluates recipes, and programs $H$ when a handle opens. So far this is the base ledger's pair of machines. We make four changes.

- (L1) The *decoded* nodes are every $r$, one-time ones included, and the seeded words for the order and the mask. All other nodes are *opaque*. Leak itself draws the value of each decoded node that is not open when made, and what honest code computes from it ($\mathrm{vk}$, seats, orders, sums) counts as a plain word. When an $r$ is shown or opens, Leak sends its value, which Sim uses in place of a draw. From then on it is a handle, with a recipe when it opens.
- (L2) A term holds each known node by its value. So the order and the mask depend on $(\mathrm{hk},z,\mathrm{req})$ alone, whoever asks or signs. Recipes still unfold open nodes.
- (L3) Leak's lookups in Sim's tables also read the public record, and $H$ at points made of words.
- (L4) Leak names by recipes what is to be recorded, and Sim records it. Handles that open at a move are programmed first, the innermost first.

### I.2 The leak theorem

Let $Z$ bound the number of nodes, including those of honest inner steps, and of caches epoch by epoch. Let $Q$ bound the answers of $H$, one per point, plus the distinct words that $\mathcal{A}$ writes or that are arguments or values of nodes.

**Theorem A (the leak suffices).** The attacker tells the real game from Sim with Leak with advantage at most $QZ/2^{256}$. Signers may be named by seat or by member.

The idea is that the two games can differ only if some word hits the value of a secret node. There are $QZ$ pairs of a word and a node, and each matches with probability $2^{-256}$. Four lemmas show that nothing else can separate the games.

We work in the simulated game. A node is *made* when honest code first computes it. If it is open at that time, its value is looked up. Otherwise a uniform value is *drawn* for it, to be used when the node is shown, or as the oracle's answer if the node opens unshown. A node's *point* is the call that results from putting values for its arguments. The event *Bad* is that either of these happens.

- (B1) A drawn value equals another, or a fresh answer of $H$.
- (B2) The drawn value of an opaque node equals 0, or a plain word that was written, tested or put in a term before the node was known.

**Lemma H1 (guards).** A hash node that is not open has a secret opaque argument, its *guard*.

*Proof.* Some argument is a secret node, and it cannot be a decoded one. Only key generation and signing read $r$, only decoding reads the words for the order and the mask, and no hash reads a signature. ∎

**Lemma H2 (points).** Outside Bad:

- (a) The point of a node that is not open is never queried by $\mathcal{A}$, by the box on the steps of $\mathcal{A}$, by a validator or by a lookup, before or after the node is made.
- (b) No two nodes share a point.
- (c) No answer to a query of the kinds in (a) is the value of a handle or of a secret node.

*Proof.* Induct on time. An answer is fresh, or by (a) it is the drawn value of an open node. With B1 this gives (c).

For (a), the point holds a guard's value. In the query, that argument is a written or plain word, which B2 excludes, or a shown value, which B1 excludes, or an earlier answer, which (c) excludes. Steps also compute numbers, such as $w-\mathrm{fee}$, sums, epochs and lengths, and use constants of the row. These stand only where honest terms of the same tag and length hold numbers too, and 0 is covered by B2.

For (b), take the last time, up to the present, at which the two terms differ. Where they differ, one has a secret opaque node. The other has a secret node, a known value or a plain word with the same value, which is B1 or B2. ∎

**Lemma H3 (tests).** Honest code branches only on numbers, plain words, known values, the public record at known values, and the equality of a node with a node or a word. The one exception is the choice of a gap for a read, which only the box sees.

*Proof.* We go through the moves.

- Name tests limits on the threshold, label and members, that the $\mathrm{vk}$ rise and that $\mathrm{lz}$ opens, all on words. That the $\mathrm{tk}$ differ is a test of equality.
- Plan makes the base ledger's tests, which are of these kinds. The device's test of its row, and D2′, D3 and D4, read numbers. The MAC and D1 compare a node with itself.
- An honest slot is judged by its seat, which is a number, and fit reads seats. A malicious slot climbs from written words to a root, and compares it with $\mathrm{kr}$, which for a one-time key may be secret. Its signature is verified on the message, or its token is looked up on $`\mathsf{s}_0`$, and both have been known since the Request. Whether it is linked is an equality with $\mathrm{ot}$.
- Credit, Release and Cache test that the chain is accepted, on words and the record. They compare $\mathrm{pk}$, $\mathrm{cm}$ and $`\mathrm{nf}_f`$ with words, and they test epochs, fees, counts of reads and depths. Which gap holds a secret $`\mathrm{nf}_f`$ goes to the box only. ∎

This is why Hand must follow a Request. We ask only correctness of the signature scheme, so a malicious key might accept a signature exactly when the message is even. A verdict on that slot would then reveal a bit of a message that is still secret.

**Lemma H4 (honest steps pass).** If a Release or Cache passes its tests, the real box outputs its root or cache.

*Proof.* V1 and all paths, reads and lifts repeat the validator's calls. They exist by the base ledger's Lemma 1(b) and the count in the recursive ledger's Lemma 8, and because an absent $`\mathrm{nf}_f\ne 0`$ lies in a gap of any set. V2 to V6, S1, S2, W1 and every opening in mix, update, val and links compare a value with itself. The conditions on numbers were tested. Honest signatures verify by correctness, honest tokens (that under $\mathrm{ot}$ too) are in the private record, and malicious slots were tested.

Caches are built note by note, as in Theorem 11(c), and then merged by updates at one anchor. A group without reads uses pay, and a cache without reads uses one empty sync. An anchor reaches any later one by one lift per epoch. No step tests a hash value for inequality, except in reads. ∎

*Proof of Theorem A.* Run the real game beside the simulated one. Seeds and fresh $z$ take their drawn values, an honest call at a new point takes the value of its node, and other new points take a common sample. By Lemma H2(a) and (b), the point of a node with a drawn value is new when the node is made, so outside Bad this is the real distribution. We keep the invariant that the views, the public records and the answers to the queries of $\mathcal{A}$, the box and validators agree, and that each honest value is its node's.

By Lemma H2(a), a query meets the point of an open node or of no node. A handle that opened was programmed there, at a point not queried before, and by L1 so was an $r$. Other nodes give the common sample. The words for the order and the mask never open, since $z$ or $\mathrm{hk}$ stays secret. So the two games agree on the attacker's steps and on which chains are accepted.

At a move, Leak takes the real branches by Lemma H3, because an equality with a secret node that fails on terms also fails on values (B1, B2). By Lemma H4 the box adds no refusal. A shown node is new, a repeat or open, and in each case Sim writes its value. A signature is shown only when $r$ and the message are known. What a move records is also known at that move. A release shows all descriptors, pairs, $`\mathrm{cm}_{*}`$ and $\mathrm{ot}$. A Link shows $\eta$, $\mathrm{tk}$ and $`\mathsf{s}_0`$. Request and Steal open all the $A_j$ and the keys of their tokens.

It remains to bound Bad. In the simulated game nothing reads the value of an opaque node while it is secret, and each drawn value and fresh answer is uniform when it comes. So each pair of a drawn value and a word counted by $Q$ causes Bad with probability at most $2^{-256}$. Tested words are among those counted, being written words, answers or values. The pair of a node with its own value pays for the case of 0. ∎

The leak does depend on the order of the keys. Name the signers by member and replay a $z$ for two wide plans, and the descriptors show whether the two sets of bounds agree. If signers are named by seat, the dependence can be removed.

**Corollary A1 (signers named by seat).** Let moves name signers and bounds by seat, and let all devices know the whole table. Then Sim may draw each $r$ itself, when Leak calls it "new". Leak holds $\mathrm{vk}$ as a symbol until then, reads $r$ by a lookup, and sorts a roster once all its $r$ are known, perhaps through moves on other rosters. The bound gains the probability of a *key tie*, in which two drawn $r$ give one $\mathrm{vk}$.

*Proof.* Take a roster with an $r$ that has not been sent. (Of a refused roster, only the bit is read.) It has had no key move, so it has no malicious or corrupt seat. That member's $\mathrm{tk}$ is secret, being shown only with $r$. A copy of the member's leaf would need $\mathrm{tk}$, so any roster with this leaf holds this member, and has had no key move either. Hence $\mathrm{kr}$, the parts, $\mathrm{vr}$, the MACs and all nodes above the leaf are secret, and $\mathrm{avk}$ is not open.

The tree's other nodes are secret, or are open and shown only by the recipes of other rosters. Which of them are made changes draws and lookups, but no output. Two rosters have the same list of leaves exactly if they have the same set of keys. Wherever a $\mathrm{vk}$ stands, in one-time keys too, equality is already decided by $\mathrm{tk}$ or by the MAC's other arguments. So equalities of terms read neither the order nor $\mathrm{vk}$. Without a key tie, a roster of distinct seeds passes the test that keys rise, all seats answer alike, and D4 and fit read numbers. A key move first sends every $r$. So nothing earlier depends on this one. ∎

**Reading the leak.** Theorem A says that the leak suffices, and for plays without Steal, Proposition 3 says what is in it, by listing the moves that show or open each node. Its entries for keys say that $r$ and $\mathrm{tk}$ are shown by a key move on any roster that holds them. A leaf opens with its $\mathrm{tk}$, the root $\mathrm{kr}$ with all the leaves, and $\mathrm{avk}$ with $`H_{\mathrm{hv}}(\mathrm{vr})`$. So a $\mathrm{vk}$ enters a recipe only with its $r$.

The leak also says when a handle repeats. Collisions among answers aside, this is read off the terms.

| These words | repeat with |
|-|-|
| $r$, $\mathrm{tk}$ | the seed, the type (single or shared) and the label |
| $\mathrm{vr}$, $`H_{\mathrm{hv}}(\mathrm{vr})`$ | the account |
| a MAC | the account and the member |
| a part | the member, the label, $\mathrm{lz}$, $\mathrm{thr}$ and the leaves |
| $\vartheta$, $\zeta$, $\eta'$, $\eta$, $\mathrm{ot}$, $`\mathsf{s}_0`$, one-time keys | the plan's seeded words |
| $\mathrm{mk}$ | the address, $\mathrm{rcm}$ and $\psi$ |

The table shows why a member must not reuse a label, which our design forbids but does not enforce. Keys repeat with the label, so key moves on two rosters with one label show their common members.

Worse, a part depends on the other members only through their leaves. Let Alice and Bob share an account, and let both be willing to set up another under the same label. The attacker starts a setup with Bob, and learns Bob's public keys. It then starts one with Alice, with the same threshold and transparent keys, and presents Bob's keys as its own. Alice's device computes exactly the part that it gave for the real account. The same trick, with Alice's keys, gets Bob's part. The two parts give the view root of an account on which no key move was ever made. [A toy model](../../code/zero-knowledge/recursive-privacy-liveness/public-memos/rosters.py) runs this attack on our design.

On the other hand, the leak lets a wallet hire a prover for its value statements without naming its account. To state this we let $\mathcal{A}$ send moves in pairs. The left moves make one history and the right moves another, and the game runs one of these two *sides*.

**Corollary A2 (provers of value statements do not learn the account).** With public memos, let $\mathcal{A}$ send pairs of moves among Name without malicious seats, Address, Open, List, Credit, Plan with fresh $z$, Release, Job and Cache. Let all devices know the table.

- The sides may differ only in rosters, payers, signers and bounds (named by seat), whether to link, and one renaming of addresses. An address is an account with an index, where Names with one $\mathrm{avk}$ are one account. As in the base ledger, a plan's input $(k,N)$ names address $k$ of its payer, so on each side the inputs of one plan lie in one account. The renaming is one-to-one, and paired moves name addresses that it matches, in Credit and in a plan's inputs too. Beyond that it need not keep accounts together. The requests agree in all else, and so in $n$, since plans here are laid out as in the base ledger.
- The sides agree in the tests on $\mathrm{thr}$, $\mathrm{lz}$, label, members, signers, bounds and linking. They also agree in whether there is a signer at all, since only devices test D2′ and D3.

If $Q$ and $Z$ bound either side, the advantage is at most $2QZ/2^{256}$, plus the two sides' probabilities of a key tie.

*Proof.* No $\mathrm{vr}$, $\mathrm{avk}$, $\beta$, $\zeta$ or $\eta$ becomes known. So $\mathrm{nk}$, $\mathrm{ak}$, $\gamma$, $\mathrm{ot}$ and the seeded words are new, or repeat with the address or the plan, and every recipe reads only nodes above them. The renaming takes the keys $\beta$, $\mathrm{nk}$, $\mathrm{ak}$ and $\mathrm{pk}$ of an address, and the terms above them, to those of its partner. It is one-to-one, so it preserves equalities among these terms. It need not preserve whether two addresses share $\mathrm{avk}$ or $\mathrm{vr}$, but no test beyond those on which the sides agree compares these: the MAC and D1 compare a node with itself. Otherwise Accept and Plan read an account only through the keys of the addresses named, and Plan also through its seeded words and the $\mathrm{ak}$ of positions without a spend, which with fresh $z$ repeat only with the plan. Plan's test of an input compares the note's $\mathrm{pk}$ with that of the address named, and both are matched. So their other tests agree too. So, on common words for the order and the mask, Leak's outputs agree. Apply Corollary A1 to each side. ∎

With fresh $z$ and no key move on any account, then, such a prover learns that the addresses spent in one plan share an account, and the outcomes of those tests, such as that the threshold fits the slots of the plan's groups (D4). It learns no more about accounts. This is in our model, where change may go to any address and $\mathrm{id}$ is not tied to $\mathrm{lz}$. A job still shows each input's nonce, and so the transaction that made it. Under the design's memo check D5, which this Part leaves out, a spent change also belongs to that transaction's payer.

### I.3 Lifts, merges and cuts

Anyone may merge stamps, cut them and lift them. Could an attacker use this to move half of an honest payment into a transaction of its own, and see who reacts?

If it holds no honest witness, the ring prevents this. To prove a group, the attacker must compute its descriptors, pairs and change as hashes, and it cannot compute a handle. So a group that shows a handle was cut whole from an honest release. That group names the descriptor before it, which is another handle, so the group before is honest too, and so on around the ring.

The attacker could also look for collisions among its own items and joins. Outside Bad, a break among the answers to queries has probability at most $(\binom{Q}{2}+2Q)/2^{256}$, which is at most $Q^2/2^{256}$ for $Q\ge 3$.

**Lemma H5 (honest versions move whole).** Suppose that there is no Job, JobS, Link, Request or Steal. Outside Bad and breaks, an accepted version with a handle among its descriptors, pairs and $`\mathrm{cm}_{*}`$ has the signed data, $e$, pairs, fee, $`\mathrm{cm}_{*}`$ and $\mathrm{ot}$ of a release. If those moves are barred only for the plans with the $(\mathrm{hk},z,\mathrm{req})$ of one plan $P$, this still holds for versions with a descriptor of $P$.

*Proof.* Let $\mathcal{T}$ be the least set that holds 0, the items of released roots, the items and authority words for which $\mathcal{A}$ gave a witness, and all joins of its members that were queried or that a release computed. Under Eo, the items of a release include the words $`H_{\mathrm{dl}}`$ and $`H_{\mathrm{dr}}`$ that stand for its links and its token. Without a break, a value fixes its tag and arguments. So the arguments of a join in $\mathcal{T}$ are in $\mathcal{T}$, and by induction on the record, each recorded root $`H_{\mathrm{it}}(\mathrm{wd},\mathrm{an})`$ has $\mathrm{wd}\in\mathcal{T}$. This argument reads no anchor, so it does not matter how steps lift, choose or ignore anchors. A step that copies a child's output adds nothing either. Hence all the version's items lie in $\mathcal{T}$.

A pay or val step of $\mathcal{A}$ computes $`A_{j-1}`$, $A_j$, the pairs and $`\mathrm{cm}_{*}`$ as answers of $H$, and a signature statement or link computes $A_j$. By Lemma H2(c) none of these is a handle. So some $`\mathsf{v}_j`$ is an item of a released plan $P$. Then $`A_{j-1}`$ is a descriptor of $P$, and a handle because $\gamma$ stays secret. So $`\mathsf{v}_{j-1}`$ was released too, and by B1 it belongs to $P$. (Plans with one $(\mathrm{hk},z,\mathrm{req})$ count as one. An input fixes $\mathrm{avk}$, and without an input the key is a seeded word.)

Go around the ring. Each item says whether its group is first, which aligns the groups and fixes their number. Take the release of the last group. It has the version's $e$, fee and $`\mathrm{cm}_{*}`$, and a plan's pairs depend only on $e$. Finally $`\mathsf{s}_j`$, or $`H_{\mathrm{dl}}`$ under Eo, is a released item of $P$. It fixes $\mathrm{tx}$, and under Eo also $\mathrm{ot}$. ∎

This lets us carry over the game of Corollary 3, a relative of ledger indistinguishability in Zerocash ([Ben-Sasson et al.](https://eprint.iacr.org/2014/349)). The attacker sends pairs of moves of one kind, among Address, Open, List, Credit, Plan and Release. Name, without malicious seats, and the moves on rows are unpaired, so both sides pick from the same rosters and rows. The attacker may lift, merge, cut and mint. In a row with the cache steps, a cache has room for $C$ facts.

A rule gives the verdicts of both sides. It tests a node that is not open against a chain by looking at the releases that the chain *holds*, meaning that it has a version with their $\mathrm{tx}$, $e$, fee, pairs and $`\mathrm{cm}_{*}`$. In other tests it takes open nodes by value and the rest by term, and a shown $\mathrm{pk}$, $\mathrm{rcm}$ or $\psi$ stands for the word of the paired move. The game stops unless the verdicts agree and the following hold.

- Paired plans agree in $n$, the five public fields and the memo. No plan repeats another's $(\mathrm{hk},z,\mathrm{req})$, whoever signs.
- Paired releases name paired plans and one chain, $\ell$ and fee. A plan is released in two epochs only if its partner has as many spends.
- A release's inputs that are leaves are at most $K/C$ epochs old. There is no such bound for a release that uses caches.
- Paired lists have one $f$. On neither side is a nullifier shown again, in the same version or later, except by the same action.
- Paired openings name outputs of paired plans, or their changes at one fee, with one value. Each $\mathrm{pk}$ or $\mathrm{rcm}$ that a move shows is new on both sides or the same word on both. A written word, 0 included, is not new.

**Theorem B (indistinguishability under merging).** In this game the advantage is at most $2(QZ+Q^2)/2^{256}$, where $Q$ counts both sides and $Z$ adds their bounds. This covers one-time keys, mode Eo and all the recursive ledger's steps. For the base ledger extended only by items and lifts, the bound is $(2QZ+Q^2)/2^{256}$.

The first bound is about $2^{-55}$ at $Q=2^{100}$ and $Z=2^{40}$.

*Proof.* Verdicts on fit, on known rows and on repeated plans read seats, which Leak draws alike whichever side is run. The leaves of mints are answers of $H$. So by Lemmas H5 and H2(c), a handle is a leaf, a recorded word or a descriptor of a chain only where a release put it, and a secret node is nowhere. The rule therefore gives Leak's verdicts. Which pair of releases a version matches is read from shown words, and two pairs that it matches have the same plans, $e$ and fee.

No $\mathrm{vr}$, $\mathrm{avk}$, $\beta$, $\zeta$, $\eta$, $s$ or $\theta$ is shown. So descriptors, pads, nullifiers, $\mathrm{pk}$, $\mathrm{rcm}$ and $\mathrm{ot}$ are handles. The public hashes above them (items, joins and roots) and each opened $\kappa$ and $\mathrm{cm}$ have the same recipe on both sides. Neither $K$ nor a cache's size is ever exceeded, so no verdict reads an order of actions. Plans have distinct seeded words, so repeats go by pairs of plans.

That leaves the positions of the actions. Ties among the order words fall under B1, so take the orders to be uniform and independent. The condition on $\mathrm{rcm}$ matches the opened outputs of paired plans one to one. A position shows in only two ways. An opened output can be found in a release by its $\psi$, and a second epoch changes the pairs of the spends alone. Nothing else shows one, because nullifiers are new or repeat in position, and a written note equals a planned one only through its shown $\mathrm{rcm}$.

Now induct on the moves. Given the view, on either side the other actions lie uniformly on the free positions, and after a second epoch the outputs lie uniformly on those that kept their pair. So an opening takes a uniform such position, and a second epoch takes a uniform set of free positions, one per spend. The sides agree in $n$, in the number of openings and, where it shows, in the number of spends, so their views have one distribution.

Each side pays for Bad and for a break. Without joins and the trapdoor only collisions count as breaks, and $2\binom{Q}{2}\le Q^2$ gives the second bound. ∎

The base ledger's counterpart of Lemma H5 is its Lemma 7. With items and lifts that lemma holds outside Bad and breaks, with two changes. The statements that the attacker "proves" are those for which it gives a witness, and a version need not keep its release's anchor, since anyone may lift it. It does keep $e$, which the items fix.

### I.4 Policies

The same arguments add threshold accounts to the base ledger, which has one signing key per account and no merging. Let its account key hash a *policy*, as $`\mathrm{avk}=H_{\mathrm{pol}}(\mathrm{thr},\mathrm{kr},H_{\mathrm{hv}}(\mathrm{vr}))`$, and replace the signature check S3 by mode Qu. Keep the ranges of groups that a device signs, and D2. The signature statement may list $`A_{j-1}`$ without reading it. A device computes $\mathrm{avk}$ from its request. Rosters are named, and their calls and those of Qu join the list $\mathcal{D}$ that is searched for a break.

As in the recursive ledger, a seat is *lost* if its keys did not come from an uncorrupted device, or the attacker has taken its $r$. An account is *safe* if fewer than $\max(1,\mathrm{thr})$ of its seats are lost.

For privacy we also fix how keys are derived. In place of $\mathrm{tk}$, a leaf holds an *upgrade word* $\mathrm{uw}$, a field reserved for a later change of signature scheme. The view root and the honest $r$ and $\mathrm{uw}$ are values of $`H_{\mathrm{key}}`$ under members' seeds, at distinct points made of numbers. Each upgrade word goes with one $r$ of the same seed. Policies may share a view root or such pairs. No hash reads $r$, and only leaves read upgrade words. Moves show these words as in Section I.1, whose rule on $z$ and test of fit apply, and Name is unpaired.

**Proposition C (threshold accounts in the base ledger).** With these changes:

- (a) Theorem 3(a), on spend authority, becomes: forgery aside, $\max(1,\mathrm{thr})$ distinct seats are lost or ran on $\mathrm{tx}$, with $j$ in their range. Theorem 3(b) to (f) stand. So do Corollary 1 and, for whole ranges, Corollary 2, for safe accounts and with some member's run.
- (b) With keys so derived, Theorem 6 holds in the form of Theorem A.
- (c) If also no seat is malicious, Corollary 3 stands as long as no $(\mathrm{hk},z,\mathrm{req})$ repeats. So does Theorem 7, its form for a fixed hash, if each policy has its own view root and the PRF assumption on that key includes the tag $\mathrm{hv}$.

*Proof.* (a) For Qu, the recursive ledger's Lemma 11(a) reads only one group, and gives that many seats with a signature. A seat among them that is not lost signed the message, which fixes $\mathrm{tx}$ and a range that holds $j$. By D1 it ran for this $\mathrm{avk}$. The other parts use only D1 and D2, and a spend from a safe account has a run.

(b) Ranges are whole in plans. A leaf opens only once its $r$ has been sent, and no move shows $\mathrm{hk}$ without $\mathrm{vr}$. So Lemmas H1 to H4 and the proof of Theorem A stand.

(c) Follow the proof of Theorem B with the base ledger's Lemma 7 in place of Lemma H5, so without breaks. In Theorem 7, each $r$ and upgrade word is an output of the PRF under a seed. These words decide the seats and Name's bit, which every hybrid computes alike for both sides. Beyond that, they and $`H_{\mathrm{hv}}(\mathrm{vr})`$ reach only $\mathrm{ak}$, which is constant among the calls under each $\mathrm{nk}$, and which the descriptors ignore once the function under $\gamma$ is replaced. ∎

Theorem 7 needs the separate view roots. Its assumptions allow an $`H_{\mathrm{ak}}`$ that ignores $\mathrm{avk}$, and two policies with one view root would then have the same addresses. Even for a random oracle, one chosen $z$ on a request without inputs repeats all pads across two such policies, so the two plans must count as one. In the recursive ledger honest rosters do not share a view root, since parts hash the threshold and the leaves. With malicious seats two rosters can, if each one's malicious seat writes the other's honest part.

## II. Encrypted memos

Now wallets find their notes by trial decryption, so a verdict can depend on any ciphertext that the attacker puts on a chain. We first recall the recursive ledger's memo. In this Part each use of $H$ and each mask $\Pi_i$ has a tag of its own.

The KEM has algorithms Gen, Enc and Dec. A ciphertext is *valid* under a key if it re-encrypts, and otherwise Dec answers by a PRF. A word $\mathrm{par}$ names the *memo version*. For each memo version, the view root gives an incoming viewing key $\mathrm{ik}$, an outgoing viewing key $\mathrm{ovk}$ and a key $\mathrm{xk}$ for change, and $\mathrm{ik}$ gives eight KEM key pairs.

An address index $k$ has 120 free bits, the memo version, and a bit that marks the *inner* addresses at which an account pays itself. For an address that is not inner, a hash of $\mathrm{ik}$ and $k$ picks its KEM key $\mathrm{ke}$ among the eight. A payer is given the address's *string* $(k,\mathrm{pk},\mathrm{at},\mathrm{ke})$, where $\mathrm{at}=H(\mathrm{ik},k,\mathrm{pk})$. It computes $\mathrm{hr}=H(H(\mathrm{ke}),\mathrm{pk},\mathrm{at})$ and the fingerprint $\mathrm{fp}=H(\mathrm{par},k,\mathrm{pk},\mathrm{hr})$. For an *own* payee, which is the paying account itself, the plan's seeded words give the inner index, $\mathrm{at}$ and a fresh KEM key, so $\mathrm{ik}$ does not decrypt that payment.

The payer takes a seeded word $\xi$, and makes the note's blind from it: $\mathrm{sd}=H(\xi,\mathrm{fp},v,H(\mathrm{text}),\mathrm{hr})$ and $\mathrm{rcm}=H(\mathrm{sd},\psi)$. It runs Enc on $\mathrm{ke}$, with randomness derived from $\mathrm{ovk}$, to get a ciphertext $\mathrm{ct}$ and a shared secret $\mathrm{ss}$. Put $\mathrm{hc}=H(\mathrm{ct})$ and $\mu=H(\mathrm{ss},H(\mathrm{ke}),\mathrm{hc})$, and let $\mathrm{pl}$ be the position of the output's pair. The payee's *entry* is $\mathrm{ct}$ and six masked fields.

| Field | Contents | Mask | Read by |
|-|-|-|-|
| $e_1$ | $k,\mathrm{pl}$ | $\Pi_1(\mu)$ | payee |
| $e_2$ | $\mathrm{pk}$ | $\Pi_2(\mu,\mathrm{cm})$ | payee |
| $e_3$ | $\xi$ | $\Pi_3(\mu,\mathrm{cm})$ | payee |
| $e_4$ | $v,k,\mathrm{pl},\mathrm{text}$ | $\Pi_4(\xi,\mathrm{hc})$ | payee |
| $e_5$ | $\mu$ | $\Pi_5(\mathrm{ovk},\mathrm{hc})$ | payer |
| $e_6$ | $\mathrm{hr}$ | $\Pi_6(\mathrm{ovk},\mathrm{hc},\mathrm{cm})$ | payer |

The memo is $\mathrm{par}$, a *change field* and $c$ entries sorted by $\mathrm{hc}$. Spare entries are *fillers*, made of seeded words and a ciphertext to a fresh key. The change field is masked by $`\Pi_7(\mathrm{xk},A_{c-1})`$. It describes the change and the *return note*, the output by which the payer keeps the rest of its inputs. That note's blind is also $H(\mathrm{sd},\psi)$, with $\mathrm{sd}$ a hash of $\mathrm{xk}$, its inner index and its value. A plan fills its spare positions with *void* outputs, which have $\mathrm{pk}=v=0$ and no entry.

A wallet's *Scan* reads every mined memo. *In* tries each entry under each of the eight keys, and unmasks $e_1$ to $e_4$ in turn. It lists the note if $\mathrm{ct}$ is valid, $k$ is not inner and picks this key, $\mathrm{pk}$ is that of $k$, and the note gives the commitment at position $\mathrm{pl}$. *Out* starts from $e_5$ and $e_6$ instead, and lists notes at the account's inner addresses. Scan also tries the change field, on $`\mathrm{cm}_{*}`$ and on every pair, and tests whether each mint is its own.

We can now see why the attack at the top of this page fails. The attacker can copy Alice's entry, but as in Lemma H5 it cannot bring Alice's commitment along. Beside another commitment, Bob's wallet evaluates $\Pi_2$ at a new point, $\mathrm{pk}$ unmasks to noise, and the entry is dropped like any other.

The proof follows that thought. Game 1 (Section II.3) answers by a rule that never decrypts a ciphertext whose contents we want to hide. Games 2 to 5 (Section II.4) can then replace the hashes under secret keys by random functions, and those ciphertexts by fillers. What remains is a game that does not depend on the side (Section II.2).

### II.1 The game

We treat two cases at once. In the *oracle case*, $H$ is a random oracle. In the *fixed-hash case* it is a fixed function. The game has no proof system: a program $\mathcal{B}$ plays the attacker, and itself declares which chains pass. Section II.5 takes $\mathcal{B}$ to be an attacker together with the proof box, and Part III takes it to be an attacker with simulated real proofs.

**Assumptions.** All seats of all rosters are enrolled, and so belong to distinct honest devices. Devices and readers learn each row once it is added, and each row has one memo version.

Each memo version has one $\mathrm{par}$. It fixes the KEM of each $\mathrm{ik}$ and memo, whose Gen also gives the keys of own payees and fillers. It also fixes the lengths of keys, ciphertexts, texts and masks. Scan uses the keys of the memo's version. The KEM's randomness consists of whole words, and its space of shared secrets and the range of its PRF are the set of all words. Each key pair has a separate secret for that PRF, which nothing else reads. Keys from Gen pass the KEM's test of well-formedness, and Enc answers on every well-formed key. The KEM uses none of our tags.

One more hypothesis concerns payees' keys. A crafted key might give the same ciphertext and shared secret on any randomness. Two payments to it would then repeat $e_5$ if they came from one payer, and so link them. We assume one of the following.

- (i) Every exposed string (defined below) holds a key that the Gen of its memo version can output, in every run and whatever answers $\mathcal{B}$ is given. Devices do not test this.
- (ii) The mask $\Pi_5$ also reads $`A_{c-1}`$, and entries with equal $\mathrm{hc}$ keep the payees' order. This is a variant of the memo above, with the same lengths, so for that memo as it stands we assume (i).

The proof uses (i) only to apply the bound $\delta_3$ on spread, below, to exposed keys (the flag A5 of Section II.3). These are well-formed, by Plan's test or as outputs of Gen, so (i) also counts as met if $\delta_3$ holds for every well-formed key. [The specification](../systems/recursive-design-specification.md#memo-simulation) shows this for ML-KEM-1024 with $\delta_3=2^{-255}$, if the PRF that draws the noise is a random function independent of the matrix, outside an event of probability $2^{-366}$ over that function.

**Names.** Rows and rosters are common to both sides. Rosters are one account if they agree in type, label and devices and, if shared, in $\mathrm{lz}$ and $\mathrm{thr}$. A *keyring* is an account. If In also tests the memo version of $k$, as it does in [the specification](../systems/recursive-design-specification.md), a keyring is instead an account with one memo version. Some keyrings, fixed at the start, are *viewed*: each of their $\mathrm{ik}$ is shown with its row. Other keyrings are *hidden*, as are the KEM keys made from their $\mathrm{ik}$ or from seeded words.

On each side, an address is either *issued*, and named by its Address move, or inner, and named by its plan. An account has one default address per memo version, and a viewed keyring's issued address is named by its $k$. No move takes a written index. A note is an output of a plan, named by role, or a plan's change at a fee of at most $w$, or it is written out by $\mathcal{B}$. A name that denotes nothing is refused.

**Moves.** $\mathcal{B}$ sends pairs of moves of one kind. The chains that it passes must meet N1 and the size limits, with each version in a block of epoch $e$ or $e+1$. In them, $\mathrm{tx}$ and mints are computed by $H$, and anchors by any rule that $\mathcal{B}$ runs. In the game $`\mathcal{G}_b`$ the hosts of side $b$ answer, and they also make the devices' tests on numbers and formats.

- **Address** issues an index, hashed from $\mathrm{ik}$ and a secret fresh word (or none, for the default), or names an issued one. It shows $k$ if the keyring is viewed, and the string if a bit common to both sides says so. A fresh viewed $k$ is drawn after the stops below are tested, and names the address on both sides.
- **Plan** has a fresh $z$. A payee is the account itself, an issued address, or a written string, which is tested for its key, memo version and inner bit. A string that Address showed, or that of a seen viewed address, means that address. Other strings, and the issued addresses of viewed keyrings, are *exposed*, and a plan that passes tells their notes in order. All other entries, fillers included, are *closed*. Their ciphertexts count as closed only in memos of the same memo version.
- **Open**, **List** and **Release** are the base ledger's, except for V1, V7 and V8. For these, hosts test only that the chain has at least $\ell$ blocks, that $\mathrm{cm}$ is a leaf below $\ell$, whose first occurrence gives the birth, that each $`\mathrm{nf}_f`$ to be read is outside $`F_f\cup\{0\}`$ and, without caches, that a group has at most $K$ reads.
- **Tell**, a kind of its own, opens a note that has an entry, and also shows $\xi$, $\mathrm{hr}$, $k$ and the text.
- **Credit**$`(X,N)`$, for an address $X$ with index $k_X$ and a note $N$, says whether Accept passes and Scan lists $(k_X,N)$.

An address is *seen* once its string is shown or a note planned to it is told.

A fixed hash cannot be programmed, so that case also needs *early openings*. Each $\mathrm{rcm}$ is first shown in the *window* of Open and Tell moves right after its plan, or never. A note is told at its first opening, or never.

**Terms.** The terms are an address's $`\mathrm{pk}_X`$; a plan's $A_j$, $\psi$ and $\mathrm{cm}$, and its $`\mathrm{cm}_{*}`$ at each fee; and the nullifiers, named by $(X,\mathrm{rcm},\psi,f)$. A note and its $\mathrm{cm}$ are *open* if the note was written or opened, and a change opens at all fees at once. Other terms are *handles* once shown, and *secret* until then. A *version of* a plan $P$ is one with the $\mathrm{tx}$ first shown for that pair of plans. On each side it stands for the terms of that side's plan, at its $e$ and fee. Other versions are *foreign*.

**The rule $\mathcal{R}$** gives verdicts for both sides. A word that Address, Open or Tell has shown is the value of both paired names. Until then it is *new*, and a name equals only itself.

- An open note is a leaf if the value of its commitment is among the leaves. Any other note is a leaf if the chain has a version of its plan (for a change, at that fee). The first such leaf gives the birth.
- A note is spent if the chain has a version of a plan with an input of that $(X,\mathrm{rcm},\psi)$.
- Scan lists $(k_X,N)$ in just two cases. In the first, a plan with a version on the chain pays $N$ to $X$, by name or by words, with a closed entry, or as its return note, or as its change at that version's fee. In the second, $X$ is seen and issued, $N$ is open, and Read lists it.
- *Read* runs at each Credit on a seen issued $X$. It takes as given the $\mathrm{pk}$, $\mathrm{at}$ and key of the partner of $X$ on side $b$. It runs In on each whole entry whose ciphertext is not a released closed one, under the key that $k_X$ picks in that memo version, and goes on only if it reads $k_X$.
- Plan is judged on numbers, formats and memo versions, and on whether its inputs have distinct commitments and the $\mathrm{pk}$ of their addresses, which must be the payer's.
- Release needs at least $\ell$ blocks, $e\le\bar{e}$, a fee within the cap, the mode's conditions on numbers and the row's steps. Its inputs must pass Accept and be leaves below $\ell$.
- Seats, and refusals on equal $\mathrm{vk}$, are read from the $r$, which both sides share. So key ties need no term in the bound.

**Stops** are tested before a move is answered. The moves end, and $\mathcal{B}$ gives its output, unless the two sides' verdicts agree and the following hold.

- (S1) Plans agree in $n$, the five public fields and their exposed payees.
- (S2) Releases agree in plan, chain, $\ell$ and fee. Ages are bounded as in Theorem B, and a plan is released in two epochs only if its partner has as many spends.
- (S3) Lists agree in $f$. No nullifier shows twice, even within one version, except by one action.
- (S4) Openings name outputs of paired plans, or their changes at one fee, with one value and one told text.
- (S5) Each $\mathrm{pk}$, $\mathrm{rcm}$ and $k$ shown is new on both sides or the same word on both. Written words and viewed default indices are not new.
- (S6) An index shows on both sides or on neither. Shown indices agree in memo version, inner bit and viewed keyring. Seen addresses agree in whether they share an account.

Further stops that depend only on these data change nothing below.

The last clause of S6 is a real loss against Theorem B. Two strings of one account and memo version share their KEM key one time in eight. An attacker can also pay a told address under the key from another string, and a successful Credit then links the two. The game also leaves out hired provers, malicious members, corruption, clones, retries, mints to honest wallets, outgoing viewing keys, and incoming ones that are shown late. The Appendix describes plays that win when one of its finer clauses is dropped.

**Tame chains.** All that we need from a proof system is the conclusion of Lemma H5, in the following form. A chain is *tame* if both of these hold.

- (T1) No foreign version has, as a descriptor, a word of a pair or $`\mathrm{cm}_{*}`$, a handle other than a $\mathrm{pk}$, or the open commitment of a plan's output.
- (T2) A version of $P$ has the signed data of $P$, a fee of at most $w$, and the values of its terms in their positions.

The game $`\mathcal{G}_b`$ *halts*, with no output, when a move names a chain that is not tame. A procedure that we call the *walk* decides this on known words. If it comes to a secret term, it evaluates that one term, and either halts or raises the flag A2 of Section II.3.

**The bound.** Let $G$ bound the honest KEM keys, $n_c$ the ciphertexts of plans and $I$ the indices of one account. The counts $Q$ and $Z$ now also cover all scans, run to the end, the tests of both sides and the walk. All counts must hold whatever answers $\mathcal{B}$ is given.

We use IND-CCA as in [Cramer and Shoup](https://eprint.iacr.org/2001/108), and take correctness, weak robustness, weak anonymity and spread from [Grubbs, Maram and Paterson](https://eprint.iacr.org/2021/708). For correctness and robustness, an invalid ciphertext counts as refused. The other advantages are differences of probabilities, for Dec as it is. Their running time is that of the game, with its scans and the tests of the flags, plus $2Gn_c$ calls of Gen and Enc. If memo versions differ in their KEM, each term is the largest among them, and $G$ adds their bounds.

| Term | What it bounds |
|-|-|
| $\delta_1$ | an honest ciphertext *fails* under its key: it is invalid or gives another $\mathrm{ss}$ (correctness) |
| $\delta_2$ | it is valid under another honest key (WROB-CPA) |
| $\delta_3$ | uniform randomness gives any one ciphertext, for any key pair (spread) |
| $\epsilon_i$ | the shared secret is told from random (IND-CCA) |
| $\epsilon_a$ | a ciphertext shows which of two keys it is for (wANO-CCA) |
| $\epsilon_J$ | the PRF of Dec is told from random |

In the oracle case, put

```math
\Delta=\frac{2QZ+Q^2}{2^{256}}+\frac{ZI}{2^{120}}+G\epsilon_J+Gn_c(\delta_1+G\delta_2+2Z\delta_3+\epsilon_i+\epsilon_a).
```

In the fixed-hash case, let $\epsilon$ be the advantage against $H$ as a PRF under each of the 27 kinds of key that Section II.4 replaces, which [the supplement's table of keys](../systems/recursive-pruned-ledger-privacy.md#the-theorem) lists. Let $\epsilon'$ bound finding a preimage of a uniform word, and $\epsilon_c$ finding a break. Here $Z$ also bounds the sum, over those kinds, of the most keys of that kind in any game. Each key is a node, so 27 times the nodes will do, and $Q\ge Z$ leaves out the attacker's own hashing. All three advantages are taken at the running time above, except the $\epsilon$ beside $\delta_2$. That one is multiplied by $G^2n_c$, but its reduction does not run $\mathcal{B}$. Given $\mathrm{par}$, it makes two calls of Gen, one of Enc and one test of validity. Put

```math
\Delta=Z\Bigl(3\epsilon+\epsilon'+\frac{5Q}{2^{256}}\Bigr)+2\epsilon_c+\frac{ZI}{2^{119}}+G\epsilon_J+Gn_c\bigl(\delta_1+G(\delta_2+\epsilon)+2Z\delta_3+\epsilon_i+\epsilon_a\bigr).
```

**Theorem D (encrypted memos).** Take the assumptions above, with (i) or (ii), and with early openings in the fixed-hash case. Let $\mathsf{S}$ be the game of Section II.2, which has no side. For each side $b$ and each output $\beta$ of $\mathcal{B}$,

```math
\Pr[\mathcal{G}_b\to\beta]\le\Pr[\mathsf{S}\to\beta]+\Delta.
```

The reductions run $\mathcal{B}$ once, and test their flags at moves.

The bound is one-sided because $`\mathcal{G}_b`$ may halt, and the theorem says nothing about how often it does. That is left to the proof system. With the box, the advantage between the sides is at most $2\Delta$ (Corollary D1).

The factor $Gn_c$ comes from a plain hybrid over keys and ciphertexts, and $G$ also counts the fresh keys of fillers and own payees. At $G=n_c=2^{40}$, the counts that [the recursive ledger](../systems/recursive-pruned-ledger.md) takes, $2\Delta$ says nothing unless $\epsilon_i+\epsilon_a$ is below $2^{-81}$, at a running time that includes $2^{81}$ calls of Gen and Enc. [Appendix D of the standard-parts design](../systems/standard-parts-design.md#the-bound-at-the-scale-of-a-chain) shows how soon such a factor uses up the known quantum bounds for the KEM's transform.

### II.2 The common game

The game $\mathsf{S}$ makes up every word that $\mathcal{B}$ sees, using only what the two sides agree on. It answers and stops by $\mathcal{R}$, on any chain. Its *new* words are uniform, each $r$ and each viewed $\mathrm{ik}$ among them. To *program* is to fix $H$ at a point that no public call (Section II.3) has queried. With early openings nothing is programmed.

A *class* is a pair of keyrings with paired, seen, issued addresses. For each class, $\mathsf{S}$ holds eight key pairs per memo version. For each seen address and memo version it holds the choice of key and $\mathrm{at}$. These come from $\mathrm{ik}$ if the keyring is viewed, and are otherwise drawn when needed. Under hidden keys, Read skips the test of validity.

- To **See** an address for the first time, $\mathsf{S}$ takes a new $k$, unless the address is viewed and issued, and a new $\mathrm{pk}$, unless that was shown. An inner address also gets a new $\mathrm{at}$ and key. Then $\mathrm{hr}$ is computed by $H$.
- **Address** computes a viewed $k$ by $H$, on a new word or none. It Sees the address if the string is shown.
- The first **Open** or **Tell** of a note takes a new $\mathrm{pk}$ unless that is known. A note opened before keeps its $\psi$, and a change has $`A_{c-1}`$. Otherwise $\psi$ is new before a release, and after one it is that of a uniform *free position*, one neither opened nor shown as a spend.
- Open then takes a new $\mathrm{rcm}$, while Tell Sees an honest payee and takes a new $\xi$. Along the chain of hashes $\xi,\mathrm{sd},\mathrm{rcm},\kappa,\mathrm{cm}$, each value that was shown before is programmed, and each other is computed. After a release, Tell picks a uniform closed entry not yet told, and programs $\Pi_4(\xi,\mathrm{hc})$ to fit its $e_4$.
- The first **Release** of a plan puts its opened outputs at uniform distinct positions. The other pairs, the $A_j$ not yet shown, $\mathrm{ot}$ and the change field are new. The word $`\mathrm{cm}_{*}`$ is computed if it is open, and is otherwise new for each fee.
- An exposed entry is encapsulated with new randomness, and has $\mu$ and $e_1,\ldots,e_4$ computed by $H$. Its $e_6$ is new, and $\mu\oplus e_5$ is new for each plan and $\mathrm{hc}$. A closed entry has a ciphertext to a fresh key and new words, except that $e_4$ is computed if the note was told. Entries are sorted, with ties among closed ones broken at random.
- A release in a second epoch picks a uniform set of free positions, one per spend. Each of them has one word for each epoch $f$, which stands for $`\mathrm{nf}_f`$ and is new unless an earlier release showed it. A release in epoch $e$ shows those for $e$ and $e+1$. **List** shows a new word, and a repeated move repeats its answer.

### II.3 Flags and lemmas

The first step of the proof is to show that $\mathcal{R}$ gives the true verdicts unless one of a few accidents happens. We raise a *flag* for each, and Section II.4 bounds their probabilities.

The *public* calls are those of validators, $\mathcal{R}$ and Read, those that $\mathsf{S}$ makes or programs, each $\mathrm{hc}$ and, in the oracle case, those of $\mathcal{B}$. A *trial* is one run of In, Out, the change field's test or the mint test, in Scan or Read, at a Credit for $(X,N)$. It stops if it meets an index other than $k_X$.

*Game 1* is $`\mathcal{G}_b`$ with its answers given by $\mathcal{R}$, and it ends at a flag. It evaluates a plan's $A_j$, $\psi$, $\mathrm{cm}$ and memo with the plan, and other terms when a true test or answer would. In the fixed-hash case, tests of commitments, memo and $`\mathrm{cm}_{*}`$ wait for the end of the window. At each move it first tests A1 to A5, on all data so far and the terms that the move evaluates, before any is shown. Then comes the walk, and then the trials.

The A flags are ties and lucky guesses, and we carry them to the last game.

- **A1.** Two of the $z$, of the fresh words, of the order words, of a plan's shown $\mathrm{rcm}$ or of the indices of an account's distinct addresses agree. Or a term that is not open equals another term or 0 (or all ones, where epoch trees use that word as their upper sentinel, as in Part III).
- **A2.** A secret term stands in a move or a named chain.
- **A3.** A public call outputs a term that is not open.
- **A4.** There is a break among the public calls other than masks, each taken at its whole word.
- **A5.** Before its first release, a closed ciphertext, or under (i) an exposed one, already stands in an entry that Scan or Read parses, or in another entry of a plan.
- **A6.** In reads $`(k_X,\mathrm{pk}_X)`$ from a closed ciphertext anywhere but at its entry in a version of its plan, or from another ciphertext while $X$ is issued and unseen.

The B flags are mostly failures of the KEM and trials that pass by luck, and we pay for them early.

- **B0.** Two keys have one leaf.
- **B1.** A closed ciphertext fails under its key, or is valid under another honest key of its memo version.
- **B2.** A trial lists $(k_X,N)$ through (o) Out, at a point of $\Pi_6$ that no plan has used, (g) a plan's change field, on a pair without its return note's nonce, or (m) a mint. Or (f) a change field reads $k_X$ at a point of $\Pi_7$ that no plan has used. Or (v) In, without its test of validity, reads $`(k_X,\mathrm{pk}_X)`$ under a hidden key from an invalid ciphertext that is not closed.

From game 1 on, $\mathcal{R}$ takes "the same word" to mean shown together before, or else equal and written, 0 or a viewed default. It matches a written $\mathrm{pk}$, string or pair $(\mathrm{rcm},\psi)$ to its first showing. Without A1 and A2 this changes nothing, since a hidden or inner $k$ is shown with its $\mathrm{pk}$.

The first lemma says that the stops keep the two sides in step. The second says that no mask is used twice by accident.

**Lemma M1 (matching).** Match words to names as $\mathcal{R}$ now does, so that a name's word counts as shown only under that name or its partner. Then before a stop, whether or not a flag was raised, the two sides' addresses with a shown $\mathrm{pk}$ pair one to one, and so do their opened notes, told notes and seen addresses. Classes pair keyrings one to one, and viewed keyrings with themselves. The $k$ of a hidden or inner address, and the $\mathrm{pk}$ of a viewed issued one, are shown exactly if the address is seen.

*Proof.* S5 pairs the $\mathrm{pk}$ and $\mathrm{rcm}$, and Tell pairs only with Tell. Only strings and Tell show such a $k$, and they show $\mathrm{pk}$ with it. Notes planned to viewed issued addresses are told at once, and there one $k$ is one name. A first opening outside Plan meets no exposed note, so a written $\mathrm{pk}$ there is matched to a string that both sides showed together, or it is a void output's, and is 0 on both sides. S6 gives the classes. ∎

**Lemma M2 (points).** Before any flag or halt:

- (a) Plans, addresses and Read use each point under $\mathrm{hk}$, $\mathrm{ovk}$, $\mathrm{xk}$ or a hidden $\mathrm{ik}$, and each point of a $\beta$ or $\mathrm{nk}$, for only one name. The exception is that under (ii), exposed entries of one plan with one ciphertext share $\Pi_5$.
- (b) The commitment of an output of $P$ is a $`\mathrm{tg}_0`$, and the $`A_{c-1}`$ of $P$ is a last descriptor, only in versions of $P$ and in its own position.

*Proof.* (a) The $z$, indices, nonces, descriptors and fresh words differ by A1. So commitments differ by A1, A3 and A4, and the $\mathrm{hc}$ by A5 and A4. Under (ii), $`A_{c-1}`$ separates the plans. (b) T1 and A2 exclude foreign versions. By T2, the other positions in versions of plans hold other terms, which differ as in (a). ∎

The next lemma is the heart of this step. It follows every way in which Scan could list a note.

**Lemma M3 (trials).** Before any flag or halt, Scan lists $(k_X,N)$ exactly when $\mathcal{R}$ says so.

*Proof.* Take the trials of the account of $X$ on a version $Y$.

- *In, on a closed ciphertext.* By A5 the ciphertext has been released. By B1 other keys refuse it, and its own gives its $\mu$. At its entry in a version of its plan the masks invert, by T2. If the payee is an issued address, its account holds that key, the note is listed, and by A1 it is listed under $k_X$ exactly if the payee is $X$. Own payees and fillers have keys that In does not try. A listing anywhere else is A6.
- *In, on another ciphertext.* In refuses if $X$ is inner or the keyring is another. If $X$ is unseen, a listing is A6. Otherwise the trial is one of Read's, and by A3 its commitment is open.
- *Out.* At a payee's entry in a version of the account's own plan the masks invert, and the inner indices are exactly those of own payees. Suppose that another entry meets a point of $\Pi_6$ that a plan has used. By Lemma M2(b), $Y$ is then a version of an own plan, and the entry is a filler with a payee's $\mathrm{hc}$, which A5 and A4 exclude. So a listing there is (o).
- *The change field.* In a version of an own plan it gives the return note, and the change at the fee of $Y$. Other pairs have another $`\mathrm{tg}_1`$ by A1, so a listing there is (g). In any other version a listing is (f), by Lemma M2(b).
- *Mints.* A listing is (m).

A listed note that equals $N$ has the same commitment, so by A1 and A3 it equals $N$ by name or by words. ∎

Write $p_j$ for the probability that game $j$ outputs $\beta$ or raises a flag.

**Lemma M4 (verdicts).** Before any flag or halt, all true verdicts are those of $\mathcal{R}$. Hence $`\Pr[\mathcal{G}_b\to\beta]\le p_1`$.

*Proof.* Equal names have equal values, and words are tested alike by the rule and the code. By A1 to A3, a term that is not open differs from everything else. By our assumptions, honest keys, lengths and entries pass the device's memo check D5.

A term that is not open is no mint's leaf, by A3. Unless it is a $\mathrm{pk}$, it stands in no foreign version, by T1 and A2. In versions of plans it stands only under its own name, by T2, A1 and A3. So the rule gives the verdict of Accept and the births. A recorded $`\mathrm{nf}_f`$ makes its note spent, so the reads exist once Accept passes, and by S2 no group exceeds $K$ reads in any order of the actions. Lemma M3 gives the verdicts of Scan. ∎

### II.4 Hops

Game 1 still computes every word from the secrets of one side. We now turn those words into random ones, working down from the seeds. The payer's keys go first, since they give the randomness of Enc and open the payees' entries through $e_5$. Then the KEM's own games apply. They decrypt anything but their challenge, and that is enough, because $\mathcal{R}$ never decrypts a released closed ciphertext. The keys that the ciphertexts were protecting go last.

To *replace* a key is to answer the calls made under its name by a random function of its own. The keys and their calls are those in the supplement's table of keys, and we name them as we go. In the fixed-hash case each replacement is one PRF hop. It is valid if the key is by then uniform and nothing else reads it, not even a flag.

In the oracle case we replace many keys at once. When a $\xi$, $\mathrm{sd}$, $\mathrm{rcm}$ or $\kappa$ becomes known, we program its function's entries into $H$, which answers from then on. The games agree until the event *Hit*: at some time before it is known, a replaced key is written in a move, or stands in the key's position in a call that is not made under its name. After the replacement nothing reads an unknown key, so each key causes Hit with probability at most $Q/2^{256}$. In game 5, Hit is a flag.

**Game 2** replaces the long-term keys, each before those that it derives. A device's seed keys two children, $s_1$ and $s_2$. The first keys the parts, the MAC's key and the account secret $\mathrm{sk}$, and the second keys $\mathrm{ask}$. Then $\mathrm{sk}$ keys $r$ and a single account's view root, while the first part keys a shared one. The view root keys $\beta$, $\mathrm{nk}$ and $`H_{\mathrm{hv}}(\mathrm{vr})`$, as well as $\mathrm{hk}$, $\mathrm{ovk}$, $\mathrm{xk}$ and $\mathrm{ik}$. We replace these last four in all their calls, leaving out a viewed $\mathrm{ik}$. Finally we replace the $\mathrm{sd}$ of each return note, which is an output under $\mathrm{xk}$ and is never shown.

Without B0 a part's input fixes its roster, and a roster's devices differ, so a first part is a fresh output that stands nowhere else. By Lemma M2(a), the outputs that plans and addresses use are now independent and uniform, one for each name. We call such a word a *sample*.

**Game 3** stops decrypting closed ciphertexts. With each hidden key it draws $n_c$ ciphertexts in advance, to be used in turn as that key's closed ones, and it widens A5 to those not yet used. It reads a released closed ciphertext by looking it up. It drops the B flags, and with them the trials of Out, change fields and mints, and the test of validity under hidden keys. The answers agree until a B flag, since Read changes only at (v). So $p_2\le p_3+\Pr[B]$, and we bound the B flags in game 2.

- B0 needs a collision or two equal $\mathrm{ask}$.
- B1 is an event on independent randomness, for a key, one of its $n_c$ ciphertexts and a second key of that memo version. This costs $Gn_c(\delta_1+G\delta_2)$. A viewed second key is hashed from a known $\mathrm{ik}$, which in the fixed-hash case adds $\epsilon$ to $\delta_2$. In the oracle case its randomness is uniform unless its points were queried before $\mathrm{ik}$ was drawn, which costs $Q/2^{256}$ for that $\mathrm{ik}$.
- For B2, only (v) reads the PRF of Dec under hidden keys, so we make that random, at a cost of $G\epsilon_J$. Now single out one trial, and end the game there. Run no test of B0, and no other trial except those of Read on valid ciphertexts. Game 2 answers by names, so dropping a test only lets it run on. The chosen trial then starts from a word that nothing has read.

From that word we can make the tested value uniform. In (o), $\mathrm{hr}$ unmasks to a uniform word, and replacing it and then $\mathrm{sd}$ makes $\mathrm{rcm}$ uniform. In (g) and (m), $\mathrm{rcm}$ is an unread value under $\mathrm{sd}$ or $\mathrm{xk}$. In (v) we replace $\mathrm{ss}$ and then $\mu$, and $\mathrm{pk}$ unmasks to a uniform word. Each of these trials passes with probability $2^{-256}$. In (f) the index is uniform, and equals $k_X$ with probability at most $2^{-120}$.

With those trials gone, only plans read the masks $\Pi_5$, $\Pi_6$ and $\Pi_7$, each at points of its own. So the change fields, every $e_6$, a closed entry's $e_5$ and an exposed entry's $\mu\oplus e_5$ are samples.

**Game 4** goes through the $Gn_c$ drawn ciphertexts. For each, it makes $\mathrm{ss}$ uniform, by IND-CCA, and then draws the ciphertext under a fresh key, which is the second key of the wANO-CCA game. The reduction makes all other keys itself. It needs Dec only for Read and A6, and neither calls it on a released closed ciphertext of the key's memo version. A drawn ciphertext that is not yet released raises A5 first. The cost is $Gn_c(\epsilon_i+\epsilon_a)$.

**Game 5**, which we call $`\mathsf{L}_b`$, replaces the remaining keys in this order.

1. Each closed $\mathrm{ss}$, which keys $\mu$, and then $\mu$, which keys $\Pi_1$ to $\Pi_3$. Now a closed entry's $e_1$, $e_2$ and $e_3$ are samples. The test for A6 reads $\Pi_1$, as $e_1\oplus(k,\mathrm{pl})$, and $\Pi_2$.
2. The keys $\eta'$ and $\eta$, which lead to $\mathrm{ot}$, and a wide plan's $\vartheta$. Then $\mathrm{nk}$ and its children $`H_{\mathrm{nk}}(\mathrm{nk})`$ and $\mathrm{mk}$, which key $\mathrm{pk}$ and the nullifiers. Then $\zeta$, $\gamma$ and the hash $\mathrm{rk}$ of a group's keys, which lead to its descriptor, and each pad's $s$. Each of these is a sample, or an output of a function just replaced. Now $\mathrm{ot}$, $\mathrm{pk}$, the nullifiers, the descriptors and the pads are samples, whatever their other arguments.
3. Each $\xi$, which keys $\Pi_4$ and $\mathrm{sd}$, and then the payees' $\mathrm{sd}$, which key $\mathrm{rcm}$.
4. Each $\mathrm{rcm}$, which keys $\kappa$, and then $\kappa$, which keys $\mathrm{cm}$. A blind is also an argument of $\mathrm{mk}$, so we first change to looking $\mathrm{mk}$ up by name. Without A1 and A2, this errs only if a secret $\mathrm{rcm}$ is written. In the oracle case that is Hit, and in the fixed-hash case it costs $Z(\epsilon+Q/2^{256})$, as in Theorem 7.

The fixed-hash case must skip a told $\xi$ with its $\mathrm{sd}$, and an opened $\mathrm{rcm}$ with its $\kappa$. This is where we use early openings. By now the pads, $`A_{c-1}`$ and a plan's randomness no longer read these keys, so we can evaluate the commitments and the memo after the window. Every call under such a key then comes at the note's opening or after the window, when the reduction knows whether to skip it.

Throughout, the flags and the walk read terms, indices, masks and known words, and never a key. We make a few last changes, which matter only after a flag. Orders are uniform, and ties among closed entries are broken at random. Samples go by their names as first used, and those of $\Pi_5$ by plan and $\mathrm{hc}$. At a point that was already queried, the answer of $H$ takes the place of a sample not yet shown.

Flags and halts apart, side $b$ now survives only in the names of the samples, and in choices that nobody has seen.

**Lemma M5 (last step).** With flags and halts ignored, $`\mathsf{L}_b`$ and $\mathsf{S}$ give $\mathcal{B}$ the same distribution of views.

*Proof.* Let $\sigma$ be the state of $\mathsf{S}$, which Lemma M1 lets us read in $`\mathsf{L}_b`$ too. We show by induction on the moves that, given $\sigma$, the following hold independently.

- (I1) The samples and keys outside $\sigma$ are fresh.
- (I2) A released plan's order is uniform among those that put its opened outputs, and after a second epoch its spends, at the positions shown.
- (I3) Its closed payees that are not yet told sit on the untold closed entries by a uniform injection.

The rule $\mathcal{R}$ reads only $\sigma$, so verdicts and stops agree. Programming a sample that nothing has read is lazy sampling. It remains to compare the answers.

- *Address and See.* If the move shows a string or tells a note, then by S5 and Lemma M1 its two addresses are partners already, or neither is seen. An unseen address's $k$, $\mathrm{at}$, choice of key and $\mathrm{hr}$ have met only masks and replaced functions. Its keyring's keys are in $\sigma$ only if the keyring has a class, and by S6 both sides have the same class, memo version and inner bit. A viewed keyring is the same on both sides, and by S5 the word behind its index is fresh on both, absent on both, or an earlier one on both.
- *Plan.* The exposed strings, values and texts agree, and $\xi$ and $\psi$ are fresh samples.
- *Open and Tell.* By Lemma M1, both moves are repeats or neither is, and by S4 opened changes have the same $w$. The $\mathrm{rcm}$ or $\xi$ is fresh, and $\mathrm{pk}$ is fresh or common. The position and the entry are uniform by I2 and I3, which continue to hold. The values programmed are those shown before: $\mathrm{rcm}$, $\mathrm{cm}$, each released $`\mathrm{cm}_{*}`$, and the $\Pi_4$ that $e_4$ fixes.
- *Release.* The sides agree in $n$, $c$, lengths and opened outputs. A free position shows $(\mathrm{cm},\psi)$ or two nullifiers, and by S3 these words are fresh. Closed payees' entries and fillers have one distribution, which gives I3. Exposed entries read only common words and fresh samples. A second epoch changes exactly the spends, which by I2 and S2 are a uniform set of a common size.
- *List* shows a word that is fresh by S3, *Credit* is answered by $\mathcal{R}$, and queries to $H$ meet the same table in both games. ∎

**The flags in $`\mathsf{L}_b`$.** By I1, a secret term is independent of the view. So are the randomness of a ciphertext not yet released and, by Lemma M1, the $k$ of a hidden or inner address and the $\mathrm{pk}$ of a viewed issued one, as long as the address is unseen.

- A1 and A2 need a drawn word to match one of $Q$ words, or an index to match one of $I$. The indices of hidden and inner addresses are samples. A viewed keyring's issued addresses are named by their $k$, so two equal indices there are one address on both sides, and an index of another memo version or inner bit differs from them. A told $\mathrm{rcm}$ is computed rather than drawn, but it is fixed with its plan, and two of them differ in $\psi$, so a tie between them falls under A4.
- For A3 in the oracle case, an answer away from the term's point is fresh or is another sample. In the fixed-hash case we guess the term, which never opens, and plant a preimage challenge there. This costs $Z\epsilon'$.
- A4 costs $Q^2/2^{256}$ in the oracle case, and $\epsilon_c$ in the fixed-hash case.
- A5 compares $(G+1)n_c$ ciphertexts with at most $Z$ that were there before. Each has independent randomness, and a key for which $\delta_3$ holds. (Exposed ciphertexts count only under hypothesis (i), which gives them such keys.) So spread gives at most $2Gn_cZ\delta_3$.
- For A6, a closed ciphertext that is read elsewhere lies outside its plan's versions, by T2 and A5. By Lemma M2(b) it then meets $\Pi_2$ at another commitment, a point that the view has not read, and passes with probability $2^{-256}$. For an unseen $X$ the probability is at most $2^{-120}$ if it is hidden, and $2^{-256}$ if it is viewed.

*Proof of Theorem D.* An output that comes before any flag or halt is also an output of the game without them. So Lemma M4, the hops and Lemma M5 give the theorem, once we add up the costs. The running times cover full scans and the tests of the flags. The KEM terms came from B1, B2, game 4 and A5, and the others are these.

| Source | Oracle case | Fixed-hash case |
|-|-|-|
| Replacing keys | counted below, as Hit | $Z\epsilon+Z(\epsilon+Q/2^{256})$ |
| Hit, B0, B2 and the viewed $\mathrm{ik}$ of B1, in a game 2 that runs on past B flags and A6 | $QZ/2^{256}$ | $\epsilon_c+Z(\epsilon+2Q/2^{256})$ |
| Hit, A1 to A3 and A6, in $`\mathsf{L}_b`$ | $QZ/2^{256}$ | $Z(\epsilon'+2Q/2^{256})$ |
| A4 | $Q^2/2^{256}$ | $\epsilon_c$ |
| Guesses and ties of indices | $ZI/2^{120}$ | $ZI/2^{120}$, half of what $\Delta$ allows |

In the first row, the second term pays for the lookups of $\mathrm{mk}$ and for the second pass over the keys $\mathrm{sd}$, each of which concerns one kind of key. In the oracle case a row charges each node or hash once, with $\mathrm{ss}$ charged to its $\mathrm{hc}$ and fresh words counted as nodes. A trial that is run to the end, as $Z$ counts it, makes at least two hashes, so (f) gives $Z/2$ guesses at an index, and $`\mathsf{L}_b`$ gives $Z\max(I-1,1/2)$ more. ∎

### II.5 The box, and remarks

Theorem D leaves open how often the game halts. With the proof box, halts cost nothing more, because the argument around the ring shows that accepted chains are tame unless a flag is raised.

**Corollary D1 (encrypted memos with the box).** Take the hypotheses of Theorem D, and add the devices, with the perfectly correct signer and the proof box of Section I.1. Then an attacker tells the sides apart with advantage at most $2\Delta$, where $\Delta$ is taken for the attacker together with the box.

*Proof.* Let $\mathcal{B}$ be the attacker together with a box that records releases without checking them. Anchors are the recursive ledger's, and the calls of roots and of the attacker's steps are public.

We add to B0 any wrong verdict of the box or a device on an honest request. By Lemma H4 the box gives none. A device tests numbers and compares values with themselves, except when it tests that the $\mathrm{tk}$ differ, and when D5 matches an output with a payee or the return note. An error there is a break among honest calls or a tie with a drawn word, and the table's row for B0 already pays for it. (In the oracle case, each such point holds a fresh $\xi$, $\mathrm{sd}$ or $\mathrm{ask}$.)

Lemma H5 holds with A1, A3 and A4 in place of Bad and breaks. So a version with a handle copies a release, and by A4 so does a version with a released $\mathrm{tx}$. A foreign version computes all its words in the attacker's steps. If it held the open commitment of a plan's output, then by A4 that output's $\psi$ would be an answer of $H$, which is A3. Hence without A1 to A4, accepted chains are tame on known words, and the walk does nothing.

So versions of plans are releases, $\mathcal{R}$ is the rule of the recursive ledger's game, and that game outputs $\beta$ with probability at most $p_1$. It always outputs a bit. Using the bound for both values of $\beta$ puts each side within $\Delta$ of $\mathsf{S}$. ∎

**Quantum attackers.** In the fixed-hash case, Theorem D and Corollary D1 hold for a quantum $\mathcal{B}$ whose moves, chains and entries for the box are classical. The advantages for PRFs, preimages, breaks and the KEM must then be taken against quantum programs, with classical queries to Dec.

*Proof.* The public calls are read from the classical moves, chains and entries. No other computation of $H$ by $\mathcal{B}$ is public, and nothing is programmed. Lemmas M1 to M4 concern one record of moves, and each hop runs $\mathcal{B}$ once and tests its flags on that record. Only the game calls the replaced functions. So Lemma M5 compares two distributions of answers to classical moves, and the remaining terms bound events on randomness that is independent of the view. These are the steps that [the one-run lift](../../12-quantum-proofs.md) allows. ∎

Against quantum programs the running times matter. If Enc takes one word of randomness, as in ML-KEM, a quantum search for it makes $\epsilon_i$ and $\epsilon_a$ at least of order $T^2/2^{256}$ in the time of $T$ calls of Enc. At $G=n_c=2^{40}$, as in Section II.1, the $2Gn_c$ extra calls alone give $T=2^{81}$, and these two terms then add about $2^{-12}$ or more to $2\Delta$.

The extra calls can be cut to $G+2n_c$, at the price of $3Z\delta_3$ in place of $2Z\delta_3$. Draw each ciphertext with its plan, and do not widen A5, which then concerns only $n_c$ ciphertexts. A reduction in game 4 raises a flag if Scan or Read meets its challenge before that plan. Nothing else reads the challenge until then, so this costs $Z\delta_3$ in each of the $2Gn_c$ hops. With the game's own work counted in $T$, the two terms, at the same order, add about $2^{-46}$ at $T=2^{64}$. They reach 1 near $T=2^{87}$, past the $2^{85}$ of a quantum search for collisions.

The oracle case stays classical, since Hit and programming read the queries of $\mathcal{B}$. The fixed-hash case, for its part, covers only the kinds of key in Section II.4. Host keys expanded from a seed would be a further kind, and so would the full design's deeper levels of seeded words.

**Public memos with a fixed hash.** In the game of Theorem B, with fresh $z$ and early openings, the advantage is at most twice the first two terms of the fixed-hash $\Delta$, as Theorem 14 also says. To see this, delete the memo keys, the trials and exposure from the proof, and let S1 compare the memos too. The rule now reads which rows a device knows, addresses go by account and written index, and by S5 the written $\mathrm{pk}$ of an opened note is the same word on both sides. That of an unopened output reaches only $\kappa$, whose key is replaced. A cache's key $\chi$ may be a chaining value in the computation of $`H_{\mathrm{nf}}(\mathrm{mk},f)`$, as in the design, rather than $\mathrm{mk}$ itself. The nullifiers are still calls under $\mathrm{mk}$, and only the box's checks of honest steps read $\chi$. These belong to B0, as in the proof of Corollary D1, and are dropped before $\mathrm{mk}$ is replaced.

**Seeded blinds in the base ledger.** Part 2, step 6 of the base ledger's supplement makes an output's blind as $\mathrm{rcm}=H(\mathrm{sd},\psi)$, and leaves ciphertexts aside. Let each output's $\mathrm{sd}$ be a seeded word of its own, shown exactly when its $\mathrm{rcm}$ is. It then guards $\mathrm{rcm}$, so the base ledger's Theorem 6 and Lemma 7 stand. So do Proposition 1 and Corollary 3, with one more kind of node and one more recipe.

In Theorem 7, $\mathrm{sd}$ is a thirteenth kind of key, skipped if it is shown. Its turn comes after kinds 9 and 10, when the skip is known, and before kind 11. We flag two equal $\mathrm{rcm}$ in one plan, and pair the $\mathrm{rcm}$ by name. A reduction can test this flag at the plan and stop, so before that turn we pay $\epsilon+Q/2^{256}$ per $\mathrm{sd}$. This payment and the lookups each concern one kind of key, so the bound keeps its form, with $Z$ taken over thirteen kinds. Other ties are harmless, since $\mathrm{mk}$ also reads $\psi$.

## III. Real proofs and liveness

The proof box did two jobs. It hid honest witnesses, and it kept chains tame. Real proofs do the first by being simulatable and the second by being extractable, and the two get in each other's way. To simulate, a reduction plants a constant whose preimage it knows, and a witness extracted afterward may simply hold that preimage.

The one-sided form of Theorem D lets us keep the two apart. We first make the *real* game halt at a chain that is not tame. Nothing is simulated there, so we can extract from the offending version, and find a forged signature or a broken hash. Only then do we simulate. Theorem D does not care how often the later games halt, so we never extract again.

Honest provers can also fail, and a failure that depends on the witness is one more verdict. So privacy needs a part of liveness, and we prove the two together. The results keep their numbers from [the end-to-end argument](../systems/recursive-design-end-to-end.md), whose Lemmas 2 and 3 we use without repeating them. Lemmas 7 to 9 continue that numbering.

**The proof system** is that of the 81 kB variant, as specified in [the proof format](../recursion/self-verifying-proof-format.md). It has sixteen circuits, each with an *id*, a *rank* and some *slots*, which from now on are places for child proofs. A *recursive step* proves that each slot holds a valid child, with an allowed id and no higher rank, and that its own output follows from theirs by the circuit's *application*, one of [sixteen relations](../recursion/self-verifying-proof-relations.md). A *table* is an assignment to a circuit's wires.

Seven circuits matter most here. The circuit `pay` proves a value statement, and for its reads verifies the *history proof*, an *inner proof* from another system. The circuits `null` and `sgx` count signatures, and `rl` adds the last one and completes a version's proof. Then `mg` joins two outputs, `mv` edits a list of versions, and `seal` makes the block proof. Of these, all but `seal` are masked, and have the trapdoor branch: they accept any output from a prover who knows a $\mathrm{td}$ with $\mathsf{F}(\mathrm{td})=\tau$, where $\mathsf{F}$ is a pseudorandom generator from 32 to 64 bytes and $\tau$ is the public constant. So a uniform $\tau$ has a preimage with probability at most $2^{256}/2^{512}=2^{-256}$.

The verifier $V^{\circ}$ never reads a circuit, but takes two evaluations of its matrices as *hints*. A step *folds* all its children's claims about those matrices into one, its *accumulator*, which a *decider* can test directly. A proof passes $\mathrm{Check}^{\circ}$ if its id is one of the sixteen circuits', $V^{\circ}$ accepts it on true hints and the decider accepts its accumulator. Validators run *Check*, which also tests the rank.

### III.1 From a log to tables

A circuit that computes its own challenge hash leaves the random-oracle model ([Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728); [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118)), so we assume extraction, as is usual. Assumption (E) concerns a feasible *machine* that sends requests to honest devices, does all the proving, and outputs stamps. If these pass Check, then except with small probability a feasible extractor, given only the machine's randomness and the devices' replies, outputs a list of tables. By (E1), the list has a satisfying table for each stamp's block proof, and a later one for each slot of each listed table. By (E2), it also has one for each inner proof in them.

Extractors for hash-based proofs usually work from a log of the prover's hash calls, and (E) asks no more than such a log would give. Let a feasible extractor with the inputs of (E) output a list $\Lambda$ of calls. Let a feasible decoder $\mathrm{Dec}$ map $\Lambda$ and a proof, inner or not, to a table. The proofs *met* are the stamps' block proofs and, with each proof $O$, those in the slots of $\mathrm{Dec}(O)$.

Hypothesis (F) of the proof format says that a satisfying table meets four conditions. By (B1), its public words hold its id and rank, and a *header* that hashes these with a claimed key, the output and the accumulator. (The true key, the *registry key*, is a digest of all sixteen circuits, and no circuit contains it.) By (B2), each child has an id that its slot allows, and $V^{\circ}$ accepts it under the claimed key. By (B3) the fold ends in that accumulator. By (B4), the application holds, and gives the output unless the table takes the trapdoor branch.

Call $\Lambda$ *good* if the following hold for the proofs met, their tables, the inner proofs in these, and the calls listed.

- (a) It holds the calls of Check, and those of (B1) to (B4) on all these tables.
- (b) If $O$ passes $\mathrm{Check}^{\circ}$, then $\mathrm{Dec}(O)$ satisfies its circuit at its public words.
- (c) If a table's fold passes and the decider accepts its accumulator, then its claims are true.
- (d) Each accepted inner proof decodes to a table that meets its constraints.
- (e) No two messages of the keyed hash collide, nor do two of the hashes of *ports*, by which the parts of a circuit share values.
- (f) No proof lies below itself.

**Lemma 1 (from a log to tables).** Assume (F). If all the stamps pass Check, then a good $\Lambda$ gives the list of (E), by a feasible computation.

*Proof.* All proofs met pass $\mathrm{Check}^{\circ}$, by induction from the block proofs. If $O$ passes, then by (b) and (F) its table meets (B1) to (B4). By (a) and (e), the table holds the true key, and the output and accumulator of $O$. So (B3) and (c) make all its claims true. By (B2), each child has one of the sixteen ids, and $V^{\circ}$ then accepts it under that key on true hints. The claim on the child's accumulator is exactly its decider's test (Theorem 2 of the proof format).

The list is also short. Ranks are right by (B1), so two proofs of one id hash under the same keys, step by step. If their last hash states agree, then going backward (e) gives equal messages, roots, openings and header fields, as in Corollary 1 of the proof format. So at most $16\lvert\Lambda\rvert$ proofs are met, and by (f) we can output their tables with parents first. Slots name their children's public words, which gives (E1). The trapdoor branch frees only the output, so by (B4) and (e) each inner proof is accepted on its table's wires, and (d) gives (E2). ∎

### III.2 The game $`\mathcal{G}_b^{*}`$

The game $`\mathcal{G}_b^{*}`$ adds devices, signatures and real proofs to the game of Section II.1, with a fixed hash. Its main feature is that devices sign only at a release. Unless something fails, a signature then shows that its transaction was released.

**Setup.** The constant $\tau$ is uniform and is shown. We take (E1) with one extractor for all $\tau$, which it gets as an input. There is one row, of mode Cy, and no cache. The row is *sound* in the recursive ledger's sense, which asks among other things that epoch trees fit their depth. It has the circuits' hash, signer and epoch trees, and their constants: $C=4$, $K=2^{14}$, $\mathrm{thr}\le 16$, epochs of $E=2^{12}$ blocks, $\nu\le 2^{16}$ leaves per block, and depth $d'=32$ for the tree of blocks.

Rosters are fixed first and are common to both sides, and equal ones are one account, as in Section II.1. A roster names distinct devices. They know the row, enroll their seats unless two keys tie, and approve whatever they accept. The attacker $\mathcal{A}$ is classical until its last move, and ends with a bit, even if the game stops.

**Chains.** A chain *passes* if, from its first block, it meets the bounds on leaves and height, its public data pass N1 to N4 and N6 to N8, and each version lies in a stamp that passes Check. It must also obey rule (G2): once a plan names a transparent input, a chain may hold that input only under the $\mathrm{tx}$ of a released plan. This applies to both $\mathrm{id}$ of each pair that was answered with a plan, and it stands for an honest owner's signature in the transparent pool.

**Moves.** The moves, the stops, the rule and the hosts' tests are those of Section II.1. In particular, a version of a plan counts at any epoch and fee, which is rule (G3) of the end-to-end argument. There are three changes.

- A pair of moves is ignored if a chain in it does not pass or has fewer than $\ell$ blocks, or if, outside Plan, a number exceeds its field.
- Plan gives two more verdicts. It tests that its numbers fit their fields and, if it has spends, that it names $\mathrm{thr}$ distinct seats.
- A history proof has room for only $K-1$ reads. So an input's age must be strictly below $K/C$ epochs, and hosts test for fewer than $K$ reads per group.

**Releases.** The tests of a Release include the conditions of mode Cy on numbers, among them $\mathrm{thr}\ge 1$ (Section I.1). A Release that passes them runs three stages.

- (r1) The named devices sign, the first time only. Under a one-time key, the host signs.
- (r2) The host makes the history proofs and all recursive steps but the last, on any randomness. It keeps them to itself, and reuses one only for an equal statement.
- (r3) The host runs a last step of `rl` for the version's root, seeded with a new string $`\mathrm{os}_1`$ of system randomness.

A prover's attempt may *stop* without output, for example at a challenge that would make it divide by zero, and a step makes up to 8 attempts. The move shows the version, its anchor, and either the proof or the stop of (r3). Either way the plan is now *released*. If an earlier stage fails, the move shows a refusal.

A failure before that last step could depend on the witness, so we will halt on it. The event *Fail* is that two seats of a roster have one $\mathrm{tk}$, or a nullifier to be read is all ones, or (r3) gets no valid input. It also occurs if, in (r1) or (r2), a device refuses, a signer or a step stops on all its attempts, or the history prover stops once. As in [the analysis of honest provers](../systems/honest-prover-completeness.md), a search or an attempt that exceeds its cap on hash calls counts as stopped, and the history prover is the basic or the fast one of its Section 3. Without Fail, the hosts' tests for V1, V7 and V8 are those of the base ledger's Prove, since paths and reads exist (see the proof of Lemma 6(b)).

In this Part, Sim is the simulator of proofs. It knows $\mathrm{td}$, and proves any root by running `rl` on one fixed valid input, its *base*, and taking the trapdoor branch. Let $`P_{\mathrm{stop}}`$ be the probability of Fail on the worse side, plus that of failing to make the base.

**Strays.** When a move names a chain that passes, a version in it is *stray* if either of these holds.

- (i) Its $\mathrm{tx}$ is that of no released plan, and yet a descriptor, a word of a pair or its $`\mathrm{cm}_{*}`$ is honest. That means a handle that is a descriptor, nullifier, $\psi$ or $\mathrm{cm}$, or the open commitment of a plan's output.
- (ii) It has the $\mathrm{tx}$ of a released plan $P$, but lacks the signed data of $P$, a fee of at most $w$, or the value of a term in its position.

These are the failures of T1 and T2, so the game $`\mathcal{G}_b`$ of Part II halts only at a stray. We use Theorem D in the fixed-hash case, with $K-1$ for $K$, and write $\varepsilon_L=2\Delta$. For any program $\mathcal{B}$, with the counts and running time of that program,

```math
\Pr[\mathcal{G}_b\to\beta]\le\Pr[\mathsf{S}\to\beta]+\varepsilon_L/2.
```

**The base ledger's wallets.** We also treat a simpler case, with public memos. It has the parameters, signer, rules, moves and tests of the base ledger's Corollary 3 and its Theorem 7, with outputs named by role. In particular it keeps its own limits, of at most $K$ reads per group and $K/C$ epochs of age. From the game above it takes the chains that pass, (G2) and (G3), the ignored pairs, Plan's test that numbers fit, the stages of a release, Fail and strays. We add stamps and the attacker's mints.

The circuits of this case are the steps of [the hiding analysis](proof-cycle-node-hiding.md), with any applications and with the trapdoor branch, and an account's one device signs. In both cases the first of equal leaves counts, written words are not new, and no nullifier may show twice in one release.

### III.3 Stray versions

Why can the attacker not make a stray? With the box, the reason was that it cannot compute a handle. That reason is no use here, since the extractor reads the hosts' randomness and knows the preimages of handles anyway. What it lacks is the devices' seeds.

So suppose that the attacker's version shows Alice's nullifier. A witness for it opens her account, so it must hold her device's signature on the version's $\mathrm{tx}$. But her device has signed only what was released. The proof below brings every other stolen word back to this case, or to (G2).

We need Assumption (Rw), that the circuits are correct: their constraints give the header, the slots, the applications and the signature check. Under it, Lemma 2 of the end-to-end argument turns the tables of (E1) into witnesses of V1 to V7 and of the signature statement for every group, or else finds a break or a preimage of $\tau$.

**Lemma 4 (stray versions).** Assume (Rw). For the base ledger's wallets, whose $\mathrm{avk}$ none of our circuits opens, assume that conclusion of Lemma 2 instead. Let the machine $\mathcal{M}$ run $`\mathcal{G}_b^{*}`$, sending requests to the devices. It ends with no output at Fail, and otherwise outputs the stamp of the first stray version $\Phi$, if there is one. If (E1) succeeds on that stamp, then a fixed program finds a break, a preimage of $\tau$ or a forgery.

*Proof.* Hosts hold only the devices' replies, and these give all terms, so $\mathcal{M}$ is a machine in the sense of (E). Lemma 2 gives $\Phi$ witnesses of V2 to V6 and of the signature statements. Each plan $P$ has a version $Y_P$, at $e=\mathrm{fee}=0$, that meets N1 and V2 to V6.

List the calls of all these witnesses, of Lemma 2 and of the rosters. Add the hosts' calls for $\mathrm{ak}$ and $\mathrm{tx}$, and the devices' for D1, $\mathrm{tx}$ and the signed message. Add those of the shown terms and, in case (ii), of the terms at the epoch and fee of $\Phi$. Suppose that the list has no break, so that a value fixes its tag and arguments.

*Case (ii).* By the base ledger's Lemma 2, $\mathrm{tx}$ fixes the signed data. The descriptors in turn fix each position's kind and $\mathrm{cm}$, the change's $\kappa$, the value $w$ and the cap. V5 then gives $\mathrm{fee}\le w$ and the change. Each $\mathrm{cm}$ fixes $\psi$ and, since inputs are opened in full, their $\mathrm{mk}$. So V6 gives the pairs, and $\Phi$ is not stray.

*Case (i).* By V3, V5 and V6, the honest word is the value of a listed call of $\Phi$, which must be the honest call. If the word is a nullifier, it fixes the key $`\mathrm{ak}=H_{\mathrm{ak}}(\mathrm{avk},\beta)`$ of an honest account. Otherwise it is a descriptor, pad or commitment of some $P$, at some fee, and a commitment fixes its $\psi$. So $\Phi$ and $Y_P$ share a descriptor, or make notes with the same nonce. The base ledger's Lemma 4, which reads only V2 to V6, then gives them a common $\mathrm{id}\ne 0$ or a common spent $\mathrm{cm}$. The first is against (G2), and the second again fixes an honest $\mathrm{ak}$.

Now condition S1 of the signature statement opens that group to the honest $\mathrm{avk}$. By the recursive ledger's Lemma 11, and Lemmas 5′ and 6′ of [the signer](../signing/recursive-hash-signer.md), some seat has a valid signature on $`H_{\mathrm{msg}}(\mathrm{tx},\mathrm{lo},\mathrm{hi})`$, for a range of groups. In the base ledger S3 says so directly. If the seat's device never signed this message, we have a forgery, and within the cap on signatures the forger of Lemma 3 wins. Otherwise the device signed a plan with this $\mathrm{tx}$ in (r1), for some roster with that label. Since there was no Fail, the plan was then released. ∎

### III.4 Privacy with real proofs

We can now put the pieces together. The hiding analysis shows that a masked step, on true randomness, is witness indistinguishable for every hash function. It makes three assumptions. By (Z), no constraint reads a mask. By (S), a step's program has the stated structure. By (C), honest values satisfy its circuit, and provers compute as stated. To seed the masks, as in Section 7 there, it adds (D): an attempt is a function of its stated inputs and random strings.

That analysis brings four terms. The terms $\mathsf{prf}$ and $\mathsf{col}$ pay for replacing seeded by true randomness, and $\mathsf{prg}$ is the advantage in telling $\mathsf{F}(\mathrm{td})$ from uniform. The term $\varepsilon$ is the statistical loss of its Theorem 9(b), which covers all the attempts of one play at once. We count 8 attempts for each release. We add $`\varepsilon^{*}`$, the probability that $\mathcal{M}$ has an output, on the worse side.

**Theorem 1 (privacy with real proofs).** Let masks be seeded in that way, and assume (Z), (S), (C) and (D). Let all this hold both at a uniform $\tau$ and at a *planted* $\tau=\mathsf{F}(\mathrm{td})$, whether or not the trapdoor is used. Let the counts, early openings and the hypothesis on payees' keys hold on any answers. Then the advantage between the sides of $`\mathcal{G}_b^{*}`$ is

```math
\mathrm{Adv}\le\varepsilon_L+2(\mathsf{prf}+\mathsf{col}+\mathsf{prg}+\varepsilon+P_{\mathrm{stop}}+\varepsilon^{*})
```

in both of the following cases. Neither needs the proof box or a perfectly correct signer, and $\varepsilon_L$ is taken for the program $\mathcal{B}$ that runs $\mathcal{A}$, Sim with $\mathrm{td}$, and the validator.

- (a) The wallets are the base ledger's, with the other hypotheses of Theorem 7. Here $\varepsilon_L$ is that theorem's bound at $Z+1$, with $Q$ also counting the leaves of mints and the known terms.
- (b) The wallets are the recursive ledger's, with the other hypotheses of Theorem D, as read in Section III.2.

*Proof.* Fix $b$ and $\beta$, and let $p_i$ be the probability that the hybrid $H_i$ outputs $\beta$.

- $H_0$ halts, with no output, at Fail and at a stray. Either the first halt is Fail or $\mathcal{M}$ has an output, so this costs $`\Pr[\mathrm{Fail}]+\varepsilon^{*}`$. The caps on hash calls make $H_0$ efficient. The distinguishers in the next hops hold all seeds, and can test both halts.
- $H_1$ gives the last steps true randomness. Each $`\mathrm{os}_1`$ is new and uniform, and is read only by the map to the step's seed, whose other arguments count as inputs. Replace the three families of PRFs in turn. By (D), attempts read nothing else. This costs $\mathsf{prf}+\mathsf{col}$.
- $H_2$ plants $\tau=\mathsf{F}(\mathrm{td})$. The distinguisher builds the circuits on its challenge, so this costs $\mathsf{prg}$.
- $H_3$ first makes the base, halting if that fails, and then lets Sim make each last step. The real input and the base with $\mathrm{td}$ are both valid, so Theorem 9(b) of the hiding analysis applies, with one request for each release. It covers the proof, a stop and the result of Check. This costs $\varepsilon$ and the failure of the base.
- $H_4$ drops (r1), (r2) and Fail. Nothing shown reads them any longer, so $p_3\le p_4$.

The program $\mathcal{B}$ can play all that is left of the proof system. It computes roots, and anchors on the circuits' epoch trees, and it tests (G2) from the moves and the $\mathrm{tx}$ shown. It keeps back the pairs that are ignored. It also reads Plan's two new verdicts off the moves, and sends a plan that fails one with a cap above the largest value $M$, so that the host refuses it. Thus $H_4$ is $`\mathcal{G}_b`$ played by $\mathcal{B}$, perhaps with more halts, and in case (b) Theorem D gives $p_4\le\Pr[\mathsf{S}\to\beta]+\varepsilon_L/2$.

Now add the resulting bounds for side $b$ with output 1 and side $1-b$ with output 0. For one choice of $b$, the real probabilities sum to $1+\mathrm{Adv}$. Those of $\mathsf{S}$ sum to at most 1, which proves (b).

For (a) we need the same one-sided bound in the base ledger. Every hybrid can compute the halt by a walk. Clause (i) reads only shown and open words. For (ii), compare the signed data, the fee and then the terms, in the drawn order of the actions. Known terms are compared by value, and are counted in $Q$. At the first secret term, evaluate it by one call under $\mathrm{mk}$ or the change's $\kappa$. Halt if it differs, and otherwise raise the flag and end. That one term is why we count $Z+1$.

Game 1 of Theorem 7 answers by the rule, and flags any test on values that disagrees, even about the block of a first leaf. Then no group exceeds the limit on reads. The hops of that theorem stand, since keys get no other use. Let $\mathsf{S}$ be its Game 2 without halts and flags. Verdicts there read moves, heights, $\mathrm{tx}$, epochs, fees and open values, but no order, so the coupling of Corollary 3 makes $\mathsf{S}$ common to both sides.

It remains to bound the flag in Game 2. A match in the walk is a guess. Before a halt, versions with a released $\mathrm{tx}$ show their terms, all of them known, and one $\mathrm{tx}$ for two plans is a tie of descriptors. So a test of a value $u$ that is not open errs only if $u$ is 0, or stands where the rule has another term or none. For a secret $u$, that is a guess. A handle is barred from other versions by (i), so it must tie with another handle, or equal an open commitment or a mint's leaf, which gives a preimage. Tests that read no chain are as in Theorem 7, and so is the cost, $Z\epsilon'+2QZ/2^{256}$. ∎

### III.5 Tables and completeness

An honest payment could fail to be proved in three ways. Some circuit might have no satisfying table, a verifier might reject honest messages, or a prover might stop. This section rules out the first two. Nothing is extracted, so the chain may hold payments that have no witness at all. That does no harm. Once a wallet has found its notes present and their nullifiers absent, it needs only Merkle paths and gaps, and these exist whatever the chain's other words are.

We use two assumptions from [the analysis of honest provers](../systems/honest-prover-completeness.md). By (R1), a verifier's code tests no more than its protocol, so a transcript that the protocol accepts passes $V^{\circ}$, or the check of a history proof in `pay`. By (R2a), a circuit tests no more than it is meant to, so that a step's constraints are just (B1) to (B4). We say that an application *holds* only if the slots also take the children's ids and ranks. A proof *passes* if it passes Check or, for an intermediate step, $\mathrm{Check}^{\circ}$ at its rank. A history proof passes if it meets the check in `pay`.

To *pick* a word is to open a path of joins down to it, possibly of length 0. A signature is *windowed* if its digests lie in a set that the circuits' signature check can carry, and honest signers search for such a signature (Lemma 2 of that analysis).

**Lemma 5 (assembly).** (a) Take tables of `pay` for all groups of a version at one anchor, and openings of their signature statements to one account on the range $[0,c)$. Take $\mathrm{thr}\ge 1$ windowed signatures on those statements' message, at distinct seats. Then steps whose applications hold lead to `rl` on the version's root. (b) One windowed signature under a throwaway *filler* account, with $\mathrm{thr}=1$, gives the base of Sim.

*Proof.* (a) We follow the proof of Lemma 5 in the end-to-end argument. The circuits `null` and `sgx` gather all signatures but one into a count. For each batch of 16 groups, `mg` joins the items $`\mathsf{v}_j`$ and the count, and `rl` adds the last signature and the items $`\mathsf{s}_j`$. (If $\mathrm{thr}=1$ there is no count yet, and `rl` starts one.) If there are several batches, `mg` joins them, and an idle `rl` gives the result its id. The slots of `mg` and `rl` take these four ids and `pay`.

(b) On that signature, `null` outputs a count at anchor 0. Then `rl` opens this at any anchor, and takes the count for both of its picks. It runs its signature check idle on the same signature, and repeats one filler group, switched off. ∎

**Lemma 6 (the wallet's tables).** In the setup of Section III.2, at any $\tau$, let a chain pass, with witnesses or not. Let a host's tests pass at one of its anchors.

- (a) Given the assumptions of Section II.1 on lengths and keys, the devices accept, unless there is a break or a tie of keys.
- (b) If no nullifier to be read is all ones, each group has a table for its history proof. Given (R2a) and a passing history proof, it also has a table of `pay`.

Part (b) does not need (G2). Of the setup it needs only that the plan is for that row, and that the chain lies under it or under earlier rows of a sound upgrade table.

*Proof.* (a) Requests hold no data from the chain. The setup gives the MAC and the row, and D1 and the range hold by construction. The host has tested the balance, D3, D4, the count of own notes and all formats. Lengths are fixed, so the entries lie where Scan parses them, and devices repeat the host's calls. An output can read as another payee's, or as a return note, only if two $\mathrm{rcm}$ agree, and these come from distinct calls.

(b) The host found leaves below $\ell$, and they have paths by the base ledger's Lemma 1(b), since blocks fit their trees. Its test on reads refuses 0, so it found fewer than $2^{14}$ absent nonzero words per group, and such words lie in a gap of any set. An epoch tree has at most $`2^{28}<3\cdot 4^{14}`$ words, and those of earlier rows fit by soundness. So a path leaves its tree at a level $\lambda\le 13$. Also $`e<2^{20}`$.

Now fill in the table, in the notation of Appendix A of [the inner proofs](../short-proofs/recursive-inner-proofs.md), where each live line is one read. For each spend $j$ born in an epoch $`b<e`$, lay the epochs $e-1,\ldots,b$ on consecutive live lines. Give them the key $\chi_j$ and the bit $`\mathrm{id}_j`$, so that each reads $`g=\mathrm{nf}_f`$ (Lemma 1 there). Set $`\mathrm{st}_j`$ and $\mathrm{sa}$ on the first line, $\mathrm{ct}$ on the others and $`\mathrm{en}_j`$ on the last. This spend takes the port $(\chi_j,b,1)$, and unused ports are off.

Within a line, follow the path. Set one $\mathrm{sel}$ at each level below $\lambda$, then $`\mathrm{ex}_{\lambda}`$ and $`\mathrm{tt}=O_{\lambda}`$, one $\mathrm{u}$ and one $\mathrm{e}$. Add the constants and the true sums and borrows, and leave other selectors 0. Each $\mathrm{nx}$ is the $\mathrm{pv}$ of the line before. Dead lines, the last among them, are otherwise zero. The constraints read only a line, the next line and one sum, so this works at any size. For `pay`, V1 opens the validators' anchor, V7 has the paths above, and V2 to V6 were tested, on numbers that fit. ∎

A version's *word* is the join of all its items, and a *list* is a chain of joins that appends such words one by one to 0. The block prover receives mergeable proofs from strangers, each for one word or a list, and keeps some of those versions.

In a block of height $h$ and epoch $y$, the validators' check N2 asks that $\ell\le h$ and $y-1\le e\le\mathrm{ep}(\ell)$, where $\mathrm{ep}(\ell)$ is the anchor's epoch. Validators take a block's versions in order. Check N3 bars a repeat among the words of a version's pairs and its $`\mathrm{cm}_{*}`$. Check N4 bars a pair whose first word is recorded for $e$ or whose second is recorded for $e+1$, and then records the word for $y$. The block prover's admission tests, from Section 5 of the analysis of honest provers, are in short as follows.

- (A1) It holds a proof for every version, and each passes Check.
- (A2) N2 holds at each proof's anchor, and the block prover names an anchor at or above these that validators still hold.
- (A3) The versions have distinct $\mathrm{tx}$, lists rise in $\mathrm{tx}$, and the public tests and size limits pass. A list has at most 4,095 versions.
- (A4) Items, versions' words and the named anchor are distinct, and none is 0 or all ones.

**Lemma 7 (block proofs).** Let a nonempty set of versions meet (A1) to (A3) as one stamp, at the anchor $`\mathrm{an}^{*}`$ of length $`\ell^{*}`$. Let the block prover hold the chain and the signature of Lemma 5(b). Then at most 8 steps per version, followed by `seal`, have applications that hold and give the stamp's root.

*Proof.* Check gives each proof the id of `rl` or `mv`, and rank 2. By (A2), a proof's anchor has $`\ell\le\ell^{*}\le h`$, and its epoch has $`\mathrm{ep}(\ell)\ge y-1\ge\mathrm{ep}(\ell^{*})-1`$. So by the recursive ledger's Lemma 8, a step can open that proof at $`\mathrm{an}^{*}`$.

Build the list one version at a time, by rising $\mathrm{tx}$. A step of `mv` can drop 896 words from the end of a list, so at most $\lceil 4094/896\rceil=5$ steps drop those after the version's word $v$. One more picks $v$, at depth 1 or 0. Then `mg` joins the list so far with $v$, and `mv` picks both and appends $v$. The first version is appended to 0. A lone version instead ends in `rl`, on the fillers of Lemma 5(b), or without them in `mv`. Idle picks take the child's word, and no step tests an inequality. The slots of `mv` and `mg` take all three ids used, and that of `seal` takes `mv` and `rl`. ∎

Tables exist, then, and the next question is whether verifiers accept them. A verifier *bars* a small fraction of challenges, so that it never divides by zero. Theorem 1 of the analysis of honest provers lists them, and sketches that nothing else goes wrong. Lemma 8 proves that theorem for this design, and Lemmas 7 and 9 prove Theorem 4 there, for one stamp.

**Lemma 8 (completeness).** Take the protocols as written, at the four shapes of the proof format and the sizes of the inner proofs, with any hash functions. Take true hints, and a table that is valid with its masks in place, as (Z) ensures. Then the verifiers of recursive steps and of the history proof accept the honest messages, under any nonces that pass the grinding test, unless they bar a challenge. A fold of true claims passes, and its result is true.

*Proof.* Each round before the openings is a sequence of a few standard moves, of the degrees listed. For recursive steps this is Lemma 2 of the proof format. For the history proof it is Theorem 4 of [the tower's inner protocols](../short-proofs/tower-inner-protocols.md), which Theorem 1 of the inner proofs carries to our sizes. By Lemma 1 of the analysis of honest provers, each move keeps true claims true. That leaves the starting claims, the values that are defined rather than sent, the divisions and the openings. We check these with the round labels and symbols of the proof format, and for the last item those of the inner proofs. In particular, $K\subset F$ are now fields.

- *The narrow front.* Lemma 5 of the hiding analysis and the round of $\lambda_3$ give $c=\langle\mathsf{W},f\rangle$. The shape of `seal` has no masks and no rounds N3 and L2, and its public words lie in block 0. There the same computation runs with $G=0$, $\lambda_1=\lambda_2=0$, $\lambda_3=1$, $b=11$ and an empty zone.
- *The wide front.* W1 starts at 0. The defined value $`\mathsf{v}_7`$ is true, since $\sum\Phi_j^{2^{7-j}}=\Phi^{128}=0$. W3 has degree $255+510$, and $`h_{255}`$ is the sum over 256 points. In W5 the products cancel.
- *The openings $`\mathrm{O}_l`$.* Evaluation is linear, so $V_j=\hat{f}(\omega_j)=\langle X(\omega_j),f\rangle$, and likewise at $\zeta$. The response $g$ lies over $K$, and has degree below $k+r$.
- *P1.* Put $`a_e=1/(1+\theta'_e)`$ and $`Y=\sigma_{\log_2\mu}`$. Since $\zeta\notin K$, we can write $\Phi=\hat{f}\prod(a_e+\sigma_e)$ as $\sum\zeta^iE_i$ with $E_i\in K[X]$. The honest $g_2=\sum Y^iE_i$ has degree below $k^{+}$. As $`X_{p'+\mu p''}=X_{p'}X_{p''}(Y)`$, the map $\Lambda$ that takes the coefficient of $`X_{\mu-1}`$ is $F[Y]$-linear. Peeling off $\sigma_0,\sigma_1,\ldots$ by the identity $`\sigma_e(a+\sigma_e)=(a+1)\sigma_e+\sigma_{e+1}`$ gives $`\Lambda(X_{p'}\prod(a_e+\sigma_e))=\mathrm{eq}(\theta',p')\prod a_e`$. So $\Lambda\Phi=\hat{h}(Y)\prod a_e$. At $Y=\zeta$ we have $\Lambda g_2=\Lambda\Phi$, and this is the check.
- *P2* adds $`\gamma^{j+1}\mathsf{y}\hat{g}_2(\omega_j)`$, and $`\hat{g}=\sum z_iU_{J,i}`$, so its claim is true.
- *P3.* The rounds on $i$ scale the other terms by $\Pi$. Split $X_p(\omega_j)$ as in P1. The check is then the final value of the sum, because in all four shapes $\mu$ divides $k$, and $2^{m'}$ is at least $k+r$, $k^{+}$ and $2^{m_J}$ ([shapes.py](../../code/zero-knowledge/recursive-privacy-liveness/completeness/shapes.py)).
- *Divisions.* Apart from nonzero constants, a step's verifier divides only by $z+\omega(i)$, $y$ and $`1+\theta'_e`$, and in changing to the basis $1,\zeta,\zeta^2$. It tests each of these first.
- *Hashing.* Paths recompute for any function, and a salted column $U+Ts$ reads back as $U$.
- *The fold.* At any challenges, $c$ starts at $\langle\mathsf{w},\mathsf{M}\rangle$ and ends at $\tilde{\mathsf{w}}(\mathsf{p})\tilde{\mathsf{M}}(\mathsf{p})$. Without slots, the claim $(0,\mathsf{M}[0])$ is true.
- *The history proof.* The weighted constraints sum to the public $v$. The public tables of step 1 divide by $\mathrm{eq}(r,i)$, which is nonzero for $`\zeta\notin\{0,1\}`$ because $r_b=\zeta^{2^b}$, and radix weights are nonzero constants. The scaling $\mathrm{eq}(\xi,J)=\bar{\xi}^J\prod(1+\xi_b)$ needs $\xi_b\ne 1$ for 24 coordinates, and squaring fixes bits. These are the only divisions, and the verifier bars both sets of challenges (steps 1 and 3 in Section 7 of the tower's inner protocols). A cross round folds the weights $(1,t)$ to $y+t$ and the tables to $f_0+yf_1$. With $X_I(P)=\prod\sigma_b(P)^{I_b}$, this gives the last check.

The history proof's first columns unpack correctly, since points and symbols lie in $\mathrm{GF}(2^{32})$ and $`\sigma_{32}(\beta_{32})=1`$. Its index mask is set by the last nonzero line, which in Lemma 6(b) is the dead line that holds $\mathrm{nx}$. So it identifies only equal columns, by Lemmas 5 and 6 of [the non-spend proofs](../sets/pruned-epoch-nonspend.md), whose proofs hold with the 8 mask bits of a table of 16,384 rows in place of 6. ∎

The step from protocols to programs is Assumption (Lv). It consists of (Z), (R1), (R2a), a sound upgrade table, and the following from the analysis of honest provers.

- (R2b) Programs fill in valid tables, with all their assertions met, also for the steps of Lemma 5 and, given (A4), of Lemma 7. A program that plans the steps may pick another schedule for such inputs, using the *wide* circuits that merge many proofs at once. We assume that it ends on the same id and root, and that its tables exist and are filled in too.
- (R3) Provers send the stated messages, stop only as listed, and bar each challenge that verifiers bar. With [our history provers](../../code/sets/pruned-epoch-nonspend), which keep their tables in static memory, this takes one prover per process.
- Wallets test in advance what the circuits will test (U1), block provers admit proofs before choosing among them (U5), and circuits are rebuilt from source (U6).
- Signers and provers stop as rarely as they would under random hash functions (Heuristic (HS), which also covers the calls that draw the fast history prover's trial bases). Salts, caps and nonce ranges are as that analysis states them, randomness is fresh, and the PRFs are secure.

**Lemma 9 (only stops).** Given (R2a), each step of Lemmas 5 and 7 has a valid table once its children pass. Now assume (Lv). Let no nullifier that the groups of Lemma 6(b) read or show be 0 or all ones, and let (A4) hold on each mergeable proof's whole list and on the block's. Then each proof in Lemmas 5 to 7, or in another schedule of (R2b), passes unless all attempts of some prover stop.

*Proof.* The children pass, so $V^{\circ}$ accepts them on true hints, which is (B2), and their claims are true. By the last part of Lemma 8 the fold passes and ends in a true accumulator, and the application holds. So a table exists by (R2a), or by assumption in another schedule, and by (R2b) it is filled in. By (R3) and Lemma 8, an attempt then stops or the protocol accepts it, and by (R1) the proof passes. The same holds for a history proof, on the table of Lemma 6(b). We count as stops the history prover's barred challenges and its failure to find a basis (rows 9 and 11 in Appendix A of that analysis). ∎

### III.6 Statements 3 and 4

It remains to trace every term to an assumption. We call the results Statements, as the end-to-end argument does, since they bound one small quantity by others to which we give no values. Its Section 2 states the remaining assumptions in full. They say that breaks and preimages of fixed words are hard to find (Br), that signatures are unforgeable and devices behave (Sg), and that validators run the rules (Up). The assumptions of the hiding analysis are (Hd), and those of Theorem D on the hash, the KEM and payees' keys are (Lg).

**Statement 3 (privacy).** Grant (E1), (Rw), (Br), (Up), (Sg), (Hd), (Lg) and (Lv), as used in Sections III.2 to III.5. Let (G2) stand for the assumption (Tr) on the transparent pool, and let provers draw, compute and search as stated. Let the counts and early openings hold on any answers, as Theorem 1 asks. Then Theorem 1(b) bounds the advantage, with each event charged as in this table. Each probability must be small even after multiplying by its factor in the bound.

| Event | Term | Charged to |
|-|-|-|
| The flags and hops of Theorem D | $\varepsilon_L$ | (Lg), and (Br) for breaks |
| Seeding, planting $\tau$ and simulating | $\mathsf{prf}$, $\mathsf{col}$, $\mathsf{prg}$, $\varepsilon$ | (Hd) |
| A nullifier is 0 or all ones, two $\mathrm{tk}$ agree, or (A4) fails | $`P_{\mathrm{stop}}`$ | (Br) and uniform seeds |
| A device refuses | $`P_{\mathrm{stop}}`$ | Lemma 6(a), with (Br), (Sg) and (Lg) |
| A device, host or filler fails to sign | $`P_{\mathrm{stop}}`$ | (HS) and Lemma 2(a)† |
| The history prover stops | $`P_{\mathrm{stop}}`$ | (HS) and Statement 1(a)† |
| A step in (r2), or in the base at a planted $\tau$, stops 8 times | $`P_{\mathrm{stop}}`$ | (HS), $\mathsf{prf}$ and Theorem 2(c)† |
| A stray version | $`\varepsilon^{*}`$ | Lemma 4, with (Rw) and (Up): (E1), (Br), (Sg), and $2^{-256}$ for a preimage of $\tau$ |

The rows on stops include overruns of the caps. A dagger marks a result of the analysis of honest provers. Its Statement 1 is a sketch, so the bound on stops of the history prover is one too.

*Proof.* Apply Theorem 1(b). By Lemmas 5, 6 and 9, and the signer's Lemmas 5′ and 6′, Fail implies one of the events listed for $`P_{\mathrm{stop}}`$. ∎

The design as specified is not an instance of this statement. The statement needs a $\tau$ that is drawn at random, and the specification's is the hash of a public string, which anyone can recompute to tell it from a planted one. It also needs wallets that follow the recursive ledger's model and validate the chain. The specification's wallets have more levels of seeded words, and their hosts check no proof or signature (Section 8 of the end-to-end argument). And the game takes the basic or the fast history prover, while the design's is salted and makes three tries (Section 3 of the analysis of honest provers).

The statement does cover an attacker who records everything and gets a quantum computer after its last move. Fail, strays, $\mathsf{col}$ and the flags are all decided by then, and every hop runs $\mathcal{A}$ once. So no term is added, but the distinguishing games of (Hd) and (Lg) must hold against quantum programs.

**Statement 4 (liveness of proving).** Grant (Lv) and (Br), and let the row of block $h$ be as in Section III.2. The attacker names $h$ blocks that pass, except perhaps for (G2), with witnesses or not. It also names further mergeable proofs, and a plan of an honest host that holds the roster and the chain. Suppose that:

- $\mathrm{thr}\ge 1$ faultless devices at distinct seats approve the plan, and any one-time key is the host's;
- the plan's version passes the public rules;
- the host's tests pass at an anchor that validators hold, no later than that of the block prover, who holds the chain.

Then the wallet's proof passes. So does the block proof for any set that holds this version and, with the wallet's proof, meets (A1) to (A3) as one stamp, provided that each further proof's whole list meets (A4). The exceptions are a break, a preimage of all ones, the term $\mathsf{prf}$, and the stops of signers and provers. The analysis of honest provers bounds those stops, at the loads that it fixes, in its Statement 1(a) and the first two rows of its Statement 2, both of which are sketches.

*Proof.* Faultless signers, the block prover's filler among them, give a windowed signature or give up. S1 and S2 hold by construction. By Lemmas 6(b), 5(a) and 9, the wallet's proof passes, with id `rl`. Lemma 9 also asks for (A4), which follows for the words that the block keeps. Without a break, two equal items $\mathsf{v}$ have one $e$ and one first pair. Within a version N3 bars this, and otherwise N4 does, since the earlier version has recorded one word of that pair. Two equal items $\mathsf{s}$ have one $\mathrm{tx}$ and one group number, against (A3), and two equal words of versions have equal items. Values under different tags differ, none is 0, and all ones would be a preimage.

By Lemmas 7 and 9, the block proof passes. N2 holds at $`\mathrm{an}^{*}`$, since $`e\le\mathrm{ep}(\ell)\le\mathrm{ep}(\ell^{*})`$. Finally take the union of the stops, each under its own case of (HS). Theorem 2 of the analysis of honest provers bounds them for inputs chosen at any time, by part (c) for masked steps and by parts (a) and (d) for unsalted ones. ∎

Assumption (Lv) is close to this conclusion, since it says that programs fill in their tables and rarely stop. What the lemmas add is that the design asks nothing impossible of those programs. Up to the exceptions listed, the tables exist and the protocols accept them, however the attacker built the chain and whether the admitted proofs are true or false. For schedules with wide steps, even the tables' existence is part of (R2b). The 81 kB variant's block-proving times in Appendix F of [the specification](../systems/recursive-design-specification.md) are for such schedules. Lemma 7 builds its list in a chain, which each version extends by two steps. At the specification's 0.7 s per merge, a stamp of 910 versions would take over ten minutes on one core, against blocks of 75 s.

### III.7 What the results rest on

Besides the assumptions on hashes, signatures and the KEM, this Part makes three kinds of assumption about proofs. They carry no numbers, so Statements 3 and 4 say where a failure would have to come from, rather than how likely it is.

- **Extraction.** Privacy uses (E1), at a uniform $\tau$ and with the model's devices. It extracts nothing from inner proofs, and liveness extracts nothing at all.
- **Circuits.** (Rw), (F), (Z) and (R2a) say that the constraints are what their descriptions say. Lemma 2 then matches the sixteen relations to the ledger's steps, by comparing them clause by clause.
- **Programs.** (S), (C), (D), (R1), (R2b) and (R3) say that the code follows the protocols. The bounds on stops add (HS). They are summed in Statements 1 and 2 of the analysis of honest provers, whose proofs are sketches.

The model leaves out the transparent signatures behind (G2), caches, services, timing, privacy across rows, and whether a block prover chooses to include a payment. The proofs are for the sixteen circuits of the 81 kB variant only.

## Appendix. Toy models

[The scripts for this page](../../code/zero-knowledge/recursive-privacy-liveness/) try the games at small sizes, on lazily sampled oracles and an ideal toy KEM. They run the honest code beside the simulation of Part I and the common game of Part II, and they check the protocols of Lemma 8 over small fields. The models are simplified, and have no real proofs, signers or fixed-hash hops.

Their most instructive use is to drop a clause of the game in Section II.1, and look for a play that wins against our memo. Each of these three has advantage 1 in [the toy model](../../code/zero-knowledge/recursive-privacy-liveness/encrypted-memos/plays.py), over 400 runs a side, and 0 once the clause is restored.

- **Addresses go by name.** The attacker asks for a string that is Alice's on one side and Bob's on the other, and pays it. If a move could take a written index, the attacker would then ask, on both sides, whether Alice credits the note at that string's index. If the string shown was Alice's, the index names her address on one side only, so the verdicts differ and the game stops. If it was Bob's, both verdicts are no, and play goes on. So the stop itself shows the side.
- **Viewing one memo version needs In to test the version of $k$.** Let the attacker hold Alice's $\mathrm{ik}$ for a second memo version only, and get a string of the first that is either Alice's or Bob's. It pays that $k$ and $\mathrm{pk}$ in a memo of the second version, with the key and $\mathrm{at}$ that its $\mathrm{ik}$ gives. Without the test, the note is credited exactly if the string is Alice's, and the game does not stop, since Read gives one verdict for both sides. This is why a keyring is then a whole account.
- **Payees' keys need hypothesis (i) or (ii).** The attacker has two plans pay the crafted key of Section II.1, which Gen cannot output. The two $e_5$ agree exactly if the plans have the same payer. Under (ii) they differ on both sides.
