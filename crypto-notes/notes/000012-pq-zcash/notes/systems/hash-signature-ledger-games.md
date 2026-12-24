# Privacy from a fixed hash, and the steps from the pruned ledger to the tower design

This page continues [a pruned shielded ledger from hashes, signatures and proofs](hash-signature-ledger.md), which we call the *base ledger*. That ledger keeps much of [Tachyon](../../01-tachyon.md)'s workflow without using curves. The inputs and outputs of a transaction, its *actions*, come in groups of four, and each group publishes one hash, its *descriptor*. Each action also publishes a *pair* of 256-bit words: two nullifiers for a spend, or a commitment and a nonce, the *pad*, for an output.

The base ledger's theorems are proved in a simple setting. The hash is a random oracle wherever privacy is concerned, the protocol has few features, and every accepted proof comes with its witness. Here we ask how far the theorems reach beyond that setting.

- **A fixed hash.** The ledger hides things by hashing them with secrets. We put those secrets in an order in which each becomes a good PRF key once the earlier ones are dealt with. So pseudorandomness and preimage resistance can replace the oracle in the proof of indistinguishability, against observers who hold no honest keys or witnesses. Proofs are still ideal, payments must use fresh randomness, and notes must be disclosed at once or never (Part 1, Theorem 7).
- **A fuller protocol.** [The tower design](tower-specification.md), which stacks four fixed levels of proof, has a richer ledger, and we go from ours to it in ten steps. With proofs still ideal, the guarantees that no value is created and that only approved spends pass largely carry over, and privacy does in part (Part 2).
- **Real proofs.** We restate much of those two guarantees in terms of failures that can be recognized without a witness, which is what a reduction through real proofs needs (Part 3, Corollary 4).

Part 4 says what Lean checks, and Part 5 removes the ledger's rules one at a time to see what each is for. We use the base ledger's notation and continue its numbering, so a section, appendix, rule or result that is not on this page and has no link is found there.

## Part 1. Indistinguishability for a fixed hash

In the game of Corollary 3, the adversary describes two histories of honest wallets, the *sides*, and must tell which one is being run. It can ask for addresses, have a payment laid out as a *plan*, and have a plan *released*, which publishes a proved *version* of it. It can also ask for a note's nullifiers, ask whether a wallet credits a note, and *open* a note to see its plaintext. The sides must agree in their public shape and in their *verdicts*, the wallets' answers and refusals. Proofs are replaced by an ideal *box*, which records a statement when handed a valid witness, and shows only the record.

Corollary 3 is proved for a random oracle and a classical adversary. The oracle sits badly with the box, because the statements being proved compute $H$, and [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show that statements about a random oracle do not in general have succinct arguments. With a fixed hash, the box serves an ordinary NP relation.

### One key after another

A note has one nullifier for each *epoch* $f$, a fixed run of blocks. Follow it down from the account's seed $\mathrm{sk}$:

```math
\mathrm{vr}=H_{\mathrm{key}}(\mathrm{sk},4),\qquad \mathrm{nk}=H_{\mathrm{key}}(\mathrm{vr},2,k),\qquad \mathrm{mk}=H_{\mathrm{mk}}(\mathrm{nk},\mathrm{ak},\mathrm{rcm},\psi),\qquad \mathrm{nf}_f=H_{\mathrm{nf}}(\mathrm{mk},f).
```

Each of these words is a hash keyed by the one before. The seed is uniform, so if $`H_{\mathrm{key}}(\mathrm{sk},\cdot)`$ is a PRF, we can replace it by a random function. Then $\mathrm{vr}$ is uniform, and we can do the same to the function that it keys. After four replacements the nullifier is a random word. Addresses, descriptors, nonces and commitments have similar chains, and twelve *kinds* of key cover them all.

| Kind | Key | Tags of the calls under it | What they give | Other uses of the key |
|-|-|-|-|-|
| 1 | $\mathrm{sk}$ | $\mathrm{key}$ | $\mathrm{vr}$ and the signing seed $r$ | none |
| 2 | $\mathrm{vr}$ | $\mathrm{key}$ | $\mathrm{hk}$, and each address's $\beta$ and $\mathrm{nk}$ | none |
| 3 | $\mathrm{hk}$ | $\mathrm{co}$ | a plan's seeded words, among them $\zeta$, $s$ and $\mathrm{rcm}$ | none |
| 4 | $\mathrm{nk}$ | $\mathrm{nk}$, $\mathrm{mk}$ | $`H_{\mathrm{nk}}(\mathrm{nk})`$, and each note's $\mathrm{mk}$ | none |
| 5 | $`H_{\mathrm{nk}}(\mathrm{nk})`$ | $\mathrm{pk}$ | the address $\mathrm{pk}$ | none |
| 6 | $\mathrm{mk}$ | $\mathrm{nf}$ | the nullifiers | none |
| 7 | $\zeta$ | $\mathrm{rng}$ | $\gamma$ | none |
| 8 | $\gamma$ | $\mathrm{rk}$ | $\mathrm{rk}$ | none |
| 9 | $\mathrm{rk}$ | $\mathrm{cell}$ | the descriptor $A_j$ of a group of actions | none |
| 10 | $s$ | $\mathrm{pad}$ | an output's nonce $\psi$ | none |
| 11 | $\mathrm{rcm}$ | $\mathrm{own}$ | the hidden owner $\kappa$ | in $\mathrm{mk}$, and in a request $\mathrm{req}$ |
| 12 | $\kappa$ | $\mathrm{cm}$ | the commitment $\mathrm{cm}$ | in $`\alpha_{*}`$, and so in $\mathrm{rest}$ |

Two things need care. First, a PRF promises nothing if its key is also used elsewhere, and the last two keys are. A note's blind $\mathrm{rcm}$, for example, goes into $\mathrm{mk}$ and into any request to spend the note. That is why it comes late. By its turn, the other functions that read it are already random, and a random function cares only whether an input is new.

Second, suppose that we have published a random word in place of a commitment, and the adversary then opens the note. A random oracle can be programmed to fit, but a fixed hash cannot. So we need to know in advance which notes will be opened, and leave their commitments alone. Openings are *early* if each $\mathrm{rcm}$ of a plan is either never shown, or first shown right after that plan, with only other openings in between.

Zexe ([Bowe et al.](https://eprint.iacr.org/2018/962), Appendix A) also proves privacy without an oracle, and replaces its serial numbers with random words by the PRF assumption. It allows late openings because its commitments have a trapdoor, with which the simulator opens them to any record. They are Pedersen commitments, and a plain hash commitment has no such trapdoor.

As in Section 7, a *node* is a seed, the fresh word $z$ of a plan, or a hash that the honest code computes, and its *term* is the expression that computes it. A *handle* is a node that the adversary has been shown but cannot recompute, such as a descriptor.

**Theorem 7 (fixed hash).** Play the game of Corollary 3 with a fixed $H$, a fresh $z$ for each plan, and early openings. Counting over both sides, let $Z$ bound the nodes. Let it also bound the sum, over the kinds, of the most keys of that kind in any run of any hybrid below; twelve times the nodes will do. Let $Q\ge Z$ bound the distinct words that the adversary writes in moves, chains and witnesses, or that are arguments or values of nodes. Assume the following against programs that run the game once, with $Q$ more hashes and at most $Z+1$ queries.

- For each kind, the calls under its tags with a uniform key are a PRF of the tag and the other arguments, with advantage at most $\epsilon$.
- A preimage of a uniform word, under any tag, is found with probability at most $\epsilon'$.

Then the adversary tells the sides apart with advantage at most

```math
2Z(2\epsilon+\epsilon'+3Q/2^{256}).
```

*Proof.* Fix a side. *Game 1* takes its verdicts from the rule of Corollary 3, which compares terms and looks at which releases a chain holds. It records released statements in the box without checking them. It raises a *flag* if a test on the actual values disagrees with the rule, or if an accepted witness of the adversary computes a handle. Until the flag, it is the real game. It computes no honest witness, and its tests read only $\mathrm{pk}$, $\mathrm{cm}$, $\mathrm{nf}$ and shown words. So a secret key is now used only as the table says.

*Game 2* replaces the function under each key by a random one, kind by kind in the order of the table. It skips any $\mathrm{rcm}$ that is shown, along with its $\kappa$. Since openings are early, we know whether to skip an $\mathrm{rcm}$ before the first call under it. Opening the change does show its nonce $`A_{c-1}`$, which hashes the commitments of the last group. But kind 9 has been replaced by then, so $`A_{c-1}`$ no longer depends on $\mathrm{rest}$.

At its turn, a key is a seed or the output of a function already replaced, so it is uniform. Its other uses reach only functions already replaced. With one exception, each of these is asked at a single input, or at inputs that differ in $z$ or in a number, so we can sample its answers without reading the other arguments. For example, the $\kappa$ of the change reaches the function under the last group's $\mathrm{rk}$, which is asked once. A plan has a seeded word $\zeta$ for each group (Section 3), and one call is made under it, one under the resulting $\gamma$ and one under $\mathrm{rk}$. Releases at other fees add none, because $`\alpha_{*}`$ holds $w$ and $\mathrm{cap}$ but not the fee.

The exception is $\mathrm{mk}$, which is looked up by $(\mathrm{rcm},\psi)$. Before the turn of $\mathrm{rcm}$, we switch to looking it up by term. Apart from *ties*, in which two independent uniform words agree, this changes an answer only if the adversary writes a secret $\mathrm{rcm}$. A reduction can detect that. It guesses the note, makes one more call under $\mathrm{own}$, and tests whether any written word, used as the key, gives the same answer. So the switch costs $Z(\epsilon+Q/2^{256})$. The replacements themselves take one hop for each kind and each index among its keys, and cost $Z\epsilon$.

In Game 2, the handles and the secret nodes that are tested are uniform and independent. If no witness of the adversary computes a handle, then going around the ring of descriptors as in Lemma 7 shows that a mined version copies a release whenever it has a handle among its descriptors, pairs and $`\mathrm{cm}_{*}`$. So the flag needs either a preimage of a handle, with probability at most $Z\epsilon'$, or a guess of a secret node or a tie, with probability at most $2QZ/2^{256}$. Ties of $z$ are included.

Every hybrid can compute the event "output 1 or flag". So the real game outputs 1 more often than Game 2 by at most the sum of these four terms, $Z(2\epsilon+\epsilon'+3Q/2^{256})$, and the same holds for the output 0. Game 2 is the same on both sides, as in the proof of Corollary 3, and each side pays the sum once. ∎

*Remark (quantum adversaries).* These reductions, like those for the forgery bound of Section 4, run the adversary once and make only classical queries. So by [the one-run lift](../../12-quantum-proofs.md), both results cover quantum adversaries whose moves are classical, if the assumptions hold against such adversaries. The box is still ideal, and witnesses are still handed over.

*Remark (the size of the bound).* The adversary's own hashing is not counted in $Q$. It enters through $\epsilon$ and $\epsilon'$, which are taken at its running time $T$. A search for a key or a preimage makes them about $T/2^{256}$ or more, or $T^2/2^{256}$ if it is quantum. At $Z=2^{40}$ the bound then reaches 1/2 by about $T=2^{212}$, or $T=2^{106}$ for a quantum search. If programs may have constants built in, two queries make $\epsilon$ about $2^{-129}$ or more (Section C.2 of [the cell design](cell-design.md#c2-assumptions)), and the bound about $2^{-87}$ or more.

*Remark (the keys).* The keys are ordinary arguments of $H$. In the tower design $H$ is unkeyed BLAKE3, so the designers' claim that keyed BLAKE3 is a PRF does not give the first assumption.

## Part 2. From the base ledger to the tower design

The tower design adds what a working system needs. We take the differences in its ledger and wallets one at a time, and ask what each does to the theorems. Its proof system is not among them: witnesses are still handed over, and the box is still ideal. *Integrity* means Theorems 1 to 3 and their corollaries, and *liveness* means Theorem 5. Privacy consists of the simulation from a leak (Theorem 6), the fact that only a prover can prove a payment again (Lemma 7), and indistinguishability (Corollary 3 and Theorem 7). The last two steps list differences that we do not carry through the proofs.

### Step 1. Items

Validators hash each instance, flags and counts included, to one word, its *item*. For the value statement $V_j$ they first hash everything but the *anchor*, the digest of the chain against which it is proved, and then hash the result with the anchor. For the signature statement $S_j$ they hash the instance whole. A proof is about an item, and its witness opens that item.

Add the validator's and the witnesses' new calls to the list $\mathcal{D}$. Up to a *break*, a collision or a preimage of zero on that list, an item fixes its arguments. So a witness for the item is a witness for the instance, and integrity and liveness stand. In the same way, Lemma 2(d) survives computing $\mathrm{tx}$ from trees of least depth, with their lengths hashed.

Theorem 6 stands too, since anyone can compute an item from its instance. But the adversary could now collide two items of its own choice. So Lemma 7 must also assume that no two items collide, the bound of Corollary 3 gains $Q^2/2^{256}$, and Theorem 7 needs collision resistance as well. In the proof of Theorem 7, a collision among the calls that compute items is one more cause of the flag in Game 2. Each side pays for it once, so the bound gains $2\epsilon_c$, where $\epsilon_c$ bounds the probability that a program as in that theorem finds a collision.

The new terms grow faster than the old ones. The term $Q^2/2^{256}$ reaches 1 at $Q=2^{128}$, where the bound $2QZ/2^{256}$ of Corollary 3 is $2^{-87}$ for $Z=2^{40}$. As for $\epsilon_c$, [a generic search](../../conventions.md#profiles-p1-and-p2) finds a collision in about $2^{128}$ classical or $2^{85}$ quantum queries.

### Step 2. Lifts and tables

In the tower design a validator need not learn which anchor a proof was first made for, and two groups of one version might have used different ones.

So assume only that, in block $h$ of epoch $y$, each $V_j$ has a witness at some anchor $`\mathrm{an}_{\ell_j}`$ of the chain with $\ell_j\le h$. Keep the rule $y-1\le e$. Then V1 gives $e=\mathrm{ep}(\ell_j)\le y$. Lemma 5 holds group by group, and nothing else in Section 5 reads an anchor, so integrity stands.

The design meets this assumption in two ways. A miner's proof may pick each anchor from a table of the chain's anchors up to $h$, which meets it at once. Or a proof may be *lifted* to a newer anchor. For this the design's anchor has a fourth word, the root of a tree over recent anchors. A lift opens a true anchor up to $h$, and climbs to that word from the value of the call in V1. As in Lemma 1, that value is then an earlier anchor of the chain.

Anyone may lift, so Lemma 7 no longer says that a version keeps the anchor of its release. Its other claims and Corollary 3 stand, with the loss of step 1, under three readings. The box lifts records for the adversary. "Proves" means by a witness. And a chain holds a release when one of its versions has the release's $\mathrm{tx}$, $e$, $\mathrm{fee}$, pairs and $`\mathrm{cm}_{*}`$. This is Theorem B of [the recursive design's privacy proofs](../zero-knowledge/recursive-privacy-liveness.md), with the remark after it.

### Step 3. Mints

The transparent pool, Zcash's public coins, may *mint* a note by adding a leaf for a public triple $`(\kappa,H_{\mathrm{mint}}(\mathrm{id}),v)`$. We require that $v\le M$, that no $\mathrm{id}$ is used twice, and that the block stays within its $\nu$ leaves. A mint reveals $v$ and $\kappa$.

Count mints as made notes, and add their calls to $\mathcal{D}$. Their nonces differ from each other because their $\mathrm{id}$ do, and from pads and descriptors because of the tag. So the induction of Theorem 1 stands, and integrity with it. The pool balance gains the minted value. In Corollary 2, $v_4$ gains the value of the minted notes that are not held, although no signing device displayed them.

### Step 4. One-time keys

A plan without spends needs no account's authority. In place of $\mathrm{avk}$ it uses a one-time key, which the host, the untrusted computer that drives the device, makes from a seeded word. The device refuses spends under this key, checks D1 and D2, and displays the payment. The key of the transparent input then signs $\mathrm{tx}$.

Theorem 3(b) to (f) ask nothing of the device but D1 and D2, so they hold with the one-time key as $\mathrm{avk}$. We lose the last case of Theorem 3(a), which says that a descriptor approved on the device appears only in transactions approved there. The host holds the key, and can sign others. For versions with the plan's $\mathrm{id}$, the transparent pool makes up for this, by requiring that the input's owner approve $\mathrm{tx}$.

### Step 5. Policies

An account can be shared. Its $\mathrm{avk}$ then hashes a *policy*: a threshold, a tree of members' keys, and a hash of $\mathrm{vr}$. Each position in the tree, or *seat*, also holds an [upgrade word](../../conventions.md#terms), which is reserved for a later change of signature scheme and which the statement leaves free. Rule S3 asks for signatures from a threshold of seats, and whoever proves $S_j$ sees the policy. The instance of $S_j$ also lists $`A_{j-1}`$. With at most two groups, its prover then knows every descriptor, and can use $\mathrm{tx}$ to test a guess of the rest of the effecting data.

Let the adversary corrupt devices one by one. Theorem 3(a) then gives a threshold of seats, each of which either approved the transaction or is *lost*, meaning that no honest device keeps its key secret. This is Proposition C(a) of [the same privacy proofs](../zero-knowledge/recursive-privacy-liveness.md), and Theorem 9(a) of [the recursive pruned ledger](recursive-pruned-ledger.md) says the same of that ledger.

Parts (b) and (c) of that proposition treat privacy, when $\mathrm{vr}$, the signing seeds $r$ and the upgrade words are distinct outputs under the members' seeds, as in kind 1 of our table. If no member is malicious, Corollary 3 stands as long as no two plans have the same seeded words. They could, if they differed only in their signers, or came from two policies with one $\mathrm{vr}$. Theorem 7 stands if, in addition, each policy has its own $\mathrm{vr}$. Kind 2 then gains a tag for the hash of $\mathrm{vr}$. The proposition does not cover the tower design's own derivation, in which the upgrade word has a separate tag and a shared account's $\mathrm{vr}$ hashes a share from each member.

### Step 6. Memos

A memo tells the owners about their new notes. The design puts $\mathrm{rcm}=H(\mathrm{seed},\psi)$ for an output, uses a seeded word as the $\mathrm{rcm}$ of the change, and carries both in the memo. Integrity and liveness do not depend on how $\mathrm{rcm}$ is made. The device also checks the memo, to stop a host from making a note that its owner cannot find. Suppose that the approved $\mathrm{tx}$ is mined, that the device displayed the fingerprint of the payee's true address, and that the payee knows the memo's format. Then the payee finds the note, unless a hash breaks or the memo's KEM fails.

For privacy, let each output's seed be a seeded word of its own, shown exactly when its $\mathrm{rcm}$ is. Then Section 7 goes through with one more node and one more kind of key, where such an $\mathrm{rcm}$ counts as new until it is shown (Section II.5 of [the privacy proofs](../zero-knowledge/recursive-privacy-liveness.md)). This step does not cover the ciphertexts, and their length alone can leak. An unpadded memo shows the number of outputs. The default memo of [the recursive design](recursive-design-specification.md) is padded to one entry per group, so it shows the number of groups, which bounds the number of payees.

### Step 7. Epoch trees

The design's sorted trees of each closed epoch's published values are 4-ary, and are chained under a hash of their own. Lemma 3 of [the page on proving non-spend over pruned epochs](../sets/pruned-epoch-nonspend.md) gives the two facts that we need: reads prove absence, as in Lemma 5(b), and absent words have reads. The all-ones word is now excluded, like 0, and the $e$ in the anchor becomes necessary.

The reads move into an inner proof, with room for $K-1$ of them (Lemma 4 there). So the age cap in Theorem 5 is $K-1$, and the condition on age in Corollary 3 becomes $C(e-b)\le K-1$, which allows 1,023 epochs in place of 1,024. The inner proof is given an intermediate state of $`H_{\mathrm{nf}}`$, from which all of a note's nullifiers follow. An oracle has no intermediate states, so our privacy model does not capture this.

### Step 8. More refusals

The design has rules on expiry, the consensus branch, sizes and sorting. It also has a counter for the pool balance, further checks on the device, and the miner's proof. All of these can only refuse, so integrity stands. Liveness holds when they pass, and the counter passes by Theorem 1(f).

The design's $V_j$ has a fixed shape, and in place of $\mathrm{id}$ it takes the hash $u$ and a public bit for $\mathrm{id}\ne 0$. It also has room for *virtual* actions, which carry no value. We take these as disabled, since enabling them accepts more.

### Step 9. Wallet defaults

By default a wallet sets $w=\mathrm{cap}$, sets $\bar{e}$ to the tip's epoch plus 2, and takes its anchor at a fixed depth. It refuses to plan with spent inputs, which is one more verdict of a familiar sort. It derives its seeded words in two levels, and they also depend on $\mathrm{avk}$. It may fold an output of change into $w$, and this lowers the number of actions $n$, which Corollary 3 takes as public. Finally, $\mathrm{hk}$ also seeds the prover, whose randomness we do not model.

### Step 10. Parameters

The base ledger fixes all its parameters but $K$ for good. The design's ledger identifier fixes $E$, $M$ and the depths, while $C$ and the signature scheme go by the consensus branch, a memo's format goes by a number, its *memo version*, and the lag is fixed only by the specification's text. Upgrades, undoing blocks and joining as a new validator have theorems only in Lean (Part 4), and a change of signature scheme has none.

Among the ledger games in Appendix B of [the recursive design's specification](recursive-design-specification.md), those on aggregation, syncing, delegated proving, the order of signing and proving, and canonical ordering have no counterpart in the base ledger.

## Part 3. Failures that can be seen without a witness

"No note is spent twice" is a claim about witnesses. Two spends of one note, some epochs apart, show unrelated nullifiers, and only the witnesses say that the note is the same. That is awkward for a reduction through several layers of proof, which must recognize the adversary's win at each layer, before it has extracted the witnesses at the bottom. It sees public words, the notes and versions that honest parties hold, and the devices' logs of *runs*, the requests that they approved.

So let the note be *named*, that is, written out with its keys. Then anyone can compute its nullifier for every epoch, and see whether two actions on the chain show one. Most of our claims can be put in this way.

**Corollary 4 (visible failures).** Take a witnessed chain: it is accepted, and each version has witnesses at its own anchor. Up to a break or a forgery, none of the following happens on that chain.

- (a) Named notes that are credited, and have distinct $\mathrm{cm}$, are worth more than the pool balance.
- (b) A word occurs twice among all the pairs and $`\mathrm{cm}_{*}`$, or two versions share $\mathrm{tx}$ or a descriptor.
- (c) Two actions show nullifiers of one named full note. Or two named notes whose $\mathrm{cm}$ are different leaves share $\psi$ or a nullifier.
- (d) The chain shows a word from the pairs of a held version, proved at one of the chain's anchors as in Theorem 2(c), while that version's inputs are credited and its $\mathrm{id}$ is 0 or unused.
- (e) A version shows a nullifier of a named note of an uncorrupted account, and no run of that account on that $\mathrm{tx}$ lists the note as a spend. The run may list it at any value, unless the note is a leaf, when it must give the true one.
- (f) A mined version departs from a run on its $\mathrm{tx}$, within the run's range, in one of these: an output's pair, $`\mathrm{cm}_{*}`$ at the version's fee, the cap, the last epoch, the group that has the fee note, or the number of actions in a group. Or two runs on that $\mathrm{tx}$ have ranges that overlap and differ. Keeping to the last epoch means that $e\le\bar{e}$, and the block may lie one epoch later.

*Proof.* (a) This is Theorem 1(f).

(b) Equal words have the same tag. Equal nullifiers have the same $\mathrm{mk}$ by Lemma 2(b), against Theorem 1(c). Equal commitments or pads contradict Theorem 1(d), and N3 excludes repeats inside a version. The second half is Theorem 1(e).

(c) By Lemma 2(b), both actions would be spends with the note's $\mathrm{mk}$, against Theorem 1(c). The second half is Theorems 1(d) and 2(a).

(d) By Theorem 2(c), the chain has used the version's nonzero $\mathrm{id}$ or spent one of its inputs, and a spent note is not credited.

(e) Theorem 3(a) and (b) give a run that lists a spend with the same $\kappa$ and $\psi$. A nullifier does not depend on the value, so in general we learn no more. If the named note is a leaf, Theorem 2(b) says that it is the note spent.

(f) This is Theorem 3(b) to (d). ∎

Part (a) needs none of N3, N6 and V4. Part (f) reads only one version, and so does (e) without its clause on leaves. Some claims have no such restatement here: the balance of a single version, a second spend of a note that is not named, Theorem 3(e), Corollary 2 and Theorem 5.

## Part 4. What Lean checks

### The base ledger

[The base ledger's Lean development](../../lean/systems/hash-signature-ledger/) proves Lemmas 1 to 6, Theorems 1 to 5 and Corollaries 1, 2 and 4, for any hash function. It reads an accepted proof as a witness, N6 as "no $\mathrm{id}$ twice", and an account as its $\mathrm{avk}$. It also proves Corollary 3, with a stopped game giving the output 0. The folder's README has the names of the theorems, and Section 9 gives their instances and the scope of the other results. Lean's Theorem 6 sends the simulator words, without proving that each follows from an earlier showing or a recipe.

For Theorem 7, `fixed_hash_full` proves the bound $2Z(\epsilon+\epsilon'+3Q/2^{256})$. It pays $\epsilon$ once where we pay twice, because a single reduction both replaces a key's function and tests the written words against that key. There $Z$ bounds each side and the numbers that name accounts and fresh words, and $Q$ also counts the hashes of the box and of the rule that stops the game. The adversary is deterministic. The numbers $\epsilon$ and $\epsilon'$ are assumed bounds for explicit reductions, whose time and queries are not counted, and no instance of them is proved.

Lean also covers some of Part 2. For step 1, `items` shows that an item fixes its instance, but this is not composed with the ledger's theorems. For step 2, `supply_lift` and its relatives derive integrity from the assumption on anchors, without modeling the lift itself. For step 3, `supply_mint` and its relatives prove Theorems 1 and 2, if no version has the $\mathrm{id}$ of a mint.

### The tower design

The tower design has a separate Lean model, in [the folder that it shares with the recursive design](../../lean/shared/recursive-ledger/). Given witnesses, and that no $\mathrm{id}$ recurs, it proves counterparts of most of our integrity, pruning and liveness results directly. No formal map relates the two models, so the table compares their statements. Names omit their leading namespaces. The counterparts of Lemmas 3, 4, 5(a) and 5(c) and of Theorems 1 to 3 all assume N3 and witnesses for the signature statements.

| Result | In the design's Lean | How it differs |
|-|-|-|
| Lemmas 3, 4, 5(a), 5(c) | `BOk.bal`, `BOk.rho`, `Fam.share`, `Fam.A_share`, `Fam.m_share`, `Fam.Ok.birth`, `Fam.Ok.made` | Lemma 5(a) gives an earlier block, but not $`i<\ell`$. |
| Lemmas 5(b), 6 | `gapChk_sound`, `hGap_once`; for 4-ary trees, `hQuad_once` | Lemma 6 excludes only $b'\le\lfloor(\ell-1)/E\rfloor$, for the first spend's $\ell$. This also suits a validator that records both words of a pair. |
| Theorem 1 | `Fam.Ok.ledger`, `WitS.words`; on bytes, for 4-ary trees, `Safe.bytesQuad` | It adds mints, lifts, bytes, and upgrades that keep $E$, $L$, $M$ and the depths. Part (e) is for $\mathrm{tx}$, and (f) is for notes of accounts with no nullifier shown. |
| Theorem 2 | `WitS.words`, `Fam.Ok.noBurn`, `Fam.Ok.noRoadblock`, `Cx.graft` | It is for notes of accounts. Part (b) says that some version spends the note. Part (c) is for pairs, and for the $\mathrm{cm}$ of honest plans. |
| Theorem 3 | `Fam.authority`, `theft_one`, `Cx.shown`, `Shown.complete`, `Cx.ranges`, `Hon.Ok.net`, `Fam.no_cross`, `Cx.same_id` | It lacks the last case of (a), the ownership of inputs in (b), the common $\mathrm{avk}$ in (d), and (e) when no run holds the last group. |
| Corollaries 1, 4 | `whole_N`, `WitS.words` | Corollary 1 holds in part. Corollary 4 is for notes of accounts, without (d), and with (b) only for $\mathrm{tx}$. |
| Theorem 4 | `ChainS.spec`, `gap_accepts`, `PrunedWindows.words_state_bound`, `Spec.ancs_len`; for 4-ary trees, `quad_accepts` and `quad_state`, joined for the real hashes in `chain_accepts` | $E$ is a power of 2, and $`L+1<E`$. It covers N1 to N4 and the anchors. For 4-ary trees the nullifier hash must split as in Section 13 of [the specification](tower-specification.md). |
| Theorem 5 | `PS.whole_found`, `Built.sign`, `ArchOk.version`, `survival`, `block_pool`, `whole_live`, `whole_seed` | The age cap must cover $\min(C,\text{inputs})$ times the age. `survival` gives part (c) for the first $E-L$ heights from the anchor, in a block of its own. Parts (a) and (d) use the checked memo of step 6, and (d) has one key and two actions. Provers and the transparent pool are assumed to pass, and no hash value is all ones. |

The model also has lifts (`lift_sound`), thresholds (`quorum_sound`), undoing blocks (`Nd.run`) and joining (`join_hGap`). Some of its theorems are stated for any format of epoch tree, but we rely on them only for the binary and 4-ary formats, whose lists of calls are defined. For an arbitrary format, the theorem on bytes (`bytes_endO`) yields only that some break exists, which is vacuous.

Its privacy results are weaker than those of Section 7. The simulation theorem `real_ideal` is for an abstract client of fixed arity, with no ledger or box. The others compare two histories as terms, and give a delegated prover a whole plan. Of these, `four` has the first three privacy notions of Section 7 and a weaker form of the fourth, the unlinkability of spends. There the wallets fetch what they need by ideal private reads, so the adversary is shown only the nullifiers that a spend publishes, and none for the note's other epochs. The theorem is for histories with one chain, one version per plan, the tip's anchor, unfolded change, fresh randomness and no co-payer, among other restrictions (Section 19 of [the specification](tower-specification.md)). Forks, without merging, are treated separately in `Sort.forks`. The theorems `Sort.active` and, for 4-ary trees, `QuadSorting.active` admit malicious moves only in narrow classes of histories, in which every verdict agrees with the ledger's. For the first of their three leak functions, their forms at the recursive design's settings (`SettingsPrivacy.active`, `SettingsPrivacy.built`) have instances: pairs of runs inside the first epoch, with forged blocks, whose last payments differ (`Pairs.alike`).

In general, these comparisons are too weak to make the two distributions of views equal. But with a random function as the hash, Lean does bound the advantage for plays fixed in advance (`bytes_of_oeq`). On a restricted class of honest histories, it also does so for an adaptive observer of the chain who writes nothing (`Law.quiet_K`; for 4-ary trees, `quiet_Q`). Theorem 8(c) of [the recursive design's specification](recursive-design-specification.md) gives that bound and its hypotheses. With either form of tree, Lean meets them at that design's settings for an observer of one deposit (`Games.quiet`, `Games.shows`, `Trees.quiet`, `Trees.shows`), and so bounds its advantage (`Games.live`, `Trees.live`). No instance has a spend.

## Part 5. What each rule is for

To see whether the ledger's rules are all needed, we built [an executable model](../../code/systems/hash-signature-ledger/) at toy sizes, with ideal signatures and proofs, and with SHA-256 or free terms for $H$. Each of 56 checks and 41 hash inputs can be switched off, which gives 97 *mutants*. *Monitors* watch for failures of Theorems 1 to 5.

For example, drop $\mathrm{rcm}$ from $`\kappa=H_{\mathrm{own}}(\mathrm{rcm},\mathrm{pk})`$. It is a blind, so one might expect to lose only privacy. But $\mathrm{rcm}$ also goes into the nullifiers. Once the commitment no longer fixes it, a spender can choose another $\mathrm{rcm}$ and spend the same note again.

We [scripted 93 such attacks](../../code/systems/hash-signature-ledger/attacks.out) on our model. None trips a monitor under the full rules. Each does once one thing is switched off, or two things in the case of four attacks. Counting those four double mutants, there are 118 winning pairs of attack and mutant. The attacks defeat 91 of the 97 mutants. Three more break Proposition 1, the account of what the ledger reveals ([random](../../code/systems/hash-signature-ledger/privacy_table.out) and [directed](../../code/systems/hash-signature-ledger/privacy_controls.out) plays), and three survive. The table shows what is lost when one thing is removed and the rest stay. Where it names a rule with several clauses, it means some clause of that rule.

| What is lost | Check removed | Hash input removed |
|-|-|-|
| Balance | V1, V2, V5, V6, V7, N1, N5; $`\mathrm{an}=\mathrm{an}_{\ell}`$; that amounts are not negative | $\sigma$ from $\mathrm{rest}$; $v$ from $\mathrm{cm}$; $\mathrm{rt}$ from $\mathrm{an}$ |
| One spend | V1, V6 to V8; a test in a read; a test or the recording in N4; $y-1\le e$ | $\mathrm{nk}$ from $\mathrm{pk}$; $\mathrm{rcm}$ from $\kappa$; $\psi$ from $\mathrm{cm}$; $\mathrm{hist}$ from $\mathrm{an}$ |
| Distinct nullifiers (Faerie Gold) | V2, V4, N3; that $\psi$ is the pad or $A_j$ | $\rho$ or $o$ from $\mathrm{rest}$; $\rho$ from the pad; $g$ from $\rho$; $\psi$ from $\mathrm{mk}$ |
| No replay | $\mathrm{id}\ne 0$ in V4(d); V8, N6 | |
| No burning or preemption | V4(d), V6 | $\rho$ from the pad |
| Spend authority, non-malleability | S1 to S3, V3, N5, D1, D2; $\mathrm{fee}\le\mathrm{cap}$; $e\le\bar{e}$; $y-1\le e$ | a field of a key, a note, a descriptor, $\mathrm{tx}$ or $\mathrm{msg}$ |
| Liveness | a test of Accept; the bounds on leaves and height | $f$ from $`\mathrm{nf}_f`$ |
| Proposition 1, for which we also tried further inputs | | $\mathrm{nk}$, $\mathrm{rcm}$ or $\psi$ from $\mathrm{mk}$; $f$ from $`\mathrm{nf}_f`$; a blind $s,\tau,\theta,\gamma,\zeta$ or $\beta$; $\mathrm{rcm}$ from $\kappa$; $\mathrm{nk}$ from $\mathrm{pk}$; $B$ from $\mathrm{rest}$; $\mathrm{hk}$, $z$ or $\mathrm{req}$ from the seeded words |
| Nothing that we found | the age cap $K$; $e\le\mathrm{ep}(\ell)$ | $e$ from $\mathrm{an}$ |

Of the three survivors, the age cap is there to bound costs, and the other two help the proofs.

Scripted attacks are only those that we thought of, so we also ran [20,000 random malicious plays](../../code/systems/hash-signature-ledger/search_full.out) against the full rules. None tripped a monitor. The mutants tell us how much that is worth: with up to 1,000 plays each, [the same search](../../code/systems/hash-signature-ledger/search_power.out) finds 82 of the 97, all among the 91 that are known to fall.

The model also checks the bookkeeping of the proofs. Each [collision or zero that we planted](../../code/systems/hash-signature-ledger/breaks_plant.out) in $H$ gives a win, against a claim for which Appendix A lists it. Random plays agree with [the table of Appendix B](../../code/systems/hash-signature-ledger/privacy_table.out), with [the order of keys](../../code/systems/hash-signature-ledger/hop_order.out) in Theorem 7, and with [Corollary 4(b) to (d)](../../code/systems/hash-signature-ledger/views.out), and the same file shows no deficit in the pool when N3, N6 and V4 are removed. The small [pairs of plays](../../code/systems/hash-signature-ledger/privacy_pairs.out) that we sampled under the conditions of Corollary 3 have equal distributions of views. In [a variant of the game](../../code/systems/hash-signature-ledger/privacy_one_epoch.out) that allows each plan only one epoch, dropping that rule, with no condition on the number of spends in its place, or any of the six other conditions on paired moves, lets some pair be told apart.
