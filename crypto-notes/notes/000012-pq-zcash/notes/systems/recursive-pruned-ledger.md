# The recursive pruned shielded ledger

[The base ledger](hash-signature-ledger.md) keeps much of the workflow of [Tachyon](../../01-tachyon.md) with only hashes, signatures and proofs. But it is bare. It has one set of rules and one key for each account, and it leaves out the merging of proofs and the delivery of notes. [The recursive design](recursive-design-specification.md), which checks sums and signatures inside hash-based proofs that anyone can merge, needs much more. This page adds merging, upgrades, cached history, shared accounts and encrypted memos, and carries the theorems over.

The theorems on integrity survive, if upgrades are trusted and each accepted proof can be traced back to the steps that made it. The main reason is that a merge only splits and joins hashes of statements that are already proved. With *ideal proofs*, which reveal only that a statement was proved, much of the privacy survives too, at a price: someone who knows two addresses may be able to tell that they belong to one account.

## 1. Summary

### A merge only rearranges hashes

The inputs and outputs of a transaction, its *actions*, are proved in groups of four. We hash the statements about each group, and let a proof vouch for a single value, the root of a tree of such hashes. It does so at an *anchor*, a digest of the chain's state.

Suppose that Alice's payment hashes to $a$ and Bob's to $b$. A *stranger*, who shares no secret with either, can verify both proofs inside a new one that vouches for $H(a,b)$. If Bob's payment is then mined separately, anyone can open $H(a,b)$ inside another proof and keep only $a$. This is a *cut*. Anyone can also *lift* a proof to a newer anchor, since each anchor commits to the recent ones. But to slip in a payment that nobody proved, the stranger would have to open one of these hashes in a second way, and that is a collision.

### Absence is cached by intervals

A note has a different nullifier in each *epoch*, a fixed run of blocks, and validators remember only two epochs. For each earlier epoch since the note's birth, the spender proves that its nullifier did not appear. An *age cap* bounds this work, and so bounds the age at which a note can be spent.

With recursion, a wallet can do the work as it goes. For a note born in epoch 3, it proves absence from epochs 3 to 6 and keeps the proof as a *cache*. Later it proves absence from epochs 7 and 8, and joins the two intervals. A spend proved for epoch 9 now cites one fact in place of six Merkle paths. A *sync service* can do the searching without the note's key: it proves that some listed values are absent, and the wallet proves that they are its nullifiers.

### A large quorum continues in the next group

Suppose that an account needs three of its four keys, while a group's circuit has room for two signatures. Two groups have room enough, but their proofs are separate, and nobody must be counted in both.

Number the account's *seats*, the positions in its list of keys, from 0 to 3, and let seats 0, 2 and 3 sign. Each group already publishes a hash, its *descriptor*, which the next group's proof can open. The first group hides the bound 2 in its descriptor, and checks signatures from two different seats up to that bound, 0 and 2. The second opens the same bound and checks a signature from a seat above it, 3. So the three seats are distinct, and neither they nor the bound are published. Section 3 has this and three other ways to count signers.

### The device checks the memo

An account's seed lives on a *device*, which displays a payment and signs it on the user's approval. An untrusted computer, the *host*, prepares payments and proves them. A payee learns of a note from an encrypted memo, so a host that garbled the memo could strand the note. Our device therefore checks the memo against the outputs before it signs. Each way of reading the memo also passes through a mask that hashes a note commitment or a descriptor, which ties the memo to its transaction.

### What we prove

We assume that each accepted proof comes with a *derivation*, the list of steps and witnesses behind it. Such extraction is the usual assumption for recursive proofs ([Chapter 7](../../07-recursion.md)), and this page shows what the ledger gains from it. We take the *transparent pool*, Zcash's public coins, to be ideal. Keys are unforgeable, and are derived by a PRF from independent uniform seeds that are used for nothing else. Attackers are classical, with one exception below. The following then hold on any one chain, unless the attacker finds a hash collision, a preimage of zero, or a preimage of the public constant that the proofs use for simulation (Section 2).

- **Supply integrity and pruning.** No value is created, no note is spent twice or burned by someone else, no note's nonce repeats, and a validator's shielded state is bounded. This holds across upgrades that choose among the rules stated here, and that keep the hash and the basic constants (Theorem 8).
- **Spend authority.** A note moves only if each of a threshold of its account's seats either approved a true display of the payment or has a key that is not secure (Theorem 9). We count seats, and one device may fill two. If two transactions were approved with the same input on display, at most one is mined (Corollary 5).
- **Delivery.** Once an approved transaction is mined, each output that the device displayed with a genuine address can be found from the payee's keys and the chain, whatever the host did. The payee must know the memo version, and we assume that the KEM is correct even on randomness that the host influences (Theorem 10).
- **Spendability.** A found, unspent note has a spend that passes the shielded pool's rules, alone in a block. It can be made from the seeds of a threshold of enrolled seats, an archive of the chain and the account's *roster* (its public keys and, if it is shared, a secret part from every member). This needs signers that answer correctly, complete proofs of our steps, upgrades that meet the conditions of Section 4, and either caches or a note within the age cap (Theorem 11).

For privacy we take ideal proofs and a random oracle, and at first leave memos public. Much as in the base ledger, all that the attacker sees in our model can be simulated from an explicit list of leaks. Two sequences of payments also remain indistinguishable, even under malicious merging (Theorem 12). The two must have the same public data, and wallets must accept and refuse alike in both, on validated chains and with inputs that are not too old. They must reveal no honest key or witness, and repeat no randomness or nullifier. With $2^{40}$ honest hashes, our bound on the advantage is $2^{-55}$ for $2^{100}$ hash answers and other values in play, and is vacuous for $2^{128}$.

Indistinguishability extends to encrypted memos, even if some accounts reveal all their incoming viewing keys at the start (Theorem 13). The bound gains terms for the KEM, which needs the properties listed in Section 5. Payees' keys must give unpredictable ciphertexts, as those from key generation do; a small change to the memo removes this condition. Theorem 14, in [the supplement](recursive-pruned-ledger-privacy.md), replaces the oracle by PRF, preimage and collision assumptions, provided that a note is opened to the attacker right after it is planned or never. It also covers quantum attackers whose moves are classical, if its assumptions hold against them. [The privacy and liveness proofs](../zero-knowledge/recursive-privacy-liveness.md) have all three in full: Theorem 12 as Theorems A and B, and Theorems 13 and 14 as Theorem D with Corollary D1.

### Where it stops

The recursive design never signs a public memo, so only Theorems 13 and 14 treat its privacy with memos included. They are about this model's wallets, and they leave out delegated proving, corruption, malicious members of an account, replayed randomness, sync services, notes minted to honest wallets, payee keys crafted to repeat ciphertexts, and other viewing keys. The addresses of an account share a few KEM keys, so we lose [unlinkability of known addresses](../../goals.md#r20).

Upgrades are trusted, since an upgrade could name any circuit. We do not model retries, wallet state or the founding of a shared account, which has faults of its own (Appendix I of [the specification](recursive-design-specification.md)). The sixteen relations that the specification's circuits prove are narrower than this model's steps. So they inherit the theorems on integrity, given extraction and correct circuits, but not Theorem 11. The circuits of the either-order option are tied to this model by a separate argument (Section 3). Section 6 has the tests, the weak points of the rules, the Lean proofs and the credit for prior work.

## 2. Rows, stamps and history

### The base ledger in brief

Notation, games and numbering continue those of the base ledger. Lemmas 1 to 7, Theorems 1 to 6, Proposition 1 and Corollaries 1 to 3 are there, and Corollary 4 and Theorem 7 are in [the base ledger's supplement](hash-signature-ledger-games.md). Our statements are read with the conventions and assumptions of [the safety statements](recursive-safety-statements.md), whose Sections 2 and 3 restate Theorems 8 to 11. Appendix A lists what changes from the base ledger.

A *word* has 256 bits, and a *call* is a hash $H_t$ with its tag $t$ and its arguments. A list of calls is *clean* if distinct calls have distinct, nonzero values, and otherwise it exhibits a *break*. On a clean list, a value fixes its tag and arguments. The list $\mathcal{D}$ holds the calls that compute whatever a statement names. Here it gains the validators' calls on anchors, mints and stamps, and the calls of the steps, rosters, enrollments, runs, address strings and scans defined below. A call is *listed* if it is in $\mathcal{D}$. Lemmas assume that $\mathcal{D}$ is clean, and theorems hold up to a break on it.

A note has a commitment $\mathrm{cm}$, a public *nonce* $\psi$ and a key $\mathrm{mk}$, which gives its nullifier $`\mathrm{nf}_f`$ for each epoch $f$. A *mint* is a note that the transparent pool makes in the clear, with nonce $`H_{\mathrm{mint}}(\mathrm{id})`$ for an identifier $\mathrm{id}$ that no other mint has (Part 2, step 3 of the base ledger's supplement).

A transaction's $`n\le n_{\mathrm{max}}`$ actions fill $c$ groups of $C$, with descriptors $`A_0,\ldots,A_{c-1}`$. Indices are taken modulo $c$, so the groups form a *ring*. The signed part of a transaction is its *effecting data*, with digest $\mathrm{tx}$. These include the descriptors, the memo, the value $\mathrm{vb}$ that leaves the shielded pool, the identifier $\mathrm{id}$ of a transparent input (or 0) and further transparent data $\mathrm{ext}$. A *version* of the transaction adds a fee, a chain length $\ell$, an epoch $e$ and a *pair* of words for each action. For a spend, the pair is $`(\mathrm{nf}_e,\mathrm{nf}_{e+1})`$.

An epoch has $E$ blocks. The words recorded in epoch $f$ form a set $F_f$, kept as a sorted Merkle tree, the *epoch tree*. The first $\ell$ blocks have an anchor $`\mathrm{an}_{\ell}`$, the hash of three words: an epoch $e=\mathrm{ep}(\ell)$, the root of the tree of notes, and a root $`\mathrm{hist}=\mathrm{hist}_e`$ over the trees of the epochs before $e$. The anchor's epoch trails the chain's by a *lag* of $`L<E`$ blocks. A *read* of a word at $f$ is a path under $\mathrm{hist}$ that shows the word to be absent from $F_f$.

| Rules | Checked by | What they ask |
|-|-|-|
| V1 to V8 | the value statement $V_j$ of group $j$ | V1 opens the anchor. V2 to V5 open $`A_{j-1}`$ and $A_j$, and check the running sum, the source of nonces, the fee and a last epoch $\bar{e}$. V6 computes the pairs. V7 finds each input and its birth epoch $b$. V8 reads its nullifiers for $`b\le f<e`$, within the age cap of $K$ reads per group. |
| S1 to S3 | the signature statement $S_j$ | S1 opens $A_j$ to a blind $\gamma$ and blinded copies $\mathrm{ak}$ of the account key $\mathrm{avk}$. S2 puts $j$ in a *range* $[\mathrm{lo},\mathrm{hi})$. S3 verifies a signature on $\mathrm{msg}$, the hash of $\mathrm{tx}$ and that range. |
| N1 to N6 | validators, in block $h$ of epoch $y$ | N1 checks counts. N2 asks that $\ell\le h$ and $y-1\le e\le\mathrm{ep}(\ell)$. N3 and N4 refuse repeated words, N5 asks for proofs, and N6 consults the transparent pool. |
| D1, D2 | the device | D1 recomputes the descriptors of the range from the notes on display, each with $`\gamma=H_{\mathrm{rng}}(\zeta,\mathrm{lo},\mathrm{hi})`$ for a blind $\zeta$. D2 bounds $\mathrm{net}$, the range's inputs less its outputs and less the value $w$ of its fee note, if any. |

A *run* of a device is a request that passes its checks and that the user approves. The fee is taken out of one change note, the *fee note*, which is not an action and is worth $w$ before the fee.

### Upgrades

The rules in force are read from a *table*, which lists *rows* by first height, starting at 0. Each block is judged under its row. A row has its own *branch number* $\mathrm{br}$, and its own $C$, $`n_{\mathrm{max}}`$, $K$ and bound $\nu$ on a block's leaves, within the base ledger's inequalities. It also has a *mode* of counting signers, with $\lambda\ge 1$ *slots* for signatures per group, a largest threshold $`\mathrm{thr}_{\mathrm{max}}`$, memo versions and caps.

All rows share $E$, which is a power of 2, and $L$, the largest value $M$, the tags, and the signers of messages and of tokens (Section 3). They share the depths of trees, except that the specification's 4-ary epoch trees may grow deeper. Tags no longer fix the other parameters. Any row that a device knows is the same as the validators'. We take our constants from the recursive design: $C=4$, $E=4096$, $L=511$ and $K=16384$.

The effecting data gain $\mathrm{br}$ and an *expiry* height $\mathrm{ex}$, and validators gain two rules.

- **N7.** $\mathrm{br}$ is that of the block's row, and $h\le\mathrm{ex}$ unless $\mathrm{ex}=0$.
- **N8.** The block passes tests of sizes, caps and ordering by $\mathrm{tx}$, which read that block alone. Its net outflow $\sum(\mathrm{vb}+\mathrm{fee})$ is at most the pool balance.

### Lifts

Payments are proved at different anchors, and a merge needs a common one. So the anchor gains a fourth word, which V1 also opens. For $\ell=0$ it is 0. Otherwise it hashes two trees of depth $\log_2 E+1$, one over all the anchors of epoch $\mathrm{ep}(\ell)-1$ and one over the earlier anchors of epoch $\mathrm{ep}(\ell)$. A *lift* from $\mathrm{an}'$ to $\mathrm{an}$ opens $\mathrm{an}$ and climbs from $\mathrm{an}'$ to its fourth word, by a path of $\log_2 E+2$ steps. One anchor *reaches* another if zero or more lifts lead from the first to the second.

**Lemma 8 (lifts).** A lift from $\mathrm{an}'\ne 0$ to $`\mathrm{an}_{\ell}`$ has $`\mathrm{an}'=\mathrm{an}_{\ell'}`$ for some $`\ell'<\ell`$. A lift from $`\mathrm{an}_{\ell'}`$ to $`\mathrm{an}_{\ell}`$ exists if $`\ell'<\ell`$ and $\mathrm{ep}(\ell')\ge\mathrm{ep}(\ell)-1$.

*Proof.* Descend from $`\mathrm{an}_{\ell}`$ as in Lemma 1. At each level the path and the true tree have equal values, and so equal arguments. For existence, an epoch has at most $E+L+1\le 2E$ anchors, so they all fit in its tree. ∎

### Stamps and derivations

Group $j$ has two *items*, the hashes of its statements. The item $`\mathsf{v}_j`$ is $H_V$ of the instance of $V_j$ without its anchor, so that a lift leaves it unchanged. The other is $`\mathsf{s}_j=H_S(A_j,\mathrm{tx},j,A_{j-1})`$. A *join* is $`H_{\mathrm{jn}}`$ or $`H_{\mathrm{ls}}`$ of two words. The *digest* of a version is a tree of $\mathrm{jn}$-joins over all of its items, $`\mathsf{v}_0,\mathsf{s}_0,\mathsf{v}_1,\ldots`$

A *stamp*, a proof with what it covers, lists versions under one $\ell$, which N2 takes as theirs. Validators compute its *root* $`H_{\mathrm{it}}(\mathrm{wd},\mathrm{an}_{\ell})`$. For a single version, $\mathrm{wd}$ is its digest. Otherwise $\mathrm{wd}$ is the chain of $\mathrm{ls}$-joins, starting from 0, over all the digests.

We model the proof as a *derivation*, a finite list of steps, each of which has earlier outputs as its children. Besides the steps on caches, which come below, there are four kinds.

- *Pay* outputs $`H_{\mathrm{it}}(\mathsf{v},\mathrm{an})`$, given a witness of V1 to V8 for that instance at $\mathrm{an}$.
- *Val* does the same with a cache in place of V8.
- *Mix* opens each child as $`H_{\mathrm{it}}(\mathrm{wd}_i,\mathrm{an}_i)`$, where $`\mathrm{an}_i`$ is $\mathrm{an}$, is 0 or has a lift to $\mathrm{an}$. It outputs $`H_{\mathrm{it}}(\mathrm{wd},\mathrm{an})`$ for a word $\mathrm{wd}$ that it *takes*.
- *Copy* outputs 0 or the output of a child.

A mix step may take 0, each $`\mathrm{wd}_i`$, a join of taken words, or an argument of a taken join. That covers lifts, merges and cuts. Signatures enter here too: given a witness, the step may take an *authority word*, which is an item $\mathsf{s}$ or one of the words $\mathrm{ok}$, $`H_{\mathrm{dl}}`$ and $`H_{\mathrm{dr}}`$ of Section 3. A child whose $`\mathrm{wd}_i`$ opens as an $\mathrm{ok}$ may have any anchor. In place of N5, validators ask the following.

- **N5′.** Each version lies in a stamp whose root is output by a derivation, made only of steps of the block's row.

In the recursive design, only the row's verifier key keeps out the steps of other rows. The circuits also accept a preimage of a fixed constant in place of a witness. This *simulation trapdoor* is the technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010) ([Chapter 8](../../08-zero-knowledge.md)). Whoever found a preimage could forge proofs, so we count one as a break. But the constant is a 64-byte hash of the chain's identifier, and a preimage must have 32 bytes. If that hash behaves like a random function, there is almost surely none to find.

To say that nothing unproved gets into a root, fix a derivation. The words *true at* $\mathrm{an}$ form the least set that contains:

- 0, and each listed join of true words;
- each listed authority word that has a witness for the row's mode, made of listed calls and of slots and tokens from the derivation's steps;
- each item $\mathsf{v}$ that has a pay or val step at an anchor that reaches $\mathrm{an}$, by lifts whose calls are listed.

**Lemma 9 (roots).** If a derivation outputs $`H_{\mathrm{it}}(\mathrm{wd},\mathrm{an})`$, then $\mathrm{wd}$ is true at $\mathrm{an}$. If the value of a listed call is true, then it is true by the clause for that call's tag, applied to that call's arguments.

*Proof.* A true word is 0 or the value of a call in $\mathcal{D}$, and the value fixes tag and arguments. This is the second claim. In particular, the arguments of a true join are true.

We prove the first by induction on the steps, jointly with Lemma 11(c), which supplies the witnesses of $\mathrm{ok}$ words. It holds for pay and val by definition, and a copy outputs no new hash value. In a mix step, each $`\mathrm{wd}_i`$ is true at $`\mathrm{an}_i`$, and we need it to be true at $\mathrm{an}$. Only the clause for $\mathsf{v}$ reads the anchor, so an $\mathrm{ok}$ is true at all anchors or at none. A lift just adds to the lifts in that clause. No $\mathsf{v}$ is true at 0, because V1 and lifts both open their anchor as the value of a call, so a word that is true at 0 is true everywhere. Finally, each way of taking a word from true words, or on a witness, gives a true word. ∎

The recursive design's circuits prove [sixteen relations](../recursion/self-verifying-proof-relations.md), whose only mode is Cy. (Its option for Eo has a registry of its own; Section 3 has both modes.) Each relation is a case of the steps above or of the steps on caches; Part D of [the supplement on ideal twins of the proof cycle](../recursion/proof-cycle-twins-census.md) proves the match, given that the constraints express the relations. For this, $\mathcal{D}$ gains the hashes of the headers and ports through which a proof shares values with its parent, and we assume extraction for any inner proof of history or from a service. The relations are narrower than our steps. So they inherit Lemmas 9 and 10, but not the claim of Theorem 11 that honest code meets N5′.

### Caches

Caches serve the design's optional *channel wallet*, which relies on its files (Appendix A of the specification). But in a row that has their steps anyone can use them, so supply integrity rests on them.

Write $`\mathrm{nf}_f=\varphi(\chi,f)`$, where $\chi$ is a function of $\mathrm{mk}$. Here $\chi=\mathrm{mk}$, and in the recursive design it is a chaining value of the hash. A *sweep* from $f_0$ under $(e,\mathrm{hist})$ is a read of a word $q_f$ at each $`f_0\le f<e`$. In the specification's epoch trees it is a sequence of records, descending from $\mathrm{hist}$, that name their epochs. We need one property of sweeps.

- **(R)** Under the root $`\mathrm{hist}_e`$ of a chain whose versions meet N1 and V6, a sweep reads each $f$ with $`f_0\le f<e`$ once, and $q_f\notin F_f$.

For the base ledger's epoch trees, this is the proof of Lemma 5(b). For the specification's, it comes from Lemma 3 of [proving non-spend over pruned epochs](../sets/pruned-epoch-nonspend.md), as in Part 2, step 7 of the base ledger's supplement.

A *fact* is one of two claims, each hashed under its own tag. The fact $\mathrm{un}(f_0,f_1,\chi)$ claims that the nullifiers of $\chi$ are absent from the epochs in $[f_0,f_1)$. A service does not know $\chi$, so its fact $\mathrm{sv}(f_0,f_1,\omega)$ makes that claim of the words $q_f$ that hash to $\omega$. They are hashed in a *trail* $`\omega_f=H_{\mathrm{tr}}(\omega_{f+1},q_f,f)`$, which runs downward from any start. In the design's relations, trails start from one fixed word and $\omega$ keys the hash, so that "clean" there ranges over keys too.

A *cache* is $`H_{\mathrm{cr}}(\mathrm{an}^{-},\mathrm{an},T)`$, where $T$ is a tree of fixed depth over facts and zeros. The facts concern the chain of $\mathrm{an}$. An older cache can be joined to this one only at one of its two anchors, which keeps out facts from another fork. Four steps make caches (hs, hv, bd and up among the sixteen relations), and val uses one.

- *Sync* opens $\mathrm{an}$ to $(e,\mathrm{hist})$ and shows that $\mathrm{an}^{-}$ reaches it. It gives $\mathrm{un}(f_0,e,\chi)$ for a sweep of the words $\varphi(\chi,f)$ from $f_0$ under $(e,\mathrm{hist})$.
- *Serve* does the same with no key. It gives $`\mathrm{sv}(f_0,e,\omega_{f_0})`$ for such a sweep of any words, with their trail.
- *Bind* keeps its child's anchors. It turns $\mathrm{sv}(f_0,f_1,\omega)$ into $\mathrm{un}(f_0,f_1,\chi)$ if a trail of the words $\varphi(\chi,f)$ over $[f_0,f_1)$ ends in $\omega$.
- *Update* has a new and an old child, where the old one's $\mathrm{an}$ is either anchor of the new one. It keeps the new $\mathrm{an}$, and its $\mathrm{an}^{-}$ is that same word or the old $\mathrm{an}^{-}$. It copies facts, or joins an old $\mathrm{un}(f_0,f_1,\chi)$ and a new $`\mathrm{un}(f'_0,f'_1,\chi)`$ with $`f'_0\le f_1`$ into $`\mathrm{un}(f_0,f'_1,\chi)`$.
- In *val*, the child's $\mathrm{an}$ reaches the step's own anchor. Each spend with $`b<e`$ has a fact $\mathrm{un}(f_0,e,\chi)$ under the child's $T$, for its own $\chi$ and with $f_0\le b$.

**Lemma 10 (caches).** Let the versions of a chain meet N1 and V6, and let a derived cache have $`\mathrm{an}=\mathrm{an}_{\ell}`$. Then its $\mathrm{an}^{-}$ is an anchor of the chain or 0 (an empty leaf). Each of its facts $\mathrm{un}(f_0,f_1,\chi)$ has $\varphi(\chi,f)\notin F_f$ on $[f_0,f_1)$. In each fact $\mathrm{sv}(f_0,f_1,\omega)$, the word $\omega$ ends a listed trail over $[f_0,f_1)$ with $q_f\notin F_f$. So Lemma 5(b) holds for val: at an anchor of the chain, each spend has $`\mathrm{nf}_f\notin F_f`$ for $`b\le f<e`$.

*Proof.* We use induction on the steps. Every cache has $\mathrm{an}\ne 0$, and a fact read under $T$ was put there by a step, as in Lemma 1. For sync and serve, (R) gives the facts, and Lemma 8, applied down the lifts, gives the claim on $\mathrm{an}^{-}$. In update, the old $\mathrm{an}$ is an anchor of the new child and is not 0, so it lies on the chain. The facts of both children therefore hold, and intervals that meet can be joined. In bind, two trails of one length end in one value, so they agree step by step. Copies add nothing. In val, Lemma 8 puts the child's anchor on the chain. ∎

### Supply integrity

The base ledger's theorems are about chains with witnesses. Here we call a block or chain *witnessed* if it is accepted and each group $j$ of a version in block $h$ has two things. It passes the mode of the block's row (Section 3), and it has a pay or val step, in a derivation of that row, at some anchor $`\mathrm{an}_{\ell_j}`$ with $\ell_j\le h$.

**Theorem 8 (supply integrity carries over).**

- (a) A block that meets N2 and N5′ has such witnesses, which can be read from the derivations of N5′.
- (b) On witnessed chains, under any table, these results of the base ledger hold: Lemmas 2 to 6, Theorem 1 (supply integrity) and the remark after it on covering credited notes, Theorem 2 (no shared nullifiers, burning or preemption) and Corollary 4(a) to (d) (no visible failures). Mints count as made notes, and in the pool balance.
- (c) Theorem 4 (pruning) holds with the largest $\nu$ of the table and $O(\log E)$ more words of state.

*Proof.* (a) By Lemma 9, the stamp's $\mathrm{wd}$ is true at $`\mathrm{an}_{\ell}`$, and so is every word under it, down to the items. An item fixes its instance. So each group passes the mode and has a pay or val step at an anchor that reaches $`\mathrm{an}_{\ell}`$, and Lemma 8 gives $\ell_j\le\ell\le h$.

(b) We check what the base ledger's proofs use. All versions meet V6, so (R) and Lemma 10 give absence. In a block of epoch $y$, V1 gives $e=\mathrm{ep}(\ell_j)\le y$, and N2 gives $y-1\le e$. Rows may differ in $C$, but a value fixes the number of its arguments, so the unique openings of Lemma 2 hold across rows. Lemma 3 concerns one version, and so one row. A mint's nonce has a tag of its own. The rest reads only the shared parameters, and never $K$, N7, N8 or a mode.

(c) Roots, N7 and N8 are computed from the block, the table, the anchors that a validator holds and the pool balance. The fourth word needs the root of the last epoch's anchors, and one word for each level of the growing tree. ∎

Part (b) does not care how the witnesses were found. So it also serves the design's *bounded-depth variant* (Section 8 of [the end-to-end analysis](recursive-design-end-to-end.md)), whose block proof has a fixed depth and picks anchors from a list. It serves *compact archives* too, which skip N8 and prove old versions anew at anchors with $\ell\le h$. That bound is needed. Without it, a note can be spent before its birth and again afterward, as [an attack on our model](../../code/systems/recursive-pruned-ledger/rule_attacks.py) shows.

## 3. Spend authority

A shared account should spend only when enough of its members agree, without showing who they are. We make the account key a hash of a threshold and a tree of the members' keys, and count signers inside the proof. There are several ways to count, and an upgrade may switch between them. So we show that they all guarantee the same thing (Lemma 11), and derive spend authority from that.

### Accounts

A device's seed has two children, $s_1$ and $s_2$. For each *type* of account, single or shared, and each *label*, the device derives two keys. The secret $`\mathrm{sk}=H_{\mathrm{acc}}(s_1,\mathrm{type},\mathrm{label})`$ gives a signing key $r$, with public key $\mathrm{vk}$. A PRF of the type and label under $s_2$ gives a secret $\mathrm{ask}$ and the *token key* $`\mathrm{tk}=H_{\mathrm{tk}}(\mathrm{ask})`$, which only the either-order mode below opens.

An account is described by its *roster*. This has a label, transparent keys with digest $\mathrm{lz}$ (0 if there are none), a *threshold* $\mathrm{thr}$ and up to 16 seats, each with keys $(\mathrm{vk},\mathrm{tk})$. Let $\mathrm{kr}$ be the root of the tree of depth 4 over the leaves $`H_{\mathrm{lf}}(\mathrm{vk},\mathrm{tk})`$. The account key is

```math
\mathrm{avk}=H_{\mathrm{pol}}(\mathrm{thr},\mathrm{kr},H_{\mathrm{hv}}(\mathrm{vr})),
```

where $\mathrm{vr}$ is the secret from which hosts derive addresses and viewing keys. A single account has one seat, $\mathrm{thr}=1$, a label below 8, and $\mathrm{vr}$ derived from $\mathrm{sk}$. In a shared account the roster also holds a secret *part* for each seat, a hash of that member's $s_1$ with the label, $\mathrm{lz}$, $\mathrm{thr}$ and all the leaves. Then $`\mathrm{vr}=H_{\mathrm{vr}}(\mathrm{label},\mathrm{lz},\mathrm{parts})`$.

A device checks a roster once, when it *enrolls* it. It enrolls a single account only as its own seed gives it, and a shared one only if:

- $\mathrm{thr}$ is at least 2, and at most the number of members and every row's $`\mathrm{thr}_{\mathrm{max}}`$;
- the $\mathrm{vk}$ are strictly increasing, the $\mathrm{tk}$ are distinct, and $\mathrm{lz}$ opens;
- its own keys for that label, and its own part, are in one seat.

A device that knows only some rows tests those, and must know the first. So a later row that raises $`\mathrm{thr}_{\mathrm{max}}`$ admits no larger quorum. If the tests pass, the device returns a MAC, under a key from $s_1$, on $\mathrm{avk}$, the type, the label, its seat and its $\mathrm{vk}$. The host presents the MAC with each request, so the device need not store the roster.

### Four ways to count signers

The row's mode replaces the signature check S3. Every mode opens $\mathrm{avk}$, to $\mathrm{thr}$ and $\mathrm{kr}$. A slot holds keys $(\mathrm{vk},\mathrm{tk})$ and a path of 4 steps, whose bits spell its seat. It is *seated* if its leaf climbs to $\mathrm{kr}$, and *signed* if it holds a signature on $\mathrm{msg}$ under $\mathrm{vk}$. An account is *wide* if $\mathrm{thr}>\lambda$, so that its signers do not fit in one group. "Increase" always means strictly.

**Qu (quorum)** counts within one group. The account is not wide, all $\lambda$ slots are seated and signed, and the seats of the first $\mathrm{thr}$ slots increase. The spare slots may repeat a signer.

**Sp (spread)** is the mode of the example in Section 1. It accepts what Qu accepts. It also accepts a wide account if all $\lambda$ slots are seated and signed and W1 to W3 hold.

To state these, give slot $`i<\lambda`$ of group $j$ the number $\lambda j+i$. A hidden seat number, the *bound* $\mathrm{bd}$, separates the signers of group $j$ from those of group $j+1$. It is hashed into the descriptor's blind $\gamma$. For a further blind $\vartheta$, put

```math
\Gamma(\vartheta,j,\mathrm{bd})=H_{\mathrm{rng}}(H_{\mathrm{spr}}(\vartheta,j,\mathrm{bd},\lambda),\mathrm{lo},\mathrm{hi}).
```

- **W1.** $\gamma=\Gamma(\vartheta,j,\mathrm{bd})$. The previous descriptor $`A_{j-1}`$ opens with first key $`H_{\mathrm{ak}}(\mathrm{avk},\beta')`$ and with blind $\Gamma(\vartheta',j-1,\mathrm{bd}')$, where $\mathrm{hi}-1$ replaces $j-1$ in $\Gamma$ if $j=0$.
- **W2.** $`\mathrm{thr}\le\lambda\,\mathrm{hi}`$.
- **W3.** Among the group's slots with numbers below $\mathrm{thr}$, the seats increase. If $j>0$, the first of them exceeds $\mathrm{bd}'$. If $`\lambda j+\lambda<\mathrm{thr}`$, the last is at most $\mathrm{bd}$.

**Cy (cycle)** is made for proofs that verify one another to any depth, and keeps a running tally from step to step. The tally is a word $`\mathrm{ok}=H_{\mathrm{ok}}(\mathrm{need},\mathrm{set},\mathrm{msg},\mathrm{avk})`$, which says how many signatures are still needed and which seats can no longer be counted.

A step opens $\mathrm{avk}$ and starts either from $(\mathrm{need},\mathrm{set})=(\mathrm{thr},\emptyset)$, with $\mathrm{thr}\ge 1$, or from a taken $\mathrm{ok}$ on the same $\mathrm{msg}$ and $\mathrm{avk}$. While $\mathrm{need}\ge 1$, a seated, signed slot whose seat is outside $\mathrm{set}$ adds that seat to $\mathrm{set}$ and lowers $\mathrm{need}$ by 1. The set may also grow without a signature. The step takes the resulting $\mathrm{ok}$. In this mode, $S_j$ consists of S1, S2 and a taken $\mathrm{ok}$ with $\mathrm{need}=0$ on that $\mathrm{msg}$ and $\mathrm{avk}$.

In these three modes, a mix step takes the item $`\mathsf{s}_j`$ on a witness of $S_j$. That witness rests on the signatures, so the host has to wait for them.

**Eo (either order)** aims at [signing and proving in either order](../../goals.md#r6): once $\mathrm{tx}$ is fixed, the host can prove without waiting for one of the devices. It uses a hash in place of a rerandomized key, as in [one signer's proof per payment](../signing/signer-proof-payments.md). The payment publishes a blinded key $\mathrm{ot}$. The host proves that $\mathrm{ot}$ blinds a key of the roster, the device signs under $\mathrm{ot}$, and the two need not meet until a later merge.

A *token* is such a signature. Its public key is $`H_{\mathrm{ot}}(\eta,\mathrm{tk})`$, for a blind $\eta$, and it proves knowledge of $(\eta,\mathrm{ask})$. The message is the item $`\mathsf{s}_0`$, which fixes $\mathrm{tx}$. The stamp gives one word $\mathrm{ot}$ for each version, outside $\mathrm{tx}$. Validators compute $`\mathrm{cc}=H_{\mathrm{cc}}(\mathrm{ot},\mathsf{s}_0,c,\mathrm{cid})`$, where $\mathrm{cid}$ is a constant of the row. The host's part is a *link* on $(A_j,\mathrm{cc})$, which consists of:

- an opening of $\mathrm{cc}$, and a witness of S1 with $`\gamma=H_{\mathrm{rng}}(\zeta,0,c)`$ for a blind $\zeta$;
- $\max(1,\mathrm{thr})$ seated slots at distinct seats, each with its own $\eta$;
- for each slot, a token on $`\mathsf{s}_0`$ under its $`H_{\mathrm{ot}}(\eta,\mathrm{tk})`$, except that at most one slot may instead be *linked*, meaning that $`H_{\mathrm{ot}}(\eta,\mathrm{tk})=\mathrm{ot}`$.

A mix step takes $`H_{\mathrm{dl}}(A_j,\mathrm{cc})`$ on a link, and this word replaces $`\mathsf{s}_j`$ in the digest. It takes $`H_{\mathrm{dr}}(\mathsf{s}_0,\mathrm{ot})`$ on a token on $`\mathsf{s}_0`$ under $\mathrm{ot}$. In a block, a stamp's $\mathrm{wd}$ is always the chain of joins, even for one version, and the chain also holds each version's $`H_{\mathrm{dr}}`$. So the groups of a version pass Eo by their links and this token, all for one $\mathrm{ot}$.

Eo is an option of the recursive design, with $\lambda=16$. Appendix A of the specification asks for $\max(1,\mathrm{thr})$ distinct seats, as the link above does, and its further tests, of $\mathrm{cid}$ and of distinct words, only refuse more. The option has its own registry of 15 circuits, which the match in Section 2 does not cover. They can build a link over several steps, through working words that our derivations do not have. Lemma 1 of [the option's page](../signing/signer-proof-payments.md) takes the place of Lemma 9 there. If the circuits meet that page's assumption (F), then up to a break each extracted item $\mathsf{v}$ has a witness apart from the reads of V8, each $`H_{\mathrm{dl}}`$ has a link and each $`H_{\mathrm{dr}}`$ has a token, where a token is read as a key proof that passes the circuits' check. So a version in a block passes Eo if the paths to all its words are extracted, and then Lemma 11 and Theorem 9 apply to it. (That page's own bound on theft, its Theorem 1, asks for fewer paths.) Supply integrity for these circuits does not come from Theorem 8(a), and Section 8 of that page has its own theorem, for a test network.

All four modes end in evidence from seats. A seat *backs* group $j$ if the version's witnesses hold a signature under its $\mathrm{vk}$ on the $\mathrm{msg}$ of $S_j$. Under Eo they must instead hold an $\eta$ and a token on $`\mathsf{s}_0`$ under $`H_{\mathrm{ot}}(\eta,\mathrm{tk})`$, for its $\mathrm{tk}$.

**Lemma 11 (quorums).**

- (a) Let a version meet N1, let all its groups pass one mode with one $\lambda$, and let group $j$ open an $\mathrm{avk}$ that is named with its roster. Then $\max(1,\mathrm{thr})$ distinct seats back group $j$.
- (b) If moreover the mode is Sp and that account is wide, or the mode is Eo, then every group's $\gamma$ has the range $[0,c)$.
- (c) A taken $\mathrm{ok}$ has $\mathrm{thr}-\mathrm{need}$ seated, signed slots at distinct seats in $\mathrm{set}$. These are its witness.

*Proof.* The key $\mathrm{avk}$ fixes $\mathrm{thr}$ and $\mathrm{kr}$, and a seated slot holds the keys of its seat, as in Lemma 1. This settles Qu. Induction on the slots counted gives (c), and so settles Cy. Under Eo, $\mathrm{cc}$ opens in only one way, so every link reads the version's own $\mathrm{ot}$, $`\mathsf{s}_0`$ and $c$. The witness of $`H_{\mathrm{dr}}`$ supplies the token of the linked slot.

That leaves a wide account under Sp. By W1 and S1, group $j-1$ opens the same $\mathrm{avk}$, so it is wide too. Its $\gamma$ is opened twice, by itself and by group $j$, and the openings agree. So it has the same range, and its $\mathrm{bd}$ is group $j$'s $\mathrm{bd}'$. Continue around the ring. At group 0, S2 gives $\mathrm{lo}=0$, and the two openings of the last group's $\gamma$ give $\mathrm{hi}-1=c-1$. So all groups have one $\mathrm{msg}$, no slot number wraps around, and by W2 the slots numbered 0 to $\mathrm{thr}-1$ exist. By W3 their seats increase within each group, and also from one group to the next, where the last is at most $\mathrm{bd}$ and the first exceeds it. ∎

### The device

On a request, the device computes $\mathrm{avk}$ from $(\mathrm{thr},\mathrm{kr},\mathrm{vr})$ and tests the MAC. It looks up the row of $\mathrm{br}$, and refuses if it has none. It then checks D1 and the following. We do not model its checks of $\mathrm{ext}$.

- **D2′.** It sees the whole transaction: the range is $[0,c)$, $n=Cc$, all actions and a fee note are listed, and $\mathrm{net}=\mathrm{vb}$.
- **D3.** There is a deadline: $\mathrm{ex}\ne 0$, or some $`\bar{e}<2^{64}-1`$.
- **D4.** The quorum fits: $`\mathrm{thr}\le\mathrm{thr}_{\mathrm{max}}`$ and $\mathrm{thr}\le\lambda c$.
- **D5.** The memo passes the check of Section 4.

D2′ leaves one payer for each transaction, as in the recursive design. Proposition 2 of [the supplement](recursive-pruned-ledger-privacy.md) treats co-payers, and shows that they fund no output that none of them saw.

The device also displays $\mathrm{avk}$ and the *input names*, which are $`H_{\mathrm{nm}}(0,\mathrm{cm})`$ for each input, and $`H_{\mathrm{nm}}(\mathrm{id})`$ if $\mathrm{id}\ne 0$. A user who retries a payment can check that both attempts share a name, so that at most one of them can be mined.

On approval, the device uses the keys that the MAC names to sign $\mathrm{msg}$. Under Eo it instead computes $`\mathsf{s}_0`$, hashes a word $\eta'$ of the request with $A_0$ to get $\eta$, and returns the blinded key and the token.

A transaction without spends may use a host's *one-time key* in place of the account's (Part 2, step 4 of the base ledger's supplement). Under such a key, the device refuses spends and returns neither a signature nor a token.

### What theft requires

In the base ledger's game, the attacker plays all hosts, provers, payers and miners, sends requests to devices and may corrupt them. Here it also writes rosters, and may *strip* a key, learning one $r$ or $\mathrm{ask}$ without the seed.

A seat is *lost* for a row if its keys are not a pair that an uncorrupted device gave out, or if the key that the row's mode reads is stripped. An account is *safe* for the row if fewer than $\max(1,\mathrm{thr})$ of its seats are lost. A *forgery* is either of these:

- a MAC that an uncorrupted device accepts, on data for which it gave none;
- backing by a seat that is not lost, whose key never signed that $\mathrm{msg}$ or, under Eo, never gave a token on that $`\mathsf{s}_0`$.

**Theorem 9 (spend authority carries over, with rows mixed).** Under the row of its $\mathrm{br}$, let a version $Y$ meet N1, have a witness of V2, V3, V5 and V6 for each group, and pass the mode.

- (a) Let $\mathrm{avk}$ be named with its roster. Suppose that a spend in group $j$ shares an address $\mathrm{pk}$, a commitment or a nullifier with a note of that account, or that a run for $\mathrm{avk}$, not under a one-time key, computes $A_j$. Then, unless there is a forgery, each of $\max(1,\mathrm{thr})$ distinct seats either is lost for that row or ran on $\mathrm{tx}$ for $\mathrm{avk}$, by the key that the mode reads and with $j$ in range.
- (b) Theorem 3(b) to (f) hold, so every run on $\mathrm{tx}$ displays the truth. (Under Eo, versions with one $\mathrm{tx}$ may also differ in $\mathrm{ot}$.) A run on $\mathrm{tx}$ lists all of $Y$, so all such runs have the same key under their $\mathrm{ak}$, and Theorem 3(e), on unseen groups, is empty. No accepted chain holds $Y$ outside its row, or above a height $\mathrm{ex}\ne 0$.
- (c) A run on $\mathrm{tx}$ used the $\mathrm{vr}$ of each input's named account.

*Proof.* (a) As in the proof of Theorem 3(a), group $j$ opens $\mathrm{avk}$, so Lemma 11 gives the seats that back it. Without a forgery, each is lost or its key signed in a run. The message $\mathrm{msg}$ fixes $\mathrm{tx}$ and a range that contains $j$. Under Eo, $`\mathsf{s}_0`$ fixes $\mathrm{tx}$, and any $\gamma$ in the run's range shows that range to be whole. By D1 the run computed $A_j$, so it was for this $\mathrm{avk}$.

(b) The base ledger's proofs use D1, D2 (which D2′ implies) and the witnesses, and a descriptor's hash of its keys, $\mathrm{rk}$, fixes $C$. They use N2 only for the bound on heights in Theorem 3(c), which concerns accepted chains, where N2 holds. The further claims follow from D2′ and, on accepted chains, from N7.

(c) The key $\mathrm{avk}$ fixes $`H_{\mathrm{hv}}(\mathrm{vr})`$. ∎

Part (c) matters for delivery, since the memo's keys come from $\mathrm{vr}$. A host that spends an account's note cannot have the change encrypted under keys of its own choosing. Together, Theorems 8 and 9 give the owner's view of a whole chain.

**Corollary 5 (the owners decide).**

- (a) Corollaries 1 and 4(e), (f) hold block by block, with "safe for the row of the spending block" in place of "uncorrupted", and with some member's run. So on a witnessed chain without forgery, a safe account's note moves only after a member approves a true display that lists it.
- (b) Corollary 2, which accounts for all value outside the honest accounts, holds for accounts that are safe in all blocks. Its term $v_4$ gains the mints that are not held, which no device displayed. Ranges are whole by D2′. Own notes and void outputs (Section 4) are in the request, but on no payee line of the display.
- (c) Two different $\mathrm{tx}$ whose runs list the same input name are not both on a witnessed chain.
- (d) Unless there is a forgery, an uncorrupted device runs for a given $\mathrm{avk}$ from only one seat. It may still fill more, through its keys for other labels or through a foreign key to which its signatures can be converted. ([Our hash-based signer](../signing/recursive-hash-signer.md) admits such *mirror keys*, and their seats count as lost.)

*Proof.* (a), (b) By Theorem 9(a), a spend from a safe account has a run, which is what the base ledger's proofs need. (c) By Theorem 3(b), both transactions use the named input, against Theorem 1(c) or N6. (d) The MAC was given at enrollment. There $\mathrm{avk}$ fixes the label, and so the device's keys, and the seats' keys are distinct. ∎

It remains to bound the probability of a forgery.

**Forgery bound.** Let seeds be uniform, independent and used only here, with devices on one seed counted as one. Let all calls under a seed form one PRF, and likewise those under each of $s_1$, $s_2$, $\mathrm{sk}$ and the MAC's key. Different uses, among them transparent keys and the randomness of tokens, call these PRFs at distinct points. Then a forgery without a break has probability at most

```math
U(\epsilon_1+\epsilon'_1+8\epsilon_2+Q_m2^{-256}).
```

Here $U$ bounds the number of devices times the most pairs of type and label that the attacker asks of any one device. The term $\epsilon_2$ is the PRF advantage, and $Q_m$ counts the MACs tried, each a whole word. The terms $\epsilon_1$ and $`\epsilon'_1`$ are the advantages in forging a signature and a token, on a new message under one key. A forger of tokens is given $\mathrm{tk}$ and chooses the blinds and messages, and its advantage is also taken over the tokens' randomness.

*Proof.* Guess the key that is attacked, and replace the PRFs on the way to it by random functions. For $r$ these are under the seed, $s_1$ and $\mathrm{sk}$. For $\mathrm{ask}$ they are under the seed and $s_2$, and for the MAC under the seed, $s_1$ and the MAC's key. That makes eight replacements. The attacked key is then uniform and independent of the other key in its leaf, so a forged signature or token is a forgery against that signer alone. Each MAC tried on new data is a guess at a uniform word. ∎

## 4. Delivery and spending

Spend authority does not keep value from being lost. A payee might never learn of a note, or its owner might be unable to build a spend. We take these in turn.

For delivery, the idea is to make encryption repeatable. Suppose that Alice pays Bob. His address comes with a KEM key, and her memo has an *entry* that encrypts the note to that key. The KEM's randomness is hashed from the payment and a key of Alice's account, so her device can recompute the whole entry. It signs only if it finds that entry in the memo, and it displays a hash of the address, which Alice compares with Bob's. The memo is part of $\mathrm{tx}$, so the host cannot change it afterward.

### Keys and addresses

The KEM has algorithms Gen and Enc, which run on given randomness made of whole words, and Dec. Keys from Gen are well-formed, and Enc answers on every well-formed key. A ciphertext is *valid* under a key if it re-encrypts. Otherwise Dec answers by a PRF, under a uniform secret that belongs to that key pair and that nothing else reads.

A *memo version* is named by a word $\mathrm{par}$, one for each version number. It fixes, for all parties, the KEM and the lengths of keys, ciphertexts and texts. For each memo version, an account's $\mathrm{vr}$ gives an incoming viewing key $\mathrm{ik}$, an outgoing viewing key $\mathrm{ovk}$ and a key $\mathrm{xk}$ for change. In turn $\mathrm{ik}$ gives eight key pairs of that KEM, so a wallet tries eight keys however many addresses it has. From here on each use of $H$ has its own tag, and the memo's hashes under $\mathrm{vr}$, $\mathrm{ik}$ and $\mathrm{xk}$ also read $\mathrm{par}$.

An address has an index $k$, from which the account derives the word $\mathrm{pk}$ that goes into notes. The index holds 120 free bits, the memo version, and a bit that marks the *inner* addresses, at which an account pays itself. The hash $H(\mathrm{ik},k)$ picks the address's KEM key $\mathrm{ke}$ among the eight. A payer is given the *string* $(k,\mathrm{pk},\mathrm{at},\mathrm{ke})$, where $\mathrm{at}$ is the *address tag*, and hashes it in two steps to the *fingerprint* $\mathrm{fp}$:

```math
\mathrm{at}=H(\mathrm{ik},k,\mathrm{pk}),\qquad\mathrm{hr}=H(H(\mathrm{ke}),\mathrm{pk},\mathrm{at}),\qquad\mathrm{fp}=H(\mathrm{par},k,\mathrm{pk},\mathrm{hr}).
```

### The memo

A note is $(\mathrm{pk},v,\psi,\mathrm{rcm})$, for a value $v$ and a blind $\mathrm{rcm}$, and the output that makes it publishes the pair $(\mathrm{cm},\psi)$. Let $\mathrm{pl}$ be the position of that pair. To pay with a text, the host picks a secret word $\xi$ and computes the blind, a ciphertext $\mathrm{ct}$ and a shared secret $\mathrm{ss}$:

```math
\mathrm{rcm}=H(H(\xi,\mathrm{fp},v,H(\mathrm{text}),\mathrm{hr}),\psi),\qquad(\mathrm{ct},\mathrm{ss})=\mathsf{Enc}(\mathrm{ke};H(\mathrm{ovk},\mathrm{fp},\mathrm{cm},\mathrm{pl})).
```

Put $\mathrm{hc}=H(\mathrm{ct})$ and $\mu=H(\mathrm{ss},H(\mathrm{ke}),\mathrm{hc})$. The entry is $\mathrm{ct}$ and six fields. Each field is XORed with a *mask* $\Pi_i$, a hash with its own tag and the field's length in whole words.

| Field | Mask | Meant for |
|-|-|-|
| $k,\mathrm{pl}$ | $\Pi_1(\mu)$ | payee |
| $\mathrm{pk}$ | $\Pi_2(\mu,\mathrm{cm})$ | payee |
| $\xi$ | $\Pi_3(\mu,\mathrm{cm})$ | payee |
| $v,k,\mathrm{pl},\mathrm{text}$ | $\Pi_4(\xi,\mathrm{hc})$ | payee |
| $\mu$ | $\Pi_5(\mathrm{ovk},\mathrm{hc})$ | payer |
| $\mathrm{hr}$ | $\Pi_6(\mathrm{ovk},\mathrm{hc},\mathrm{cm})$ | payer |

The payee gets $\mu$ from $\mathrm{ct}$ and unmasks the first four in turn. The last two let the payer read the entry without the payee's key.

A sender knows the shared secret of its own entry, so the KEM does not show that it was ever given the address. The address tag does that, against senders without $\mathrm{ik}$. It binds $\mathrm{pk}$ for a reader who holds only $\mathrm{ik}$. And although addresses share KEM keys, it stops the holder of one string from making an accepted entry for another address, unless it was told that address's $\mathrm{hr}$. Having seen the other's $k$, $\mathrm{pk}$ and $\mathrm{fp}$ is not enough, because $\mathrm{rcm}$ reads $\mathrm{hr}$ as well as $\mathrm{fp}$. The proofs are in Appendix G of [the specification](recursive-design-specification.md), in hop 7 of Theorem MS and the proposition on the address tag.

Change needs no KEM. The fee note has a blind $`\mathrm{rcm}_{*}`$, a value $w$ and a $\mathrm{cap}$ on the fee. After the fee it becomes the *change*, with commitment $`\mathrm{cm}_{*}`$. The memo's *change field* is

```math
(\mathrm{rcm}_{*},w,k',v')\oplus\Pi_7(\mathrm{xk},A_{c-1}).
```

It names a fee note at the address $k'$. It also names *return notes* of value $v'$ at that address, with $\mathrm{rcm}=H(H(\mathrm{xk},k',v'),\psi)$. A payer keeps the rest of its inputs in such a note.

The whole memo is $\mathrm{par}$, the change field and $c$ entries, in increasing order of $\mathrm{hc}$. Spare entries are *fillers*, made of pseudorandom words and a ciphertext to a fresh key from Gen. Other pages call this the *eight-key memo*.

### Checking and scanning

A request to the device lists the payees, each with its string, text and $\xi$. A payee may be marked as *own*, meaning the account itself. The *own notes* are those of own payees, the return notes and the fee note. An output is *void* if $\mathrm{pk}=0=v$.

**D5.** The device checks all of the following.

- The row lists the memo version, the memo has exactly the right length, and the change field gives the fee note.
- Each output is a return note, is void, or else is the note of a payee in the request. In the last case, take the first such payee. Its KEM key is well-formed, its index has this memo version, and its entry is among those into which a reader splits the memo.
- That index is inner exactly if the payee is own, and then $\mathrm{pk}$ is the account's.
- At most four own notes have value, where the fee note's is taken as $w-\mathrm{cap}$.

The device displays one line $(\mathrm{fp},v,\mathrm{text})$ for each output that is neither void nor own, and displays no other payee.

A wallet finds its notes by *Scan*, which reads the whole entries of each mined version under the keys of its memo version. It has four kinds of trial, and *lists* the note of each trial that passes.

- *In* tries an entry under each of the eight keys. The ciphertext must be valid, and $k$ must pick this key and not be inner. With $\mathrm{cm}$ read at $\mathrm{pl}$, the unmasked $\mathrm{pk}$ must be that of $k$. The field under $\Pi_4$ must name $k$ and a pair with this $\mathrm{cm}$, and the note must give $\mathrm{cm}$.
- *Out* gets $\mu$ and $\mathrm{hr}$ from $\mathrm{ovk}$, and tests $\mathrm{cm}$ in the same way. It keeps the note if $k$ is inner and $\mathrm{pk}$ is that of $k$.
- The change field is tried on $`\mathrm{cm}_{*}`$ and on all pairs.
- A mint shows its owner as a hash $\kappa$ of $\mathrm{rcm}$ and $\mathrm{pk}$. Scan hashes an index and an $\mathrm{rcm}$ from a public word and the $\mathrm{xk}$ of any known memo version, and tests whether they give $\kappa$.

The base ledger's test *Accept* then *credits* a note at one of the account's addresses if its commitment is in the tree of notes and no pair of a mined version starts with its nullifier for that version's epoch.

**Theorem 10 (delivery against any host).** Let a $\mathrm{tx}$ on a witnessed chain have a run for $(\mathrm{avk},\mathrm{vr})$, perhaps under a one-time key, and let readers know its memo version.

- (a) Scan under these keys lists the change, and all outputs except void ones and displayed payments.
- (b) An output displayed with the $\mathrm{fp}$ of an account's address is listed by that account's Scan, unless its $\mathrm{ct}$ is not valid under the address's key or gives another $\mathrm{ss}$.
- (c) Accept credits these notes until they are spent. The inputs equal the sum of the displayed payments, the notes of (a), $\mathrm{vb}$ and the fee, and $\mathrm{fee}\le\mathrm{cap}$.

*Proof.* By Theorem 9(b), the device saw the true memo and the true notes, in their true order. It splits the memo as a reader does. Equal keys give equal masks, so unmasking returns what the device read or masked. A fingerprint fixes the memo version and the string. So if $\mathrm{ct}$ is valid and gives $\mathrm{ss}$, each of the payee's tests repeats an equation by which the device computed the entry. For (c), use the proof of Theorem 5(a), and Lemma 3(a). ∎

The host influences the randomness of Enc, since it picks $\xi$. So (b) gives delivery only if the KEM is correct on such randomness too, which we assume. A lattice KEM fails on a small share of its randomness, so the assumption is that the host finds none of it.

If $H$ is a random oracle, each new query gives uniform randomness. So $Q$ queries, the devices' included, find a failure under one of $G$ keys made from uniform randomness with probability at most $GQ\delta_1$, for the failure rate $\delta_1$ of Section 5. With the counts and the rate of ML-KEM-1024 taken there, [this is](../../code/systems/recursive-pruned-ledger/figures.out) $2^{-34.8}$. But a member of the payee's shared account can search over its part, and so over the keys. Then $G$ can grow with $Q$, and the bound reaches 1 near $Q=2^{87}$, as in Section 4 of [the fee-note channel](../wallets/fee-note-channel.md).

The displayed $\mathrm{avk}$ fixes $\mathrm{vr}$, and is an enrolled account unless a MAC is forged or the device is corrupted. If there are spends, it is their account, by Theorem 9(c). If there are none, the host picks it, so the user must compare it. The host can then also sign the same groups under another memo, with its one-time key. All that stops this is that the owner of the transparent input $\mathrm{id}$ must approve $\mathrm{tx}$.

Two entries can give one note. A wallet therefore counts each $\mathrm{cm}$ once, and only if Accept credits it. By Theorem 1(f), the pool balance then covers all that it counts.

### Spending

A wide account needs enough groups to hold its signers, and a careless upgrade could leave it with no way to spend. We now show that honest code can spend a found note, under conditions on upgrades that exclude this.

A *plan* is a payment laid out for approval. As in the base ledger, the host's function Plan makes it from a description $\mathrm{req}$ and a fresh word $z$. All its random choices are *seeded words*, hashed from $z$, $\mathrm{req}$ and a key $\mathrm{hk}$ that comes from $\mathrm{vr}$. The function Prove turns a plan into a version, for a chain length $\ell$ and a fee.

Take $i$ inputs and $m$ payees whose strings pass D5's tests, for one memo version of the row. (We apply the tests on the key and the index even if $\mathrm{pk}=0=v$.) Plan adds one return note, puts $w=\mathrm{cap}$, and fills up

```math
c=\max\bigl(m,\lceil(i+m+1)/C\rceil,\lceil\mathrm{thr}/\lambda\rceil\bigr)
```

groups with void outputs. The three terms make room for the entries, the actions and the signers. With $C=4$, a single account pays one payee from two inputs in one group.

Seeded words give each $\xi$, the fillers, the inner index $k'$, $\vartheta$, $\eta'$ and the host's keys, and the index, address tag and KEM key of each own payee. For a wide account, $\mathrm{req}$ holds bounds for some $\mathrm{thr}$ signers: $`\mathrm{bd}_j`$ is the seat in slot number $\lambda j+\lambda-1$, if there is one. Under Eo, $\mathrm{ot}$ blinds the key of a single account's device, or else a key of the host.

In the base ledger, a plan with its $\ell$ and fee is *due* in block $h$ if $`\ell\le h<(e+2)E`$ for $e=\mathrm{ep}(\ell)\le\bar{e}$, the fee is within the cap, and $\mathrm{id}$ is 0 or unused. Its inputs must be credited, lie in blocks below $\ell$ and be within the age cap. Here we also ask for N7, for the sizes of N8 and, if $i>0$, for runs by $\mathrm{thr}$ seats that *fit*. Any seats fit, except that a wide account's must meet W3 in increasing order, and a linked one must run on the plan's $\eta'$. In a row with the cache steps, Prove uses val with caches of $C$ facts, and there is no age cap.

A table is *sound* if:

- rows are only added, and epoch trees fit their depth;
- $`\mathrm{thr}_{\mathrm{max}}`$ is at least 1, never falls, and equals $\lambda$ except under Sp (the test that the recursive design's devices make also exempts Eo);
- each row has a memo version, and its $`n_{\mathrm{max}}`$, sizes and caps admit these plans for $i=1$, $m=0$ and every $`\mathrm{thr}\le\mathrm{thr}_{\mathrm{max}}`$.

**Theorem 11 (spendability).** Take a sound table and the hypotheses of Theorem 5: a witnessed chain with room for another block, a correct signer of messages, and complete proofs of all steps. Under Eo, let the plan's own tokens verify. A signer of tokens may refuse, and hypothesis (F′) of [the option's page](../signing/signer-proof-payments.md) bounds the probability by $\beta$ for each token on fresh randomness.

- (a) Enrolled devices that know the row accept each plan that meets D3 and D5's count of own notes. Theorem 5(b) and (c) hold, also for N5′ and the test of the pool balance, wherever N7 and the tests of order, sizes and caps pass. So one set of signatures serves for every $\ell$ and fee at which the plan is due. Under Eo, only $`H_{\mathrm{dr}}`$ has to wait for a linked device.
- (b) Let $`56<E-L`$. By default, a wallet that sees $`\ell^{*}\ge 18`$ blocks takes $`\ell=8\lfloor(\ell^{*}-10)/8\rfloor`$, $\mathrm{ex}=\ell+56$ and $\bar{e}=2^{64}-1$. Its version meets N2 at all $`\ell^{*}\le h\le\mathrm{ex}`$, which is 40 to 47 heights. At most one lift takes it to $16\lfloor h/16\rfloor$, where policy anchors a block's stamps.
- (c) On a chain of $h$ blocks, let Scan list and Accept credit a note born in epoch $b$. Suppose that $\mathrm{ep}(h)\le b+K$, or that the row has the cache steps. From the roster, the seeds of $\mathrm{thr}$ enrolled seats, the table and the chain, honest code computes a spend of the note, with its steps, that passes all rules but N6 when alone in block $h$.

*Proof.* (a) D1, D2′ and D4 hold by construction. For D5, the words $\xi$ differ, so a note fits only its own payee, and $m\le c$ leaves room for every entry. For Qu and Sp, sort the signers and repeat the last; the planned ones meet W3. Cy and Eo take them in any order. Plans with $i=0$ use the host's keys. Mix steps join the items. For the test of the pool balance, recall that Theorem 8(b) does not read N8. So the inputs of the block are distinct notes, made and unspent before it. They cover its outflow by Theorem 1(a), and the pool balance covers them by Theorem 1(f).

(b) By Theorem 5(c), N2 holds for at least $E-L$ heights from $\ell$, which is 3,585 with our constants. One of $\ell$ and $\ell+8$ is a multiple of 16, and $h\ge\ell+10$, so $\ell\le 16\lfloor h/16\rfloor$. Lemma 8 gives the lift, since $\mathrm{ep}(h)\le e+1$.

(c) In a sound table $`\mathrm{thr}\le\mathrm{thr}_{\mathrm{max}}`$ stays true, so the seeds can enroll again. Plan one spend at $\ell=h$, all of it to the return note, with $\mathrm{cap}=0$, $\mathrm{ex}=h$ and $\bar{e}=\mathrm{ep}(h)$. To build a cache, go through the epochs from $b+1$ to $e$. At the first anchor of each, sync one epoch, with one lift from the anchor before, and update. ∎

The mode Sp makes the host choose signers early, because $\mathrm{tx}$ fixes the bounds. In the example of Section 1, the bound 2 leaves only seat 3 above it, so that member has a veto. The bound 1 gives a veto to seats 0 and 1 instead. If such a member declines, the others sign a new plan.

For a single account, the seed gives the roster. A shared account needs a backup of it, since $\mathrm{vr}$ depends on every member's part. A row without caches admits no spend of a note more than $K+1$ epochs old. The design's circuits and epoch trees are outside the theorem. Its proof of history, for one, has room for $K-1$ reads (Part 2, step 7 of [the base ledger's supplement](hash-signature-ledger-games.md)), and its wallets keep a whole payment below $K$ reads even with caches.

Approvals lapse with their row, and caches with its verifier key. By default, a wallet that sees 100 blocks proves at $\ell=88$ with expiry 144, and a lift takes the proof to 96 for block 100. But this anchor is only policy. Until $\mathrm{ex}$, whoever holds the witnesses can prove a version at any anchor that validators hold, if it is above the inputs, its epoch is at most $\bar{e}$, and either the reads stay within the age cap or the row has the cache steps.

## 5. Privacy

The attacker here builds the chains, merges the proofs and watches how wallets react. We bound what it learns in two steps. First we leave memos public, although the recursive design signs no such memo. This shows what its other rules leak, and that a merger without honest witnesses cannot take an honest payment apart. Then we encrypt the memos, and use the fact that payments stay whole to protect them.

### The model

We extend Section 7 of [the base ledger](hash-signature-ledger.md). The hash is a random oracle, and derives all keys too. Epoch trees are the base ledger's, and $\chi=\mathrm{mk}$. Proofs are ideal: a *proof box* records a step's output if the step passes on recorded children, and shows only the record. A token is a record of its key and message. An honest wallet's inner steps stay private.

The attacker drives the honest wallets by *moves*.

- *Address* shows a $\mathrm{pk}$, *Open* shows a note, and *List* shows a nullifier, as to a sync service. *Credit* says whether Accept credits a note on a chain that the attacker names. Such answers, and refusals, are *verdicts*.
- *Plan* makes and signs a plan. Its $\mathrm{req}$ holds $\mathrm{br}$, $\mathrm{ex}$, the bounds and whether to link a slot. Equal $\mathrm{hk}$, $z$ and $\mathrm{req}$ give one plan, whoever asks or signs. The attacker may have a $z$ replayed, and may choose $z$ if it never comes to know $\mathrm{vr}$.
- *Release* proves a plan, shows the version and records its root. Under Eo it also shows $\mathrm{ot}$ and records its token.
- *Jobs* show a witness to a hired prover. *Job* shows that of $V_j$, and *JobS* that of $S_j$. Under Eo a link is a job, and we model it only after the linked device has run.
- Further moves show a device's request, a cache with its $\chi$, or a *view* $(\mathrm{avk},\mathrm{vr})$. *Corrupt* shows a seed, and so all its rosters, and after that *Steal* shows a plan.

Release, JobS and links refuse unless the slots pass the mode and the row has the steps used. Requests, views, JobS, links and Corrupt also show $\mathrm{thr}$, $`H_{\mathrm{hv}}(\mathrm{vr})`$ and the keys $(\mathrm{vk},\mathrm{tk})$ of all the roster's honest seats, each with its signing key $r$ (more than a real prover would see). A *malicious member* of an account gets these and $\mathrm{vr}$ at the start, and writes its own keys after seeing the honest ones.

A machine called *Leak* runs the honest code on symbols, where each secret or hash is a *node*. A hash is *open* if all the nodes among its arguments are known, and a node is *known* if it is open or was shown. A shown node that is not open is a *handle*, and looks like a random word. Leak outputs the plain data and verdicts that are shown, which handles repeat, and recipes for computing open nodes. Proposition 3 of [the supplement](recursive-pruned-ledger-privacy.md) lists when each of our new nodes is shown or opens.

The base ledger has two results in this model. Its Theorem 6 says that a simulator, *Sim*, can play the honest wallets from Leak's output alone, up to advantage $QZ/2^{256}$. Here $Z$ bounds the nodes, and $Q$ the oracle's answers and the distinct words in the game. The simulation fails only on an event *Bad*, roughly that the value of a secret node is guessed or collides.

In its Corollary 3, the attacker sends pairs of moves of one kind, among Address, Open, List, Credit, Plan and Release, and guesses which *side* is run. The game stops unless the sides agree in their verdicts and in what is plainly visible: a plan's $n$, $\mathrm{vb}$, $\mathrm{id}$, $\mathrm{ext}$ and memo, a release's chain, $\ell$ and fee, a list's epoch and an opened note's value. Paired releases and openings must concern paired plans, and a plan released at two epochs must have as many spends on both sides. No nullifier may be shown again except by the same action, and inputs are at most $K/C$ epochs old. Each $\mathrm{pk}$ or $\mathrm{rcm}$ that is shown must be new on both sides, or the same word on both.

### Public memos

For now, plans are the base ledger's, with void outputs as payees and with indices that the attacker names. Devices skip D5, and Credit skips Scan. The next theorem is for the model as specified in Section I.1 of [the privacy and liveness proofs](../zero-knowledge/recursive-privacy-liveness.md). It is proved in full there, (a) as Theorem A and Corollary A1, (b) as Lemma H5, and (c) as Theorem B.

**Theorem 12 (public memo).**

- (a) Theorem 6 holds if Leak draws each signing key $r$ itself, takes $\mathrm{vk}$ and seats as plain words, and sends $r$ to Sim when it is shown or opens. Leak also holds known nodes by value, looks up the box's records, and tells Sim which roots and tokens to record. Verdicts and repeats may then show the order of keys. Sim may draw $r$ instead, if moves name signers and bounds by seat, all devices know the table, and Leak sorts a roster once all its $r$ are known. The bound then gains the probability of a *key tie*, that two honest $\mathrm{vk}$ agree.
- (b) Let there be no job, request or Steal. Outside Bad and breaks among the oracle's answers, an accepted version with a handle among its descriptors, pairs and $`\mathrm{cm}_{*}`$ has the $\mathrm{tx}$, $e$, pairs, fee and $`\mathrm{cm}_{*}`$ of a release.
- (c) With no malicious member, Corollary 3 holds with the bound $2(QZ+Q^2)/2^{256}$, where $Q$ counts both sides and $Z$ adds their bounds, against an attacker who may lift, merge, cut and mint. Paired plans must also agree in $\mathrm{br}$ and $\mathrm{ex}$, and a repeated plan stops the game. Both sides pick from one set of rosters and rows. A $\mathrm{pk}$ that the attacker writes, 0 included, is not new. A chain counts as holding a release when one of its versions has the words in (b). Wallets with caches of $C$ facts, in rows with the cache steps, need no bound on ages.

*Proof sketch.* (a) The proof of Theorem 6 needs each hash that is not open to have a *guard*, a secret argument of which the attacker learns nothing. A key $\mathrm{vk}$ comes from the signature scheme and is no guard, but it enters only two kinds of hash. In a leaf it stands beside $\mathrm{tk}$, which is shown only with $r$, and in a MAC it stands under a secret key. Transparent keys, and so $\mathrm{lz}$, have no guard, and are read as words that the attacker writes. The other new nodes hash only numbers and nodes that can serve as guards. Seats and bounds can be computed once the keys are shown. Honest steps pass by construction once the wallet's tests pass. The mode's tests read only numbers or, for a malicious member's slots, known words.

(b) Repeat the proof of Lemma 9 on the calls that the oracle has answered, counting the items of a released root as true. So each item of the version was either released or proved by the attacker. The attacker's pay or val step computes its descriptors, pairs and change, and its $\mathsf{s}$ or link computes $A_j$, so none of these is a handle. A group that shows a handle therefore has a released item. That item names $`A_{j-1}`$, another handle, and so on around the ring, as in Lemma 7. A released $`\mathsf{s}_j`$ fixes $\mathrm{tx}$, and under Eo a released $`H_{\mathrm{dl}}`$ does so through $\mathrm{cc}$.

(c) No move of this game shows $\mathrm{vr}$, $\mathrm{avk}$, a key, $\zeta$ or $\eta$, so the base ledger's reading of the leak (Proposition 1) keeps its proof. Of the new nodes only items, joins, roots and $\mathrm{cc}$ open, by the same recipes on both sides, and $\mathrm{ot}$ repeats with the plan. A wallet's tests read the words in (b) and never a version's anchor, so lifts change no verdict. ∎

The order of keys appears in (a) because seats are sorted by keys that are secret. If signers are named by member, a replayed $z$ shows whether two sets of them have the same bounds.

Honest merges need no move, since the attacker can make those steps itself, given the list and the anchor. In (c) the sides may differ in thresholds and signers. The age of $K/C$ epochs is 39.9 years at 75 seconds per block, and one epoch less with the design's proof of history. At $Z=2^{40}$, [we compute](../../code/systems/recursive-pruned-ledger/figures.py) a bound of $2^{-55}$ for $Q=2^{100}$, and it is vacuous for $Q=2^{128}$.

### Encrypted memos

A scanning wallet decrypts whatever is mined. So the attacker might copy Alice's entry into a transaction of its own, and watch whether Bob's wallet credits a note. But without her witnesses, it can bring her commitment along only by copying her whole payment. Beside any other commitment, Bob evaluates $\Pi_2$ at a new point, $\mathrm{pk}$ unmasks to noise, and he drops the entry like everyone else. We can therefore predict his verdicts without decrypting Alice's ciphertext, which lets a proof replace it by a filler's.

We play the game of Theorem 12(c) with the plans and devices of Section 4, fresh $z$, and one memo version for each row. All seats of all rosters are enrolled, and devices and readers learn each row once it is added. Rosters are one account if they agree in type, label and devices and, if shared, in $\mathrm{lz}$ and $\mathrm{thr}$. Paired plans need not agree in their memos, and Credit also needs Scan to list the note. The other main changes are these.

- Address *issues* an index, hashed from $\mathrm{ik}$ and a secret fresh word or none, or names an issued one. It may show the string, on both sides or neither.
- A new kind of move, *Tell*, opens a note that has an entry, and also shows its $\xi$, $\mathrm{hr}$, $k$ and text. An address is *seen* once its string is shown or a note planned to it is told.
- Some accounts, fixed at the start, are *viewed*. They show the $\mathrm{ik}$ of every memo version as soon as it has a row, and each index that they issue. The attacker can compute their index that has no fresh word, so it does not count as new.
- A payee is *exposed* if it is an issued address of a viewed account, or a string that the attacker wrote and Address has not shown. Plan tells its note. All other honest ciphertexts are *closed*.
- The sides must agree in their lists of exposed payees, told texts, inner bits and memo versions, and in whether two seen addresses share an account. Each $k$ shown is new on both sides or the same word on both, and belongs to the same viewed account or to none.

To compare the sides' verdicts, the game predicts Scan by a rule. A closed entry gives its note to its payee, Out gives the notes of own payees, and the change field gives the change and the return note. They do so in releases of their plan and nowhere else, and mints give nothing. Other entries are read by running the code, for seen addresses only. Moves name an honest address by the move that made it, and an output by its role. Section II.1 of [the privacy and liveness proofs](../zero-knowledge/recursive-privacy-liveness.md) specifies the game exactly, and Theorem D and Corollary D1 there give the full proof of Theorem 13.

*Honest* KEM keys come from Gen on uniform randomness, and are *hidden* unless viewed. Let $G$ bound the honest keys, $n_c$ the ciphertexts of plans, and $I$ the indices of one account. Now $Q$ and $Z$ also cover all scans, run to the end, and the rule's tests on both sides, and $Q$ covers the box's hashes. All counts must hold whatever answers the attacker gets.

We take IND-CCA from [Cramer and Shoup](https://eprint.iacr.org/2001/108), and correctness, robustness, anonymity and spread from [Grubbs, Maram and Paterson](https://eprint.iacr.org/2021/708) (Figure 2 and Appendix A). They state spread for encryption, so we read Enc as a scheme with one message.

| Term | Property | What it bounds |
|-|-|-|
| $\delta_1$ | correctness | an honest ciphertext is invalid under its key, or gives another $\mathrm{ss}$ |
| $\delta_2$ | weak robustness (WROB-CPA) | it is valid under another honest key |
| $\delta_3$ | spread | uniform randomness gives any one ciphertext, for every key pair |
| $\epsilon_i$ | IND-CCA | $\mathrm{ss}$ is told from a uniform word |
| $\epsilon_a$ | weak anonymity (wANO-CCA) | a ciphertext shows which of two keys it is for |
| $\epsilon_J$ | PRF security | the PRF of Dec is told from a random function |

The first two are for the KEM with a Dec that refuses invalid ciphertexts. The last three are differences of probabilities, for Dec as it is. Their running time is that of the game, with such scans and the tests of its proof, plus $2Gn_c$ calls of Gen and Enc. The KEM uses none of our tags, and its shared secrets and its PRF range over all words. If memo versions differ in their KEM, take the worst terms, let $G$ add their bounds, and count a ciphertext as closed only in memos of its own memo version.

These properties say nothing about a key that Gen cannot output, and our memo has a weakness there. The mask $\Pi_5$ reads only $\mathrm{ovk}$ and $\mathrm{hc}$. If a crafted key made a ciphertext repeat, a payer would reuse that mask, which would link its payments or open an earlier entry. With a toy KEM that is given such keys, [plays against our memo](../../code/systems/recursive-pruned-ledger/memo_pairs.py) do tell the sides apart. D5 does not test for them, so the theorem either assumes them away or changes the memo. Its proof uses the assumption, (i) below, only for spread, so (i) also counts as met if $\delta_3$ holds for every well-formed key, as [the specification](recursive-design-specification.md#memo-simulation) shows for ML-KEM-1024 when the PRF that draws the noise is a random function independent of the matrix.

**Theorem 13 (encrypted memo, incoming viewers).** Assume one of the following.

- (i) All exposed strings hold keys that the Gen of their memo version can output, in every run and on any answers.
- (ii) $\Pi_5$ also reads $`A_{c-1}`$, and entries with equal $\mathrm{hc}$ keep the payees' order.

Then the advantage in this game, as specified in Section II.1 of the privacy and liveness proofs, with the devices, perfectly correct signer and proof box that Corollary D1 there adds, is at most twice

```math
(2QZ+Q^2)/2^{256}+ZI/2^{120}+G\epsilon_J+Gn_c(\delta_1+G\delta_2+2Z\delta_3+\epsilon_i+\epsilon_a).
```

*Proof sketch.* Fix a side. *Game 1* draws nodes at random, as in Theorem 6, and takes its verdicts from the rule. It raises a flag on Bad, on a break among answers (the term in $Q^2$), on a tie between two indices of an account ($ZI$), or if a true test disagrees with the rule.

It also draws $n_c$ ciphertexts in advance for each hidden key, to be used in turn as the closed ones. Up to $\delta_1$ and $\delta_2$, each gives its $\mathrm{ss}$ under its key and is refused under the other keys of its memo version. We flag a drawn ciphertext, or under (i) an exposed one, if a scan or another entry holds it before its release ($Z\delta_3$ each). So no closed ciphertext needs Dec, and each secret mask hides one text. Under (ii), $\Pi_5$ may repeat among the exposed entries of one plan, but on both sides alike.

A decapsulation oracle does not say whether a ciphertext is valid. So *Game 2* drops that test for the other ciphertexts under hidden keys, which matters only if an invalid one passes. Game 1 does not use the PRF of Dec, so we make it random. Then $\mu$ is secret, and $\mathrm{pk}$ unmasks to a fresh word (one $QZ$).

*Game 3* takes each closed ciphertext, makes its $\mathrm{ss}$ uniform by IND-CCA, and then redraws it under a fresh key by anonymity. Only other ciphertexts reach the decapsulation oracle. Now a closed entry is a filler, and the change field is uniform. Tell programs $\Pi_4$ and the hashes from $\xi$ to $\mathrm{cm}$, and exposed entries are computed from paired words and fresh randomness. The shown $\mathrm{rcm}$ pair the notes one to one, so both sides play one game.

Each hop is applied to the event "output 1 or flag", and likewise for 0, so we need only bound the flag in Game 3. The proof of Theorem 12(b) reads no memo, and $\psi$ stays a handle. So a version with an honest $`A_{c-1}`$, or with an honest $\mathrm{cm}$ in a pair, is a release. Elsewhere, In on a closed ciphertext, Out and the change field meet $\Pi_2$, $\Pi_6$ and $\Pi_7$ at points that no plan used. A mint, or a change field tried on another pair of its release, meets a secret $\mathrm{rcm}$. An unseen address has a $\mathrm{pk}$ or $\mathrm{at}$ that was not shown, or an inner index, which In refuses. So a trial that contradicts the rule must pass a test on a fresh word, and these are counted in $QZ$. ∎

The specification's mask does not read the descriptor. Variant (ii) costs no bytes and keeps Theorem 10, and [the same plays](../../code/systems/recursive-pruned-ledger/memo_pairs_keys.out) no longer tell the sides apart under it: the first run, under variant (ii), finds no case with two views, and the second, with the specification's mask, finds 16. Theorem 14, in the supplement, is the form of this result for a fixed hash.

With $I=2^{20}$, $Q=2^{100}$ and $Z=2^{40}$, [the hash terms come to](../../code/systems/recursive-pruned-ledger/figures.out) $2^{-54.9}$. But a scan that runs every trial to the end takes, by the same script's count, 191 hashes per account for a payment of one group, most of them in the eight trials of In. So this $Z$ covers fewer than two hundred accounts, scanning for a year at one payment per second. Past $Z=2^{44}$ the term for indices leads.

The theorem's KEM is abstract. The recursive design uses ML-KEM-1024, whose failure rate in FIPS 203 is $2^{-174.8}$, a heuristic estimate ([Barbosa et al.](https://eprint.iacr.org/2025/1562)). Taking this for $\delta_1$, with $G=n_c=2^{40}$, failures add $2^{-93.8}$. We keep the other KEM terms as parameters.

At these counts the bound says nothing unless $\epsilon_i+\epsilon_a$ is below $2^{-81}$, at the game's running time, and $\delta_2$ is below $2^{-121}$. The usual analysis of the Fujisaki–Okamoto transform does not give this for $\epsilon_i$, since it charges the failure rate again at each query to the KEM's hashes (Theorems 3.1 and 3.2 of [Hofheinz, Hövelmanns and Kiltz](https://eprint.iacr.org/2017/604)). With the factor $2^{81}$, that charge reaches 1 by $2^{93.8}$ queries, short of $2^{100}$. It does so sooner at the rate of the worst message, which is the one that the analysis needs. Appendix D of [the standard-parts design](standard-parts-design.md) discusses that rate, and lists what is proved of ML-KEM.

### What leaks

The base ledger hides whether two shown addresses share an account, and Tachyon draws keys anew for each sender. We lose this by sharing eight keys. Two strings of one account and memo version have the same $\mathrm{ke}$ with probability 1/8, and among nine, two always do. Someone who is told an address can also pay it under the key from another string, and a successful Credit links the two. This is why the sides must agree in whether seen addresses share an account.

The table lists the other leaks that we know in the recursive design, beyond the base ledger's. We read it off the rules and have not proved it complete. The last column names the theorem whose game has that observer, and Theorem 12(a) is for public memos.

| Someone who | Learns | Theorem |
|-|-|-|
| sees versions | $\mathrm{br}$ and the memo version; $\mathrm{ex}$, and so the latency and the default anchor, through all lifts; $c$, which bounds $i$, $m$ and $\mathrm{thr}$; that one account pays; one $\mathrm{ot}$ per plan; but no text | 13 |
| sees retries | that they share an input, if their epochs differ by at most 1 | 12(a) |
| serves lists | the ages of notes, and their versions that lapsed | 12(a) |
| is paid or told | the entry, pair, value, text, address and inner bit | 13, except for keys crafted to repeat ciphertexts |
| holds $\mathrm{ik}$ | which strings are the account's, and its receipts except inner ones, in that memo version; but no nullifier | 13 |
| holds $\mathrm{ovk}$ | the account's versions, payees, values, texts and inner addresses | none |
| holds a view | also its spends | 12(a) |
| holds a seat | also its requests and parts | 12(a) |
| proves $V_j$ on a mint | the nullifiers of all mints to that address | none |
| holds a cache | its notes' nullifiers and ages | 12(a) |
| proves $S_j$ or a link | $\mathrm{thr}$, the seats' public keys, the signers and whether $\mathrm{ot}$ is linked; from $S_j$ also $`A_{j-1}`$, which opens $\mathrm{tx}$ if $c\le 2$ and is itself open if the account is wide | 12(a) |
| hears an input name | the note's leaf | none |
| feeds a host unproved blocks | the payee's pair | none |

Theorem 13 covers a viewer who holds $\mathrm{ik}$ from the start, for all memo versions at once. It covers a viewer of one memo version alone if In tests the memo version of $k$, as it does in the specification. Reusing a label leaks more. Keys repeat across rosters with one label, which shows common members, and seats that copy honest keys can collect an honest roster's parts, and so its view.

With encrypted memos we prove nothing about a shown $\mathrm{vr}$ or $\mathrm{ovk}$, jobs, requests, corruption, malicious members or a replayed $z$. The same goes for an $\mathrm{ik}$ or KEM randomness that is shown late, since a ciphertext commits to its contents. Even with public memos, we leave out co-payers, honest mints, a service's replies, a shown chaining value and timing (a visible rejection names the payee). Retries and lists can repeat a nullifier, which the paired games exclude.

## 6. Tests, weak points, Lean and limits

### Tests

[An executable model](../../code/systems/recursive-pruned-ledger/), with ideal primitives and toy sizes, lets us drop the rules one by one. On the intact model none of [the base ledger's 93 attacks](../../code/systems/recursive-pruned-ledger/base_attacks.out) wins, in seven settings of mode and quorum (none wide), and 190 new ones ([159](../../code/systems/recursive-pruned-ledger/rule_attacks.out) and [31](../../code/systems/recursive-pruned-ledger/aimed_attacks.out)) fare no better. Of the 220 new checks and hash inputs, [190 let an attack win](../../code/systems/recursive-pruned-ledger/tally.out) when dropped singly, though in 26 cases only against displays, views, the order of a block or policy. The rules on co-payers, and the index $j$ in $`\mathsf{s}_j`$, are tested on rows that allow co-payers; with one payer, D2′ backs that index. Another 19 fall jointly with a rule that backs them up.

No attack wins on the last 11, and [we argue](../../code/systems/recursive-pruned-ledger/switches_kept.txt) from the model's source why. Three duplicate other device tests: the type under the MAC, the $\mathrm{lz}$ that the specification adds there, and its test $\mathrm{thr}\ge 2$ at signing. N8's caps bound only sizes. The other seven, which no guarantee needs, are the second tag for joins, the test $\mathrm{need}\ge 1$ in Cy, the constant $\mathrm{cid}$ and the limit of one linked slot in Eo, the seat under the MAC, the device's test that all groups are full and the memo has its exact length, and the test that a compact archive's chain length lies in the version's epoch.

Searches on the model agree with the theorems. All [644 small cases](../../code/systems/recursive-pruned-ledger/quorum_cases.out) of Sp, Cy and Eo match Lemma 11, and [closing the cache steps](../../code/systems/recursive-pruned-ledger/cache_closure.out) over two forks gives no false fact. The [pairs of short plays](../../code/systems/recursive-pruned-ledger/memo_pairs.out) that we drew from the game of Theorem 13, under Qu and Eo and without Credit, look alike. No [malicious memo](../../code/systems/recursive-pruned-ledger/memo_search.out) that we tried gives a verdict that the game's rule denies. [Random malicious plays](../../code/systems/recursive-pruned-ledger/walks_full.out) raise no alarm either, but they are a weak test, since short runs notice only [13 of the 220](../../code/systems/recursive-pruned-ledger/walks_power.out) omissions.

Three [attacks on our addresses](../../code/systems/recursive-pruned-ledger/address_tag.py) show what the address tag is for. We play each [400 times](../../code/systems/recursive-pruned-ledger/address_tag.out), with two KEM keys per account, and none wins against the rules as stated. With $\mathrm{at}$ dropped from $\mathrm{hr}$, a reader with only $\mathrm{ik}$ lists a payment to a foreign $\mathrm{pk}$ every time. An entry for an address known only by $k$ and $\mathrm{pk}$ then passes in 200 plays, the number in which that address shares its KEM key with the sender's string. If instead $\mathrm{rcm}$ reads $\mathrm{hr}$ only through $\mathrm{fp}$, the same happens for an address known by $k$, $\mathrm{pk}$ and $\mathrm{fp}$.

### Needed clauses and weak points

These concern the rules of the recursive design, and most are among [the model's attacks and traces](../../code/systems/recursive-pruned-ledger/rule_attacks.out). None reaches funds if the rules are as in [the design's Lean model](../../lean/shared/recursive-ledger/), the table is the specified one, and users make the comparisons asked of them.

Five clauses are easy to overlook. Omitting one of the first three would reach funds.

- D5 must find an entry where a reader would split it off. An entry at any other offset strands its note.
- An item packs $C+3$ flags into 64 bits, so $C>61$ would lose some, and dropping them in the model lets value be created. Rows keep within this, at $C\le 60$ ([the safety statements](recursive-safety-statements.md)).
- The design's wallets also use Out to recover what they paid, and list such a payment only if its version spends an own note or transparent coin. This filter must exempt receipts at inner addresses, or it strands own notes.
- A wide account's plans are padded even when they have no inputs, or D4 would refuse its deposits.
- Seeded words do not read the signers, so the design first hashes $z$ with the bounds (here they lie in $\mathrm{req}$). Otherwise a replayed $z$ would show which entries are fillers.

The rules have six weak points. The first two can reach funds, outside the conditions above.

- A roster may hold one device's keys under two labels, so that one theft loses two seats, unless all devices compared $\mathrm{avk}$.
- Rows share keys, so a stripped key is lost for every row whose mode reads it, later rows included.
- Mints to one address share all the secrets behind their nullifiers, so one job on a mint gives the nullifiers of all. The design bars such jobs, but the leak stays.
- Input names are unkeyed, so whoever hears one can find the note's leaf.
- $\Pi_5$ reads no descriptor (Section 5).
- A version proved above $16\lfloor h/16\rfloor$ has no proof at the anchor that compact archives take.

### Lean

[The Lean development](../../lean/systems/recursive-pruned-ledger/) proves Lemmas 8 to 11, Theorems 8 to 11, Corollary 5 and the supplement's Proposition 2, for any hash. Where a claim could fail by a break, the statement computes a list of calls from the objects that it names, and holds unless that list has one. One model of derivations serves all of them, with the four modes, copies, the freedom of an $\mathrm{ok}$ to have any anchor, and the simulation trapdoor. So `supply_chain` goes from accepted blocks and their derivations to the claims of Theorem 1, unless a step names a preimage of the trapdoor's constant.

The model is narrower than the text in these ways.

- Its epoch trees are the base ledger's, with $\chi=\mathrm{mk}$. N8 is rendered as an arbitrary test, and Cy as its slots. A mint's identifier is assumed to be nonzero and distinct from any input's.
- In Theorem 8(b), absence is a hypothesis for versions that are not mined and in the remark on covering credited notes. In 8(c), the step from the pruned validator's test to a derived chain takes N6 as a hypothesis. In Corollary 5 devices know all rows, and signatures that convert to foreign keys are not covered.
- Theorem 10 takes each field as one unbounded word, and has one KEM for all memo versions.
- Theorem 11(a) and (c) take the seeded words as free words, and omit the MAC and a row's sizes and caps. A named program builds each derivation. Part (c) assumes that no mint exceeds the largest value of a note.
- The forgery bound is for deterministic signers, in terms of the advantages of reductions that run the attacker once, with no running times. It judges which seats are lost at the end of the game, and counts keys that were never used as lost.

For Theorem 12, Lean proves variants with fixed rosters and no malicious member, one-time key or copy step. Under Eo they have tokens for each group, except in one form of (c) whose box records statements and not steps. Their seats are not sorted by key, and their signers lie in $\mathrm{req}$, where seeded words read them, so the leak of the order of keys does not arise. Part (a) is proved in its first form, where Leak draws each $r$, with requests that show more. What Leak sends has to be read from its program, since Proposition 3 is not in Lean. Part (b) is proved only for new $z$. In (c), $Q$ also covers the box's hashes, and a row whose age cap exceeds every age stands for caches. For Theorem 13, Lean has game hops and a case without Scan, Tell, viewers or exposed payees, in which the memo's keys are drawn independently. Theorem 14 and encodings are not in Lean.

The hypotheses are met at our constants, with $\lambda=16$. An account of 16 seats, with any threshold, receives a mint and spends it through caches at any later height that the trees allow. This meets the hypotheses of Theorems 8, 11(b) and 11(c) in each mode, and those of Corollary 5(a) under Cy, for a hash that is an injective function on the naturals. Short plays meet the counting hypotheses of Theorem 12(a) and (c). The other instances are toys, most with an 89-bit hash. They include refused attacks, a theft from devices whose signers anyone can forge, a run for an account that was never enrolled, and a guess at a MAC that meets the forgery bound's last term with equality. The kernel checks all of them except one play of the merging game, which is evaluated. [The folder's README](../../lean/systems/recursive-pruned-ledger/README.md) gives each result's Lean names and scope.

The recursive design has [a Lean model of its own](../../lean/shared/recursive-ledger/). It has counterparts of Sections 2 to 4 for some tables, and weaker ones of Section 5, which Part 4 of [the supplement](recursive-pruned-ledger-privacy.md) compares with ours. The design admits fewer upgrades than we do. Its validator's test of the rows refuses a falling $\lambda$ (`CompiledCircuits.follows`), although the test for tables that mix Sp and Cy allows it (`Cfg.tabX`). Its theorems from bytes do not cover Eo: where the test of a table that they assume reads a row's mode, it asks for another one (`Cfg.rowsX`, `recRows`, `mixRows`).

### Prior work

Stamps and caches are Tachyon's, and serve, bind and update are relatives of its steps for synced history. Incoming and outgoing viewing keys, and many addresses for one account, follow Sapling and Orchard. Expiry heights and branch numbers are Zcash's. [Bellebaum](https://eprint.iacr.org/2025/1193) blinds signing keys with symmetric primitives, [Boneh and Komlo](https://eprint.iacr.org/2022/1636) hide a signature's quorum, and [Arapinis, Gkaniatsou, Karakostas and Kiayias](https://eprint.iacr.org/2019/034) model devices that face a malicious host.

The game hops of Theorem 13 are like those of [Ben-Sasson et al.](https://eprint.iacr.org/2014/349) for the Zerocash ledger, and of [Cinal](https://eprint.iacr.org/2026/872), who proves privacy with incoming viewing keys shown. For the KEM they are like those in Theorems 1 and 7 of [Grubbs, Maram and Paterson](https://eprint.iacr.org/2021/708), the second of which treats implicit rejection. [Xagawa](https://eprint.iacr.org/2021/1323) and [Maram and Xagawa](https://eprint.iacr.org/2022/1696) study the anonymity of post-quantum KEMs.

### Limits

The base ledger's limits apply wherever we have not lifted them. These others stand between our theorems and a working system.

- **Extraction.** Derivations must come from an efficient extractor, at any depth and alongside honest signers. Their mere existence would say nothing, since our theorems allow for a collision and collisions exist. We also assume that the circuits express our steps, and that mergers can sort their lists.
- **Real proofs.** They stand in for the proof box only once simulation and extraction are composed. The design's block proof is not masked, so it hides the proof that it wraps only if the block prover first takes a fresh step, which consensus cannot test. A token sent in the clear is a covert channel for a malicious device.
- **Chains.** The theorems are about accepted chains, but the scanning wallet's host checks proof of work and does not verify the blocks' proofs. That gives the last leak in Section 5's table. N7 reads only versions, so an empty block names no row. The design's header therefore commits to the branch too, and nodes and hosts refuse any other. Without that test, upgraded validators could follow an old branch through such blocks.
- **Users.** We assume that rosters are founded correctly and that users compare $\mathrm{avk}$. A shared account also depends on a backup of its roster, and a malicious member who is left with the only copy can hold the account to ransom (Appendix I of [the specification](recursive-design-specification.md) has this attack and others on founding). A user who does not compare input names can pay twice. D3 passes a far deadline, even on a row that is not yet active.
- **Wallets.** We do not model the bytes on a display, a host's state, faster scans or relay, and no theorem delivers mints. Wallets with another device and memo need their own analysis. Lemma 3.1 of [the recursive wallet](../wallets/stateful-light-wallet.md) derives the five facts that one such wallet uses.

## Appendix A. Differences from the base ledger

| In the recursive design | Here | Effect |
|-|-|-|
| upgrades, which may change proofs and modes | rows, N7 | Theorems 8, 9 and 11 |
| a lag of 511 in place of 512 | $L$ | anchors change epoch at a multiple of 16 |
| 16,384 reads in place of 4,096 | $K$ | a higher age cap |
| lifts, merges and cuts | N5′ | Lemma 9; Theorem 12(b), unlike Lemma 7, does not fix the anchor |
| cached and served history | caches | Lemma 10, Theorem 11(c); a cache shows nullifiers to its holder |
| ordering and caps | N8 | only refuses more |
| provers' randomness, display pages | nothing | not modeled |
| compact archives | $\ell_j\le h$ | Theorem 8(b); not specified for Eo |
| spread quorums and 16-slot quorums | Sp, Cy | Lemma 11; $c$ bounds $\mathrm{thr}/\lambda$ |
| signing and proving in either order | $\mathrm{tk}$, Eo | Lemma 11, Theorem 12(b) |
| labels, 8 single accounts, shared ones with $\mathrm{thr}\ge 2$, keys remade from the seed | enrollment | Corollary 5(d), Theorem 11(c) |
| one payer for each transaction | D2′ | Theorem 3(e) is empty; co-payers are in Proposition 2 of the supplement |
| short expiry, a test for a deadline, rounded anchors | $\mathrm{ex}$, D3 | Theorems 9(b) and 11(b); the default $\mathrm{ex}$ fixes $\ell$ and shows the latency |
| retries that share an input | input names | Corollary 5(c); retries can be linked |
| memos, void outputs, memo versions and viewing keys | D5, Scan | Theorems 10 and 13; a transaction's shape is just $c$ |
| mints found from the seed | Scan | Part 2, step 3 of [the base ledger's supplement](hash-signature-ledger-games.md) |

Appendix A of the specification says *eight-key memo* for our memo, *change record* for its change field and *key proof* for a token, and writes $r,u,v$ for our $\lambda,\mathrm{ot},\mathrm{cc}$. Our masks $\Pi_1$ to $\Pi_7$ are its pads 0, 7, 6, 3, 1, 2 and 4, and its index 5 gives $\mu$.
