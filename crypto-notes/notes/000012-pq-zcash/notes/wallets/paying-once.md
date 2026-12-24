# Paying a debt once: a barrier, a signed chain prefix and shared accounts

A wallet sends a payment and never sees it confirmed. Should it try again? If the retry spends different notes, both payments are valid and the chain can accept both. No note has been spent twice, yet the user has *paid twice*. This page asks what a wallet can do to settle a debt exactly once.

The answer depends on what the wallet remembers. We argue on paper that there is a barrier: to pay exactly once, **a lone signer who remembers nothing must link or wait**. Either the wallet spends an input of the lost payment, in a transaction that anyone who saw that payment can recognize, or it waits until the lost payment can no longer be mined. The barrier counts every payment that is mined, and applies when nobody whom the wallet can ask recalls the lost one.

A wallet that keeps its files has a subtler problem. It can see that an old payment has expired unmined, but only on its own view of the chain, and a fork can overturn that view. Our remedy is the **signed floor**, which makes a payment valid only on chains that extend the prefix that the wallet looked at. It costs no on-chain bytes, and adds 65 hash calls to a circuit that has 290 apart from its much larger check for past spends. We prove that it binds, and build wallet rules on it. Under those rules a single honest wallet, with all its files and an attentive user, never pays a debt twice to one address, however the chain forks.

With the floor, **waiting is enough after lost files**. A wallet under those rules that also gives each payment a short expiry, waits after every start, validates the chain and lists its own mined payments from their memos pays once with no files kept from one start to the next, again for a single honest wallet, an attentive user and one address. On a chain without forks that takes its payments, it still pays, unless a holder of its viewing key plants records that it lists. The wait is at most 65 blocks plus a margin, which bounds how much shorter its view of the chain can be at a start than at an earlier request. Within that margin, forks may have any depth. The larger cost is reading: with no files and no trusted checkpoint, the wallet validates from genesis at every start.

We work in [the recursive design](../systems/recursive-design.md), our shielded ledger that checks sums and signatures inside hash-based proofs that anyone can merge. Later sections make further changes to it, among them setting up a shared account with one payment that all members sign, and letting the tree of transaction ids serve as the tree of notes. We analyze the changes one at a time, by hand and in Lean, given witnesses for the ledger's proofs and hashes that do not collide. The design's prototype, security games and privacy proofs are for its unchanged circuits.

## The ledger and its wallets

A wallet has two halves. The *device* holds the seed and signs when the user gives *approval*. The *host* is the computer that follows the chain, prepares payments and proves them. [The design's specification](../systems/recursive-design-specification.md) describes two wallets. The *scanning wallet* treats its files as a cache and tries to decrypt every payment on the chain. The *channel wallet* relies on its files and fetches only what it needs, by private reads from servers. Under the specification's rules both can pay twice on an honest host. The next two sections open with the two basic ways, and Appendix I of the specification gives six attacks.

On the ledger, a *word* is 32 bytes, and $`H_{\mathsf{tag}}`$ is a hash on words with its own domain tag. The notation is that of the design's page, which [lists the specification's names](../systems/recursive-design.md#other-names) where they differ.

**Bundles.** A payment is a *bundle* of *actions*, each a spend or an output, arranged in groups of four. Each group publishes a *descriptor*, a hiding hash of its contents, and proves an *action statement* about it. The payer signs a fee cap, and the unused part returns in a *fee change* note, with commitment $`\mathsf{cm}_{\mathsf{chg}}`$. The bundle's *memo* carries encrypted data, from which payees and the payer's own wallet learn their new notes. A transaction may also have a *transparent part*, which spends public coins and may *mint* notes in the clear. Its inputs and mints have ids that can be used only once.

**Pairs.** Every action publishes a pair of words $`(\mathsf{tg}_0,\mathsf{tg}_1)`$. A note's *nullifier*, the word that marks it as spent, is derived from its key $\mathsf{mk}$ and changes with each *epoch* of 4,096 blocks. A spend proved for epoch $e$ publishes $`(\mathsf{nf}_e,\mathsf{nf}_{e+1})`$, and an output publishes its commitment and nonce, $(\mathsf{cm},\psi)$. The bundle can be mined up to $\mathsf{end}(e)$, the last height of epoch $e+1$. Validators keep a set $T_y$ for each recent epoch $y$, and refuse a pair if $`\mathsf{tg}_0\in T_e`$ or $`\mathsf{tg}_1\in T_{e+1}`$. A pair mined in epoch $y$ adds its word for that epoch to $T_y$.

**Nonces.** Each descriptor commits to a word $`\rho=H_{\mathsf{rho}}(\tau,g)`$, from which the nonces of the group's new notes are hashed. Here $\tau$ is fresh and $g$ names one of the bundle's inputs, so nonces never repeat. Groups may share a $\rho$, and one of them, marked by the witness bit $\mathsf{shown}$, opens it.

**The note tree.** Each block has a Merkle tree of depth $d_I=25$, whose leaves are every $`\mathsf{tg}_0`$, every $`\mathsf{cm}_{\mathsf{chg}}`$ and every mint's $\mathsf{cm}$. So nullifiers are leaves too. The block roots form a tree of depth $d_H=32$ with root $\mathsf{rt}$. A subtree with no occupied position is the word 0. An empty block therefore has root 0, but it still occupies its position and is hashed like any other. A proof is made against an *anchor*, which commits to $\mathsf{rt}$ after some number of blocks, the anchor's *length*. Heights count from 0.

**What is signed.** The device signs the transaction id, or *txid*. Among other things it covers the descriptors, the memo, the transparent part, an expiry height (0 for none) and the *branch*, the set of consensus rules in force. It leaves out the anchor, the epoch $e$ and the exact fee, so that [a payment can be proved again without a new signature](../../goals.md#r7). One approval can therefore have many *versions*.

A chain is *witnessed* if validators accept it from genesis, no transparent id recurs on it, and every proof on it comes with a witness. The design assumes that such witnesses can be extracted. Hash calls are *clean* if no two of them collide and none has the value 0. We use three theorems about witnessed chains with clean calls, from Appendix D of the specification. Theorem 1 says that value is conserved and that no note is made or spent twice, Theorem 2 that no mined pair shows a word of a payment's pairs unless one of that payment's inputs is spent, and Theorem 3 that every spend was signed under its owner's keys and that a txid fixes its inputs and outputs.

We start from the same hypotheses, among them that no branch weakens the signature check. Some of our proofs compare forks, and need witnesses for all the chains of one execution, with their calls clean together. Except where we say so, the ledger has no *virtual actions*, the valueless actions that the specification reserves for extensions.

We assume nothing else about the attacker, classical or quantum, so the results are only as strong as these hypotheses. The design gives extraction no figure against either kind of attacker (Appendix I of the specification), so the results here have none. A collision of words takes [about $2^{128}$ classical or $2^{85}$ quantum queries](../../conventions.md#profiles-p1-and-p2), and calls stay clean no longer than that.

## After lost state, a retry links or waits

Alice holds two notes, and pays Bob with the first. Her payment leaves the host, and then her disk is wiped. She restores her wallet from the seed, finds both notes unspent, and asks it to pay Bob.

The wallet cannot tell this situation from one in which the first payment never existed, so it has to pay eventually. If it pays from the second note and leaves the first alone, whoever holds the lost payment can have it mined as well. So the wallet must either spend the first note or hold off until the lost payment expires. But spending the first note publishes a nullifier that the lost payment also shows, and that links the two.

The theorem says that on this ledger there is no third way. The work lies in showing that nothing else the wallet might do can make the lost payment invalid.

### The model

A version $f$ consists of one bundle with its proving data (the epoch $e$, the pairs, the fee and the fee change), its signed transparent part if it has one, and a proof that a block can carry. The last height at which it could be mined is $\mathsf{last}(f)$. This is the least of its expiry (if not 0), $\mathsf{end}(e)$, the last height of its branch, the tree's limit $2^{d_H}-2$, and the last height that its transparent part allows. A transaction *meets* $f$ if one of its pairs has a word of one of $f$'s pairs, or if it has one of $f$'s input ids as an input or one of $f$'s mint ids as a mint. When we say that a block holds *only* certain versions, it may also hold a coinbase with fresh ids.

We assume that the transparent pool offers no other way to cancel a payment. That is, apart from the validators' counter of shielded value, if the transparent part of $f$ passes on a chain, then it passes on every extension up to height $\mathsf{last}(f)$, unless the extension has one of its input ids as an input or one of its mint ids as a mint, or mines its txid. The pool outlined in §15.1 of the specification is of this kind: besides ids and expiry, it tests signatures, values and least heights, and a longer chain fails none of those. We also assume that a mint id hashes the txid, that the counter is the value minted less the sum of $v^{\mathsf{bal}}+\mathsf{fee}$ over all bundles, and that parameters change only with the branch. Here $v^{\mathsf{bal}}$ is the value that a bundle sends to the transparent pool.

The user owes one debt. A chain pays it once for each output to the payee in a mined transaction that the user approved. The adversary mines the blocks, carries all messages, keeps or drops whatever the host sends out, sees when the debt is paid, as the payee does, and may *wipe* the host. After a wipe, nobody whom the host can ask recalls anything:

- There is one device, and its reply is a function of the seed, the request and fresh randomness.
- The user's answers are a function of the open debt and of the screens shown since the wipe.
- All that others tell the host is a function of the chain.

Suppose that the wipe comes at a chain $\mathcal{C}$ of $\ell_0$ blocks. The user asks to pay, and the wallet is given $W$ *fair* blocks on top of $\mathcal{C}$ in which to do so. During this *restored run* the host is shown $\mathcal{C}$ and then each fair block, there is no further wipe, no message from before the wipe arrives, every later message arrives unchanged, and only the host sends requests to the device. Each block holds only versions that the host has sent out since the wipe, and as many of them as are valid. The blocks, including coinbase and header, the order of blocks and arrivals, and the host's clock are a fixed function of the chain, the messages sent since the wipe and fresh randomness. The run ends at a chain $\mathcal{C}'$ of $\ell_0+W$ blocks.

Fix a *class* of executions. It may limit the adversary in any way, for instance in the depth of forks or in how stale a view it can show. We ask only that it let the adversary break off a restored run after any block and mine on top one valid block that holds only one version, of its choice. Fix also any test of seed and chain that says whether the wallet is *funded*. Three errors describe how well things work:

- $`\varepsilon_{\mathrm{once}}`$ bounds the probability, in any execution of the class, that a valid chain pays the debt twice.
- $`\varepsilon_{\mathrm{live}}`$ bounds the probability, in any execution of the class, that $\mathcal{C}$ is funded and $\mathcal{C}'$ does not pay.
- $`\varepsilon_{\mathrm{led}}`$ bounds the probability, in any execution of the class, that *the ledger fails*: a valid chain built in the execution is not witnessed, or these chains together yield a collision, a preimage of 0 or a signature that no owner approved.

Finally, let $G$ be the event that a lost payment is waiting. That is, $\mathcal{C}$ is funded and does not pay, and at the wipe the adversary holds an approved version $f$ that pays the debt and has $\ell_0+W\le\mathsf{last}(f)$. As evidence that $f$ is valid, the adversary has built and kept back a valid block on $\mathcal{C}$ that holds only $f$.

### The theorem

**Theorem (link or wait).**

(a) Call the restored run *linked* if $\mathcal{C}'$ pays, and some transaction of the fair blocks, at or below the first block that pays, meets $f$. The probability that $G$ holds and the run is not linked is at most $`\varepsilon_{\mathrm{once}}+\varepsilon_{\mathrm{live}}+\varepsilon_{\mathrm{led}}`$.

(b) *No memory.* Take the first request before the wipe that pays the debt. Suppose that $\ell_0$ and the blocks of $\mathcal{C}$ do not depend on what happens at the host, the device and the user from that request on. Then the probability that $\mathcal{C}$ is funded and no fair block pays is the same in the execution that drops this request and all later ones before the wipe. In that execution no approval before the wipe pays the debt.

(c) *Link.* Let $G$ hold, and take any valid extension of $\mathcal{C}$ built in the execution, up to height $\mathsf{last}(f)$. Unless the ledger fails, a transaction above $\mathcal{C}$ meets $f$ if and only if it spends a note or a transparent input that $f$ spends, and then the owner of that input approved it. So every holder of $f$ picks out these transactions by comparing words, with no key and no error.

*Proof.* For (c) and (a), assume that the ledger does not fail.

(c) Let $z$ be a transaction above $\mathcal{C}$, at height $h$ in epoch $y$. If $z$ spends a note that $f$ spends, then both use the same $\mathsf{mk}$, and $z$ shows $`\mathsf{nf}_y`$. The anchor of $f$ lies on $\mathcal{C}$, so $e\le y$, and $h\le\mathsf{end}(e)$ gives $y\le e+1$. Hence $f$ shows $`\mathsf{nf}_y`$ too. A common transparent input is a common id.

Conversely, equal words in pairs are hashes under the same tag. Equal nullifiers give the same $\psi$, and so the same note (Theorem 1(b), (d)). Equal commitments or nonces of outputs give the same $\rho$, and so a common input $g$, as in the proof of Theorem 2. A common mint id gives the same txid, and so common inputs (Theorem 3(b)). The owner's approval follows from Theorem 3(a) for notes, and from the signature rule for transparent inputs.

(a) Let $G$ hold and let $\mathcal{C}'$ pay. Let $\mathcal{C}_1$ be $\mathcal{C}'$ up to and including the first block that pays, and let nothing in $\mathcal{C}_1$ above $\mathcal{C}$ meet $f$. The adversary mines a block that holds only $f$ on top of $\mathcal{C}_1$, at a height $h\le\ell_0+W\le\mathsf{last}(f)$. We go through the rules to see that this block is valid.

- The checks of shape, sizes, signatures and the proof read only the version, its anchor and the branch, so they pass as they did on $\mathcal{C}$.
- The expiry and the branch are still good, and so is $h\le\mathsf{end}(e)$. The anchor's epoch is at least $e$, so validators still hold the anchor.
- On $\mathcal{C}$, no word of $f$ was in the set $T_e$ or $`T_{e+1}`$ against which it is tested. None has been added since, and the words of $f$ are distinct.
- Our assumption admits the transparent part. No version with the same txid has been mined, because it would have the same inputs and would meet $f$ by (c).
- The notes that $f$ spends are distinct, made on $\mathcal{C}$ and unspent there, by Theorem 1(b), (c) for $\mathcal{C}$ with the withheld block. By part (c) above they are still unspent on $\mathcal{C}_1$. By Theorem 1(f) the counter on $\mathcal{C}_1$ is at least their value, and by Theorem 1(a) that covers the amount $v^{\mathsf{bal}}+\mathsf{fee}$ that $f$ takes out of the pool.

So the extended chain is valid and pays twice. Now consider the adversary that follows the given one up to the first fair block that pays, and then mines $f$ if it can. Its executions are in the class, and agree with the given ones up to that block. The event in (a) implies that $\mathcal{C}'$ does not pay, or that against this adversary the ledger fails or a chain pays twice.

(b) The restored run reads only the seed, $\mathcal{C}$, the debt and fresh randomness. The seed, the debt and $\mathcal{C}$ have the same joint distribution in both executions. ∎

In words, take any approved version $f$ in the adversary's hands that pays the debt and is valid on $\mathcal{C}$. On a sound ledger, a wallet that never pays twice either gets a transaction mined that meets $f$, no later than its retry, or gets no payment of the debt mined below height $\mathsf{last}(f)$. By (b) it must choose without knowing whether $f$ exists, so a wallet that waits does so even when nothing was lost.

**How long the barrier lasts.** The anchor of $f$ lies on $\mathcal{C}$, so $`\mathsf{last}(f)\le\mathsf{end}(e)<\ell_0+8{,}192`$. For $W\ge 8{,}192$, or [7.1 days](../../code/wallets/paying-once/costs.out), the event $G$ is therefore empty and (a) says nothing, even if the approval has no expiry.

A party that can prove again outlasts that bound. Let the adversary hold the witnesses and the signatures of $f$, as a delegated prover may, and let the class allow it to mine a version that it proves. Call the run linked if an input of $f$ is spent at or below the first block that pays. The adversary sees this link, since it knows each input's $\mathsf{mk}$ or id. If no input is spent, then under the conditions of Theorem 4(c) of the specification it proves a new version on that chain and mines it. So the bound of (a) holds for as long as those conditions do. In the specification that is three to four epochs for a long approval of the scanning wallet, and until the branch changes for an approval of the channel wallet with no expiry.

### Both sides can be reached

The theorem states what a wallet must do. Each side also has a wallet with no memory that pays once and still pays, in a suitable class.

**Linking.** Let only the host hold the viewing key, let every view be a prefix of one chain $\mathcal{M}$, and let every other valid chain be such a prefix with one more block, which holds only one version and is not shown to the host. The event $G$ can occur in this class. The wallet has one account and spends only notes. It validates its whole view and lists its payments mined there by their change records, as in rule 7 below, and the user counts them. Every payment spends all the notes that are unspent on its view and lie below that view's default anchor, which we call the payment's anchor.

Suppose that $P$ and then $Q$ are requested, on views $`\mathcal{V}_P`$ and $`\mathcal{V}_Q`$, that a chain $\mathcal{D}$ mines both, and that $P$ is not mined on $`\mathcal{V}_Q`$. One of the two lies on the part of $\mathcal{D}$ that $\mathcal{M}$ shares, and above its own view, whose blocks are older than its approval. Let the anchor of $P$ be no longer than that of $Q$. The view $`\mathcal{V}_Q`$ is a prefix of a chain that mines $P$, namely $\mathcal{M}$ or $\mathcal{D}$. So the inputs of $P$ are unspent on it, and $Q$ spends them too. Now let the anchor of $P$ be longer, and take an input of $Q$. Either it was unspent on $`\mathcal{V}_P`$, and $P$ spends it, or an earlier transaction spent it on $`\mathcal{V}_P`$, which is a prefix of a chain that mines $Q$. Each case spends a note twice, against Theorem 1(c). So of the payments that a chain mines, all were on the screen when the last was approved. Call the wallet funded if its unspent notes below the default anchor of $\mathcal{C}$ cover the debt and fit one bundle, and the branch in force on $\mathcal{C}$ lasts through the fair blocks. In a restored run it plans on the view $\mathcal{C}$, so $W$ need only cover approval, proof and release. But it has only one payment in flight at a time.

**Waiting.** Theorem (wait, scan, floor) below gives the wallet. It works on the ledger with the signed floor, where the barrier holds too, in a class with forks of any depth.

There are other ways to meet a lost payment. A wallet can sweep its funds before the retry, or rebuild the very same txid, if seed and chain determine it. It can also choose inputs predictably. With no earlier plan on file, the specification's wallets lead with the oldest note that is worth more than its fee, so a restored retry usually conflicts with the first try. That fails if the note was in use, set aside, too old or not yet spendable at the first try, or if an earlier plan's input led instead (*Wallet and policy*, part 2). Waiting in turn is practical only if approvals expire soon. The channel wallet's approvals have no expiry by default, so against a party that can prove again it has nothing to wait for, and a retry after a restore pays twice if it picks other notes.

The theorem counts a debt as paid when the payment is mined. Schemes that let every try land and then refund the surplus pay once only in net, and fall outside it. We explore them in [paying an invoice once](invoice-once.md) and in the twin refund among the [smaller ideas](../../smaller-ideas.md).

[Kiayias et al.](https://eprint.iacr.org/2026/217) face the same choice in Cavefish, their light-client protocol, where a service provider may withhold a signed transaction. With one provider the client waits for it to expire, and with several the protocol makes the competing transactions mutually exclusive.

## The signed floor

Now let Alice keep her files. She pays Bob with her first note, in a payment that expires at height 100. At height 120 her wallet sees that it was never mined, and pays Bob again with her second note. Then a fork from height 95 overtakes the chain, and its block 99 holds the first payment.

One might hope that the retry dies with the abandoned blocks, since its anchor was among them. But the anchor is not signed. Anyone who holds the retry's witness, such as a delegated prover, can prove it again on the new chain, and Bob is paid twice. Validating every block would not have helped Alice, because the blocks that she saw were valid.

Her approval meant "pay Bob, given that the chain begins with these blocks". So we put that condition under the signature. Write $`\mathsf{rt}_r`$ for the root $\mathsf{rt}$ over the first $r$ blocks of a chain. The host judges its earlier payments against one such root, the *floor* $X$, and hashes $X$ into the word $\tau$. Through $\rho$ and the descriptor, the txid then commits to $X$. It does not show $X$, if the hash is ideal and $\tau$ also hashes a secret random word, though a delegated prover sees it. The proof must show that its anchor extends $X$. [Dashjr](https://bips.dev/115/)'s BIP 115 proposes a public form of this idea for Bitcoin, in which a transaction names a block that the chain must contain. Its first motivation is the same danger, a retry on different coins that a reorganization confirms beside the original.

### One path, climbed twice

A single Merkle path shows that one root is a prefix of another, like the consistency proof of a transparency log ([Dowling, Günther, Herath and Stebila](https://eprint.iacr.org/2016/452)). Take four blocks with roots $y_0,\ldots,y_3$. The path from $y_2$ has a right sibling $y_3$ and then a left sibling $H(y_0,y_1)$. Climb it once as it is, and once with the right sibling replaced by 0:

```math
H\big(H(y_0,y_1),H(y_2,y_3)\big)=\mathsf{rt}_4,\qquad H\big(H(y_0,y_1),H(y_2,0)\big)=\mathsf{rt}_3.
```

Left siblings cover earlier blocks and right siblings cover later ones. Erasing the right siblings therefore gives the root as it stood when the block was the newest.

**The floor edit.** For a path $\pi$, let $\pi^0$ be $\pi$ with every right sibling set to 0. The witness of the action statement gains words $\tau'$ and $y$, a bit $\mathsf{fl}$, and a path $\pi$ of $d_H$ steps under $`H_{\mathsf{node}}`$. The floor $X$ is the end of $\pi^0$ from $y$ if $\mathsf{fl}=1$, and 0 otherwise. The statement gains two conditions:

1. If $\mathsf{shown}$, then $`\tau=H_{\mathsf{floor}}(\tau',X)`$, under a tag of its own.
2. If $\mathsf{shown}$ and $\mathsf{fl}=1$, then $\pi$ leads from $y$ to $\mathsf{rt}$.

Transaction bodies, the statement that checks signatures, and the consensus rules stay as they are. The edit only adds conditions to a witness, so Theorems 1 to 3 and Theorem (link or wait) hold with it too.

The edit takes $2d_H+1=65$ hash calls. A group already takes 290, and more to verify the [history proof](../short-proofs/recursive-inner-proofs.md), which shows that its notes were not spent in earlier epochs: about 2,800 in the design's [81 kB variant](../../conventions.md#our-sizes), and about 3,700 in the 128 kB variant. Two of the design's circuits check the action statement, and both need the edit. The fuller one uses [3,119 of its 3,903 calls](../../code/wallets/paying-once/costs.out) in the first variant and 4,043 of 6,527 in the second. So the new calls fit, even with the 68 of the tree edit below. By this count, which is of hash calls only, the proofs keep their size.

There is one catch. If block 3 of our example is empty, then $y_3=0$ and $`\mathsf{rt}_4=\mathsf{rt}_3`$. A floor meant to say "four blocks, the last of them empty" says only "these three blocks", and a fork could put the old payment in the fourth. Odd lengths have no such trouble: if block 2 is empty, then $`\mathsf{rt}_3`$ contains $H(0,0)$ where $`\mathsf{rt}_2`$ has 0. So the host avoids a prefix of even length that ends in an empty block. It draws $\tau'$ fresh and uses a pair $(X,r)$ that is *tested*: a path of $d_H$ steps at position $r-1$, with all right siblings 0, leads from a word $y'$ to $X$, and $r$ is odd or $y'\ne 0$.

**Lemma (floor).** Consider a txid, one of whose descriptors opens to $`\rho=H_{\mathsf{rho}}(H_{\mathsf{floor}}(\tau',X),g)`$. Let a chain that is witnessed for the edited statement mine any version of it, by any prover, at height $h$. Assume that the hash calls are clean, counting those of the chain, of its witnesses, of the opening and of the test.

(a) If $(X,r)$ is tested, then $r\le h$ and $`X=\mathsf{rt}_r`$ on that chain.

(b) If $`X=\mathsf{rt}_r`$ on a chain, $r\ge 1$ and $`\tau=H_{\mathsf{floor}}(\tau',X)`$, then the two conditions can be met at every anchor of that chain of length at least $r$.

(c) A witness of the edited statement contains a witness of the original one.

*Proof.* We first prove a claim. If a path $\pi$ of $d_H$ steps at position $i$ leads from $y$ to $`\mathsf{rt}_{\ell}`$, then either $`i<\ell`$, or $i=\ell$ is odd and $y=0$. In both cases $\pi^0$ leads from $y$ to $`\mathsf{rt}_{\min(i+1,\ell)}`$.

Follow the path down from the root. Each call has the value of the tree's node at that point. That node is then not 0, so it is the value of a call too, and the two calls are the same. The lowest call gives $`2\lfloor i/2\rfloor<\ell`$, and shows that $y$ is the root of block $i$, or 0 if there is no such block. The left siblings are nodes over blocks below $i$, which the shorter chain shares, and the shorter chain's nodes to the right of the path are empty. This proves the claim.

(a) The txid fixes the descriptor, and so $\rho$. By the proof of Theorem 1, some group of the version has $\mathsf{shown}$ on this $\rho$, at an anchor of length $\ell\le h$. That group's floor is $X$, which is the value of a call and so not 0. Hence $\mathsf{fl}=1$, and the claim gives $`X=\mathsf{rt}_{r'}`$ for some $r'\le\ell$. Now apply the claim to the tested path and $`\mathsf{rt}_{r'}`$. The test rules out the second case, so $r\le r'$ and $`X=\mathsf{rt}_r`$.

(b) Take the root of block $r-1$ and its true path.

(c) The original statement leaves $\tau$ free. ∎

Part (a) asks nothing about where $X$ came from. If a lying server shows the host a prefix with false leaves, the host signs a payment that the true chain cannot mine. The floor binds only the leaves of the note tree, however. It says nothing of memos, of the sorted trees that record closed epochs, or of purely transparent transactions.

## The paying-once rule

With a floor, the host can reason about the future from one root. Before each new payment it goes through all its earlier ones, and asks of each: can a chain hold both this payment and the new one? Some it can rule out, because they share an input with the new payment or are already dead under the floor. Those that it cannot rule out and that pay the same address must be counted as paid, or else the new payment has to wait. The user sees the counted payments as a list of *rows*, and approves only if a debt is still outstanding.

### Terms

A *plan* is a bundle laid out with its randomness and its transparent part, if any, and a *request* asks the device to approve one. Each plan has one request. The *outputs* of a plan are its output actions and the mints and public outputs of its transparent part. The *end* of a plan bounds the height at which any version of it can be mined. It is the least of its expiry (if not 0), the last height of its branch, and $`\mathsf{end}(e_{\mathrm{max}})`$, where $`e_{\mathrm{max}}`$ is a limit on the epoch hidden in each descriptor. A plan is *pending* while its request is unanswered, and *stopped* once the host sends out no more versions of it. An earlier plan is *near* a request if it pays an address that the request pays, and *named* if the user names it as an earlier try.

Debts are counted by *kind*. Fix a set of kinds, each either an address outside the host's accounts or a class of outputs to one such address that the txid decides. Each debt has one kind. One output covers one debt of its kind, amounts are never added up, and a debt once incurred stays in the count.

Let $\ell$ be the length of the host's view of the chain, and $b$ the default anchor length. For plans with an expiry, $b$ is the multiple of 8 that lies 10 to 17 below $\ell$, and the default expiry is $b+56$, which is at most $\ell+46$. Two margins, $\mathsf{top}$ and $\lambda$, give the number of blocks by which a view may run ahead of the public chain or lag behind it. The design treats a block as *final* once it is 100 deep, and we put $\delta=100+\mathsf{top}$.

Every request has a tested floor $(X,r)$ with $r\le b$. A word is a *leaf* at position $(i,p)$ if a path of $d_I+d_H$ steps leads from it to $X$, with upper bits $i$ and lower bits $p$. A host *scans* if it holds a list of leaves for each of the $r$ blocks, computes $X$ from these lists, and searches them for the words of its plans. A host that scans knows when a word is not a leaf. A host on private reads sees only the paths that it is given.

### The rules

1. **Save.** The host saves plan and floor before the request leaves. It prepares one request at a time, and counts a saved plan as approved.
2. **Shape.** Every request is a bundle with fresh randomness and at least one output action. It spends only inputs of the host's accounts, and no input of a plan that is prior (rule 4). Its fee change returns to the paying account. A transparent part is signed only beside a bundle with an expiry, at the default floor.
3. **Floor.** Each $\rho$ carries $X$, mined inputs lie below height $r$, and versions use anchors of length at least $r$. The default is $r=b$, or $b-1$ if the test fails at $b$. The channel wallet lowers $r$ to the least length above its inputs that passes the test, provided that every plan excluded at $b$ is still excluded there, near and named plans keep their fates, no plan has an expiry or a longer floor, and no state was lost in the last $\delta$ blocks.
4. **Fates.** Each plan $P$ saved before the request gets the first of the following fates that applies, read under the request's floor.
   - $P$ is *prior* if the host finds the $\mathsf{cm}$ of one of its output actions as a leaf.
   - $P$ is *excluded* if it passes one of six tests:
     - (M1) It shares an input with the request.
     - (M2) Its end is below $r$, and the host scans.
     - (M3) A nullifier of one of its inputs is a leaf, and the host either scans or finds a different leaf at the position in that block where the $\mathsf{cm}$ of an output action of $P$ would lie.
     - (M4) Another saved plan spends one of its inputs, and that plan's fee change is a leaf.
     - (M5) Its floor has length $r'\le r$, and differs from the end of $\pi^0$ for a path $\pi$ of $d_H$ steps at position $r'-1$ that leads to $X$.
     - (M6) A plan saved before it makes one of its inputs, and is excluded.
   - $P$ is *live* if the host sees it mined on its view, or if it is signed, not stopped and valid on that view.
   - Otherwise $P$ is *open*.
5. **Conflicts.** No request leaves while a near plan is open, or a named plan is live or open. To get past such a plan, the request shares an input with it, follows a canceling payment that spends one, or waits. A plan is stopped when it is dropped or refused, and a signed reply stops older plans on the same inputs. Live and pending plans lock their inputs against being picked for other payments.
6. **Rows.** The fates are worked out with the request and shown with it. For each kind that the request pays, the user counts the outputs of that kind in prior plans, in live plans and in the request, and approves only if they number at most the debts of that kind incurred so far.

Test (M2) needs a scan. In its place, a host on private reads may take a plan's end as past once its epoch is closed and $\delta$ deep. This shortcut relies on forks being shallow, and the theorem leaves it out.

### A wallet that keeps its files

The setting for both theorems is the ledger with the floor edit, its original note tree and no virtual action, on one schedule of branches and parameters that the host uses too. One honest host serves the accounts from their birth, and each debt takes one output. We assume the following.

- *Clean calls.* The hash calls of the chains, of their witnesses, of the transparent pool and of the host are clean, and no two plans have the same $\tau'$.
- *Approvals.* No signature is forged. Every signature under the accounts' keys is on the txid of a request that the user approved, and a transparent input of the accounts is spent only beside a bundle whose txid is so signed.
- *Ids.* The txid fixes the transparent part. The id of a mint or a public output hashes the txid of the transaction that makes it, and a transparent input is an output made earlier on the chain.

**Theorem (paying once).** Let the host keep all its files, and let every approval follow rules 1 to 6, with (M1) to (M6) as the only tests. Then no witnessed chain holds more approved outputs of a kind than there are debts of that kind, whatever forks occur, whatever views the host is shown and whoever proves its payments again.

The proof needs two lemmas: where notes come from, and what the host learns from $X$. Say that a plan $P$ *makes* a note if the note's nonce $\psi$ is hashed from a $\rho$ of $P$, as for an output, or is the last descriptor of $P$, as for the fee change. It also makes the mints and public outputs of its transparent part.

**Lemma (origin).** Let $P$ be a plan that the host laid out by rules 2 and 3. If a witnessed chain holds something that $P$ makes, then it mines a version of $P$.

*Proof.* For mints and public outputs, the id gives the txid. So take a note. The tag of $\psi$ shows that it was made by a bundle $z$, as an output or as fee change, and in both cases a descriptor of $z$ opens to a $\rho$ of $P$. By the proof of Theorem 1, $`\rho=H_{\mathsf{rho}}(\tau,g)`$ for a $g$ that names an input of $z$. The plan $P$ opens $\rho$ too, so $g$ also names an input of $P$, which belongs to the host's accounts. By Theorem 3(a) for a note, and by our assumption for a transparent input, the txid of $z$ was approved. So $z$ is a version of some requested plan $P'$. The txid fixes the descriptors, so $P'$ has this $\rho$, and with it the $\tau'$ of $P$. Hence $P'=P$. ∎

**Lemma (leaves).** Let $`X=\mathsf{rt}_r`$ on a witnessed chain $\mathcal{C}$.

(a) If a word is a leaf at position $(i,p)$, then $`i<r`$, and the word is entry $p$ of block $i$ of $\mathcal{C}$, or 0 if that position is empty.

(b) If the host scans, then its lists hold every leaf of the first $r$ blocks of $\mathcal{C}$, at the same position.

*Proof.* (a) After $d_I$ steps the path is at the value of a call, which is not 0. The claim in the proof of Lemma (floor) gives $`i<r`$, and makes that word the root of block $i$. Follow the path down the block's tree in the same way. (b) A leaf of $\mathcal{C}$ is the value of a call, so it is not 0, and its true path leads to $X$. Apply the argument of (a) to this path in the tree that the host computed. ∎

*Proof of the theorem.* Fix a witnessed chain $\mathcal{C}$ and a kind. Consider the approved plans with an output of that kind that $\mathcal{C}$ mines. Each is mined once, by Theorem 1(e). Let $Q$ be the one saved last, with floor $(X,r)$. By Lemma (floor)(a), $`X=\mathsf{rt}_r`$ on $\mathcal{C}$.

We use throughout that the txid fixes the descriptors, and through them the kind, the $\mathsf{cm}$ and the order of all actions. The $\mathsf{cm}$ of an input fixes its $\mathsf{mk}$. Different plans differ in $\tau'$, and so have different txids.

We show, by induction on the order of saving, that no plan $P$ excluded at the request of $Q$ is mined on $\mathcal{C}$. Suppose that $P$ is mined, at height $h$.

- (M1) Two bundles spend one note, against Theorem 1(c), or a transparent id recurs.
- (M2) The validators' tests of expiry, branch and $h\le\mathsf{end}(e)$, and the test $`e\le e_{\mathrm{max}}`$ of the action statement, put $h$ at or below the end of $P$, and so below $r$. The $\mathsf{cm}$ of an output action of $P$ is then a leaf of block $h$. By Lemma (leaves)(b) the scan finds it, and $P$ is prior.
- (M3) By Lemma (leaves)(a) and its tag, the leaf is the word $`\mathsf{tg}_0`$ of a spend on $\mathcal{C}$ with the input's $\mathsf{mk}$. By Theorem 1(c) that spend is the one in $P$, so $P$ lies in that block, below $r$. A scan then makes $P$ prior, as in (M2). Otherwise, every version shows its pairs in the order of its actions, and a block lists their words $`\mathsf{tg}_0`$ together in that order (§5 and §9 of the specification). So the position that the host computed holds the $\mathsf{cm}$ of the output action, and by Lemma (leaves)(a) no other word is a leaf there.
- (M4) The fee change is a note on $\mathcal{C}$, so by Lemma (origin) the other plan is mined. It shares an input with $P$, and (M1) applies.
- (M5) The claim in the proof of Lemma (floor) makes the end of $\pi^0$ equal to $`\mathsf{rt}_{r'}`$, and Lemma (floor)(a) does the same for the floor of $P$.
- (M6) The input was made on $\mathcal{C}$, by Theorem 1(b) or our assumption on ids. By Lemma (origin) the plan that makes it is mined, against the induction hypothesis.

Every other mined plan of the kind was saved before $Q$ and pays an address that $Q$ pays, so it was near. It was not excluded, and by rule 5 it was not open. So it was prior or live, and its outputs were counted with those of $Q$ when the user approved $Q$. ∎

The proof does not use the locks, the treatment of named plans or the conditions for lowering $r$. Those serve privacy, and keep payments from blocking each other.

### A wallet that loses its files

After lost files, the chain has to stand in for the saved plans. That works once every lost plan has ended below the floor, because then it is either under $X$ or dead. Divide the host's life into *runs*, in each of which it keeps its files. A run begins at every start at which the host cannot vouch for its files. A stateless wallet cannot tell an old backup from its latest state, so it begins a run at every start. Runs follow one another, which excludes clones. In rules 1 to 6, *saved* now means saved in this run and still held.

7. **Wait, scan, floor.** This rule is for the scanning wallet.
   - *Expiry.* Every request has an expiry other than 0, and at most $\ell+46$.
   - *Wait.* At the start of a run, the host gets the viewing keys of all its accounts from the device, fetches the chain, and saves $t_0=\ell+\lambda+\mathsf{top}+46$. Every request has $r>t_0$. The host may drop a saved plan after raising the saved $t_0$ to the plan's end.
   - *Validate.* The host scans, and the $r$ blocks from which it computes $X$ are a chain that it has checked as a validator does.
   - *List.* It tries the change record in the memo of every bundle in those blocks, under every memo version of the schedule. If one opens under the keys of one of its accounts and its txid is not that of a saved plan, the host reads the bundle's outputs and counts it as a prior plan in rule 6.

The last part needs a memo that the payer can read. In the specification's memo, the change record opens under a key derived from the account's viewing key, and the outgoing viewing key recovers the address, the value and the text of each payee's note (*Scan* and *Sent* there). Mints and public outputs are in the clear. So for every version of a plan that an honest host made, the record opens and the outputs are read correctly. We take kinds that these data decide, and accounts whose keys follow from the seed.

One assumption concerns time.

- *Margin.* If a request was made on a view of length $\ell'$, and a later run starts on a view of length $\ell$, then $\ell'\le\ell+\lambda+\mathsf{top}$.

It holds if the public chain never gets shorter, no view at a request is more than $\mathsf{top}$ blocks longer than it, and no view at a start is more than $\lambda$ blocks shorter.

**Theorem (wait, scan, floor).** Let every approval follow rules 1 to 7, let the chains that the host validates be witnessed, and assume the margin.

(a) *Paying once.* No witnessed chain holds more approved outputs of a kind than there are debts of that kind, however often the files are lost, whatever forks occur and whoever proves the payments again.

(b) *Still paying.* Let a run start on a view of length $\ell$, and let its views from then on be the growing prefixes of one chain $\mathcal{C}$, on one branch. The host can make its first request at a length of at most $\ell+\lambda+\mathsf{top}+65$. At that request, let every bundle that it lists be approved, let $\mathcal{C}$ so far hold fewer approved outputs of the kind than there are debts, and let the plan pay one output of the kind from unspent notes below $r$, under the hypotheses of Theorem 4(c) of the specification. Then rules 5 and 6 let the user approve. If no other request is made, a version at anchor $b$ that meets the conditions of Theorem 4(c) on sizes, the proof system and the transparent pool can be mined alone in each block up to the expiry, at least 39 blocks later, until the plan is mined.

*Proof.* (a) Fix $\mathcal{C}$ and a kind, and let $Q$ be the plan requested last among those of the kind that $\mathcal{C}$ mines. Lemma (origin) speaks of all the host's plans, saved or lost. So the previous proof shows that the mined plans of the kind that were saved at the request of $Q$ were counted.

Let $P$ be another one. If it comes from an earlier run, where it was requested on a view of length $\ell'$, then its end is at most $\ell'+46$, and by the margin this is at most the $t_0$ of the run of $Q$. If it was dropped in this run, its end is at most $t_0$ too. So $P$ is mined below $r$, and the $\mathsf{cm}$ of one of its output actions is a leaf there. By Lemma (leaves)(b) it is also a leaf of the chain $\mathcal{V}$ of $r$ blocks that the host validated. That chain is witnessed, so by Lemma (origin) it mines a version of $P$. This version has the memo and the transparent part of $P$, since the txid fixes them. So the host listed it, with the outputs of $P$, and the user counted them.

(b) The least multiple of 8 above $t_0$ is $b$ from a length between $t_0+11$ and $t_0+18$. If it is $t_0+1$ and fails the test, the next one serves, at length $t_0+19=\ell+\lambda+\mathsf{top}+65$. In every other case $b$ or the odd length $b-1$ passes and exceeds $t_0$. No plan is saved yet, so rule 5 is met. The rows are approved plans mined below $r$, each listed once with its true outputs, so the count of rule 6 is at most the number of debts. Theorem 4(c) gives witnesses for the original statements, by an argument that does not depend on how $\tau$ was chosen, and Lemma (floor)(b) supplies the two new conditions. Only approved plans can spend the inputs (Theorem 3(a)), and all earlier ones have ended. So the inputs stay unspent, and by Theorem 4(e) the version keeps passing. ∎

This is the waiting side of the barrier. Take the class of executions that respect the margin and in which only the host holds the viewing keys, call the wallet funded if the branch in force on $\mathcal{C}$ lasts through the fair blocks and a scan of $\mathcal{C}$ finds enough unspent notes for a plan as in (b), and let approval, proof and release take $D\le 33$ blocks, which the specification's rule for release allows. For $W=\lambda+\mathsf{top}+66+D$ the wallet pays once and pays within the fair blocks, unless the ledger fails or a stranger guesses a record that opens under its keys. The run starts on the view $\mathcal{C}$. The event $G$ is empty, since every lost approval ends by height $\ell_0+\lambda+\mathsf{top}+46$.

Three of the conditions may look dispensable, but each has an attack.

- *The margin.* Take $\lambda+\mathsf{top}=10$. Alice approves $P$ at length 1,002, with floor 992 and expiry 1,048, and loses her files. A server starts her new run on the first 940 blocks, so $t_0=996$, and then hands over the true blocks up to 1,010. She approves $Q$ with floor 1,000, and the chain mines both.
- *Validation.* The floor binds leaves and not memos. A server that shows the true leaves beside a garbled memo hides a mined payment from a host that checks no proof. With the tree edit below, the floor binds the memos, and validation can be dropped (Corollary (both edits)).
- *The change record.* A host that lists only the bundles whose inputs it knows can be blinded. The payer of those inputs makes the same notes again on a fork, with memos that do not open.

### What the rules cost

The floor gives up part of the freedom to prove a payment again. By design, a fork that changes the leaves under the floor voids the approval. Otherwise a payment can still be proved again, at any fee within its cap, on anchors at the floor or later, though not on earlier ones. The specification's games for re-proving and for raising the fee, in Appendix B, require this for older anchors as well, for as long as validators hold them. Those games are therefore lost for payments at the default floor: all of the scanning wallet's payments, and some of the channel wallet's. Rule 5 has a price too: canceling payments cost fees, and if a request shares an input with an abandoned plan, any party that saw both can link the two. Without rule 7, the host keeps its saved plans for life.

In return, nothing in rules 1 to 6 needs a note to be final before it is spent. By default the channel wallet waits until a note is 100 blocks deep, and it could instead [spend any note below its anchor](../../goals.md#r25). In [a simulation](../../code/wallets/paying-once/README.md) without forks, this cuts the mean wait to forward a newly received payment from 140 minutes to 30, and the 99th percentile from 183 minutes to 62. The simulation assumes that the user gives the order ten minutes after receipt on average, and that the servers for private reads lag by 8 to 32 blocks. Without an expiry the anchor is only 8 to 15 blocks deep, so a fork of about that depth can now void an approval, and those built on it, where before it took 100.

Rule 7 holds the scanning wallet back after a start for 57 to 64 blocks, or 71 to 80 minutes, plus the two margins, and for 65 when an empty block moves the floor.

Validation adds the block proofs to what it reads. At one proof of [107 kB](../../conventions.md#our-sizes) per block, as in the design's 128 kB variant, and 1,152 blocks per day that is 0.12 GB per day, beside [about 2 GB](../systems/daily-reads.md) for the scan at ten payments per second. A block of that variant may hold [19 such proofs](../../code/systems/recursive-design-specification/options/options.out), so miners can raise the 0.12 GB to over 2.3 GB. These are rates per day of the chain's age, because a host with no files and no trusted checkpoint validates from genesis at every start. At this load and one proof per block, it [reads 0.76 TB](../../code/wallets/paying-once/costs.out) for each year of chain, and holds the validators' sets of 0.4 to 0.8 GB. The validated chain can be cached under a MAC, since an old copy is still a validated chain. The cache saves work only: $t_0$ comes from the view after the host has caught up.

The scan alone could begin at the wallet's *birthday*, a height before its first use that the user keeps with the seed. It needs at most $d_H$ nodes over the earlier blocks, and every floor must be longer than that height. Every plan is then mined above the birthday, by Lemma (floor)(a), and the proof of Lemma (leaves)(b) reads only the nodes over later blocks and their siblings. The reads shrink only if validation begins there too, from a checkpoint that the host trusts to lie on a witnessed chain (Theorem 4(b) of the specification).

### Where they stop

Theorem (paying once) is about safety. It does not say that a payment ever gets out, and sometimes none does: an open plan from an account that can no longer sign can block further payments to its payee. Under rule 7 every plan ends within 46 blocks, so nothing stays open, but a holder of the viewing key can plant records that the user must count.

Neither theorem covers cloned or malicious hosts, or co-signers. Two copies that run side by side can each pay the same debt before either sees the other's payment. Both theorems rely on the user to read every row, and a debt that moves to a new address has left its kind and may be paid again.

A host on private reads cannot follow rule 7, because it cannot tell that a word is absent. For the channel wallet, paying once after lost files or a start from an old backup is an open problem. Its only guard is the choice of inputs, which the rules leave free, and a scanning wallet whose user skips the wait has no other. Always leading with the oldest note can cost an extra action, and a thriftier pick weakens the guard: the first try may not have spent that note, and then its retry pays twice.

## Two routes without a floor

### Descent

A transaction can depend on part of the chain without signing a prefix, simply by spending a note made there. Suppose that an earlier payment has been displaced by a *rival*, another of the wallet's transactions that spent one of its inputs. Let the retry spend the rival's change. Any chain that holds the retry then holds the rival, and so cannot hold the earlier payment. If there is no rival, the retry shares an input with the earlier payment directly. This needs no change to the ledger.

Lean proves that a chain which spends the rival's change has mined the rival, if the rival has no transparent input and its account signed no other transaction that makes a note with the same nonce. Whether a whole wallet built on descent pays once is open. One obstacle is liveness: if the rival is missing from the files, the retry has no change to spend, and payments to that payee stall.

Descent needs an input to share, and a newly received note can vanish in a fork. A circuit edit can supply one: a dummy input of value 0, whose nullifiers come from a fresh key. The key alone is not enough. A dummy mined in epoch $e$ leaves only $`\mathsf{nf}_e`$ with the validators, and a retry proved for epoch $e+1$ no longer shows that word. So we hash an epoch into the dummy's key as its *date*, ask for the proof that it was unspent in each epoch from that date on, as for a real input, and refuse a version whose epoch lies before the date. The key also hashes the action's blinded account key, so that only a bundle signed by that account can show its nullifiers. Two plans with the same *dated dummy* then clash as if they shared an input. A payment carries one from its first try if none of its inputs is $\delta$ deep or is change from a saved plan of the account.

### Chained change

Could the chain keep the wallet's memory for it, so that [clones and rollbacks are harmless](../../goals.md#r39)? Hide a log of past payments under a change note. Each payment to a shielded address must spend that note and make a new one with the log extended, and the device shows the log before the user approves. Two payments built on the same log spend the same note, so at most one is mined. A payment built on a later log shows the user the earlier one. This is the linking side of the barrier, taken on every payment. [Kaptchuk, Miers and Green](https://eprint.iacr.org/2017/201) give state to a stateless enclave in this way: on Bitcoin each step spends an output of the step before, so the rule against double spends keeps the steps in one line. [Wüst et al.](https://eprint.iacr.org/2019/857) use a similar dependence on the latest on-chain state to let stateless servers execute contracts.

There is one log for each payee's address. It must be started only once. So every address carries an issue date, and the log starts with a virtual action, a dated dummy with that date and with a key fixed by account and address, both of which the device checks. Such a dummy can be mined only once on a chain. Each request carries a date too, which goes into its entry, so the user need read back only to the day when the debts began.

**Conjecture (chained change).** For one shielded address and one account, a debt is paid at most once, whatever hosts, clones or fewer signers than the threshold do, under the following conditions.

- The chain is witnessed, with no collision or forgery. Keys, the form of change notes and the rules are fixed for the account's life, and no plan is funded from the transparent pool.
- The device refuses a request dated before the last entry of the log.
- The user knows the day of the first debt of that kind that is still counted. A kind's debts are struck off only together, when all are paid and deep in the chain.
- The user approves only requests dated between that day and the current one, and reads and obeys the whole list, however long, back past that day or to the start of the log.

The evidence is its ledger half, which is proved in Lean. Let every signature of the account come from an approval that passes the device's checks on logs, or from an approval of a whole bundle outside the logs that makes no note in the form of their change notes. Suppose that every approval on the logs that pays a kind enters it in one log, that this log is started once, that each approval respects the count in the part of the log that it shows, and that this part reaches back far enough. Then the shielded outputs of that kind which these approvals have mined number at most its debts. The device's checks tie each output to an entry that describes it and has the request's date, and we take kinds under which such an entry counts. A log whose address fixes its date is started once. Public payouts are counted by the entries shown for them, and payments approved outside the logs are not counted.

A debt that moves to another address can still be paid twice, a clone can displace a live payment, and the number of payments to one address is capped. The log's note can add a spend and an output to each payment, so throughput falls if everyone uses it. In the model's *strict* mode every approval shows a log common to the whole account. That counts a kind whatever address it pays, but the account can then make only one payment per block.

## Shared accounts

A shared account has a *roster* of keys, one to a *seat*, and a threshold of them must sign. No member's seed determines the other members' keys, so a member cannot restore the account from the seed alone. The recursive design relies on a backup copy of the roster, which passes through untrusted hosts. A malicious member can overwrite it or withhold it, and if all honest members lose their copies, the others control the account (Appendix I of the specification).

We put the roster on the chain instead. All members sign one *setup payment*, whose memo holds the roster encrypted to each member's seed. Before it signs, each device reads that memo just as a restored wallet would. The payment spends one note, which somebody has first paid to a special address derived from the roster and the threshold. That address needs the signature of every seat, whatever the threshold, and the account's viewing key commits to the note's $\mathsf{mk}$. So that note's nullifier, once on the chain, is evidence that every honest member has signed and can find the roster again. No backup copy is kept. Each device writes its own key and its own part of the viewing key into its seat before it hashes the roster for the comparison below. It approves a roster only with no key twice and a threshold from 2 up to the number of seats, and then marks it with a tag. It signs the setup payment only if the memo opens to a roster with its tag and the payment spends that note alone, and it shows addresses and signs for the account only on a roster with its tag.

The members compare one 256-bit word, the hash of the account's signing policy, and match it each time they approve a roster, retries included. The word shows that all devices were given one roster, but not who else is on it. A host could add as many seats of its own as the threshold, and the honest devices would still show one word. So each member also reads the threshold and the number of seats on the screen, and checks them against the group that means to share the account. The members keep the word on paper until the setup payment is final, which takes about two hours from when it is mined. They must also never reuse an account name.

The following is proved in a Lean model of the scanning wallet's device. It assumes that the word is compared in this way, that no other seed gives an honest member's key, and that nobody forges a signature or the tag with which a device marks a roster that it has approved.

- Whatever the hosts do, an address that an honest member's device shows belongs to the policy that was compared, whose seats are distinct and include those of all honest members. The account's shielded notes move only with that policy's approval. So if fewer seats than the threshold are corrupt, an honest member approved each spend. Transparent outputs are not covered, and their threshold may be lower.
- If addresses are handed out only once an honest member's host has seen the nullifier on a true and final view of the chain, then every honest member signed before any payment to those addresses. Each recovers the roster and its own seat from its seed and the chain, and any set of them that reaches the threshold can sign for the account.
- With the signed floor, the guarantee that all honest members signed first needs no honest host. An honest member's device shows the address together with a root to which the nullifier climbs, and the payer's device checks that the payment's floor extends that root. The payer's device must get address and root as they were shown, for instance by comparing one fingerprint of both, since an older root would pass its check too.

The model leaves the device's check of the memos on the setup payment's outputs as a parameter. It also covers issuing addresses from several hosts, and restoring by a scan of short hints in memos, but not the channel wallet on several hosts.

A threshold does not by itself make an account pay once. In a 2-of-3 account, one corrupt member can have each of the two honest members co-sign a separate payment of the same debt.

Bundles funded by several accounts are treated in [co-funded bundles](co-funded-bundles.md), whose Theorem S(d) bounds each account's loss, for the scanning wallet's device and memo, if shared accounts are set up soundly.

## Notes in the transaction-id tree

One of the goals that we take from [Tachyon](../../01-tachyon.md) is that [validators do not rebuild an accumulator over the whole block](../../goals.md#r33). Ours build two trees for every block: the note tree, and the tree of transaction ids that the header commits to. The second is built on *wtxids*, which hash a txid together with the proving data, so it already commits to the notes that bundles make. If we lay it out for short paths, a spend can prove inclusion there, and the first tree can go.

A block's bundles come in *stamps*, each a proof with the bundles that it covers. A note's path climbs from its $\mathsf{cm}$ to its bundle's wtxid, then to the stamp, the block and the chain.

**The tree edit.** Write $`\mathsf{Tree}_{\mathsf{tag}}^{d}(l)`$ for the root of the Merkle tree of depth $d$ over the list $l$ under $`H_{\mathsf{tag}}`$, and $`\mathsf{tree}_{\mathsf{tag}}(l)`$ for the same at the least depth that holds $l$.

- *Bundles.* For $i=0,1$, hash a bundle's words $`\mathsf{tg}_i`$ by fours with $`H_{\mathsf{pairs}}`$, padding the last four with 0, and let $S_i$ be $`\mathsf{tree}_{\mathsf{proving}}`$ of the results. Put $`\mathsf{wtxid}=H_{\mathsf{wtxid}}(\langle e,\mathsf{fee}\rangle,\mathsf{cm}_{\mathsf{chg}},\mathsf{digest},\mathsf{txid},S_0,S_1)`$, where $\mathsf{digest}$ is the stamp digest of §8 of the specification, which is 0 for mined bundles.
- *Blocks.* A block's *members* are $`\mathsf{mem}_0`$, which is $`\mathsf{tree}_{\mathsf{block}}`$ of its mints' $\mathsf{cm}$, and for each stamp $i\ge 1$ the word $`\mathsf{mem}_i`$, which is $`\mathsf{tree}_{\mathsf{block}}`$ of that stamp's wtxids. The block root is $`\mathsf{Tree}_{\mathsf{node}}^{14}(\mathsf{mem}_0,\mathsf{mem}_1,\ldots)`$, or 0 if the block has no stamp and no mint. The header hashes it with the numbers of stamps and mints and with the stamp digests, and $\mathsf{rt}$ is built on the block roots as before. A block has fewer than $2^{14}$ stamps and at most $2^{13}$ mints, and a stamp has at most $2^{13}$ bundles. The design's caps of 4,095 actions per bundle and $2^{16}$ leaves per block stay.
- *Inclusion.* The prover gives a word $\omega$. Either $\omega=\mathsf{cm}$, or $\omega$ opens as a wtxid in which $\mathsf{cm}$ is $`\mathsf{cm}_{\mathsf{chg}}`$ or is one of four words whose $`H_{\mathsf{pairs}}`$ climbs to $S_0$ in at most 10 steps under $`H_{\mathsf{proving}}`$. Then $\omega$ climbs at most 13 steps under $`H_{\mathsf{block}}`$, and exactly $14+d_H=46$ under $`H_{\mathsf{node}}`$, to $\mathsf{rt}$. The last $d_H$ bits of the path name the block, and the statement reads the note's birth epoch from them.

At two words per hash call, a path takes $2+10+3+13+46=74$ calls in place of 57, so a group of four takes 68 more. With clean calls a member also fixes the txids of its bundles, and so $\mathsf{rt}$ now commits to their memos.

**Lemma (tree).** Assume that the hash calls are clean.

(a) Let a word be the value of a call under a tag other than $\mathsf{block}$ and $\mathsf{wtxid}$, and let it pass the edited inclusion test at a chain's $\mathsf{rt}$. Then it is a $`\mathsf{tg}_0`$, a $`\mathsf{cm}_{\mathsf{chg}}`$ or a mint's $\mathsf{cm}$ of the block that the path names.

(b) Theorem 1 of the specification holds on witnessed chains of the edited ledger, with fixed parameters and no virtual action.

*Proof.* (a) Paths now vary in length, and the tags keep the levels apart. Every true node is 0 or a value under the tag of its level, and every word on the path is the value of a call, so it is not 0. From $\mathsf{rt}$ down, the 46 calls are therefore the tree's own, and they end at a member of the block named. Below it, the calls under $`H_{\mathsf{block}}`$ are the member's. Since $\omega$ has another tag, it is not an inner node, so it is a mint's $\mathsf{cm}$ or a wtxid. If $\omega$ is the word being tested, its tag rules out a wtxid, so it is a mint's $\mathsf{cm}$. Otherwise it is a wtxid and its opening is the true one, and we descend $S_0$ in the same way, where padding is 0.

(b) The proof of that theorem reads the path only to place a spent $\mathsf{cm}$ among these words of the block named, and to take that block's epoch as the birth epoch. ∎

The lemma is about parsed blocks, and does not cover byte formats, circuits, the transparent pool or wallets.

The two edits combine well, because the floor then binds the memos. On the ledger with both, let a host *scan* by holding the bodies, mints and transparent parts of the first $r$ blocks, computing each txid and wtxid from them, and computing $X$ from those. Its *leaves* are the words $`\mathsf{tg}_0`$ and $`\mathsf{cm}_{\mathsf{chg}}`$ of these bodies and the $\mathsf{cm}$ of these mints.

**Corollary (both edits).** On the ledger with both edits and fixed parameters, Theorem (wait, scan, floor)(a) holds when this scan replaces *Validate* in rule 7 and *List* runs over the bodies scanned. The host checks no proof, and nothing is assumed of its view but the margin.

*Proof.* Lemma (floor) reads only the tree of block roots and the source of nonces, which the tree edit leaves as they are. Theorem 1 holds by Lemma (tree)(b), and the proof of Theorem 3 does not read $\mathsf{rt}$. So Lemma (origin) holds for $\mathcal{C}$, and $`X=\mathsf{rt}_r`$ there. Follow the paths of Lemma (tree)(a) down the host's trees and those of $\mathcal{C}$. Both have the same mints and wtxids in each block below $r$. A wtxid fixes its fee change and its txid. The txid covers the number of pairs, so the wtxid fixes the pairs too, whatever the padding. So the leaves agree block by block, which is all that (M2) to (M4) use when the host scans. A plan that is not saved and is mined below $r$ has its txid among the host's, and with it the memo and the transparent part. ∎

[The wallet that finds its payments from seed and chain](seed-chain-payment-recovery.md) also builds on both edits. It does not scan, and paying once is open for it.

The tree edit meets the goal only in part. Validators still build the transaction-id tree over each block, and they still sort each closed epoch's words into an *epoch tree*, in which old notes prove that they were not spent. They could accept that tree from anyone who proves it correct, which moves the work to one prover, who must both sort and prove. Given witnesses and clean calls, Lean proves that the proved tree of a closed epoch is the one that sorting would give. The all-ones word pads these trees, so here it must have no preimage either, as the specification assumes, and the proof's counters must have at least $12+d_I+2=39$ bits, for epochs of $2^{12}$ blocks.

## Two smaller repairs

**Bundles with no input.** Nonces descend from an input, so the design refuses a bundle that has none. Its privacy games let an honest party ask for such a bundle, and the refusal loses at least one game (Theorem 8(a) of the specification; 8(b) gives the privacy that does hold). A variant accepts the bundle and has it publish one extra pair, the two nullifiers of a key that hashes a date with the last descriptor's commitment to the signing keys. Validators test this pair like any other. The nonces can descend from that key only in a bundle that shows the pair, and the circuit then treats the key as a dated dummy: it asks for a proof, which takes the place of no input's, that the key was unspent in each epoch from its date on, and it refuses a version whose epoch lies before the date. The pair is asked of every bundle with no transparent input and $v^{\mathsf{bal}}+\mathsf{fee}\le 0$. That class holds all bundles with no input, and also those with inputs that pay no fee and send nothing to the transparent pool. Public data decide the class, so the pair does not show whether a bundle has inputs. Lean proves that this variant still conserves value, spends no note twice and mines no txid twice. Whether it wins the privacy games is open.

**A second look-ahead.** The channel wallet shares a key with each payer, and the payments on that *channel* are numbered. If $n$ is the highest number that the payee has seen, it asks only for the numbers from $n-1$ to $n+2$. So a holder of the channel's key can hide the next true payment until a full scan, by planting two entries of negligible value that push the window past it. In the design's Lean definition the window of a new channel reaches to 3, and there one entry is enough. The repair is to ask as well for the least unseen number and the one after it. In a Lean model that keeps only the numbers, and leaves a number that was posted before to the design's list of repeated tags, this reader misses no entry from a sender who follows the numbering rule, counting only its own payments, whatever is planted, as long as its state holds the numbers that the sender has used so far. (A backup on chain keeps that true if it holds, beside $n$, the least unseen number and whether the next one was seen.) It also finds everything that the original reader finds.

## What Lean checks

[The Lean models](../../lean/wallets/paying-once/README.md) extend the model of the recursive ledger. Their theorems about chains take a witnessed chain and a list of clean calls as hypotheses. For Lemma (tree)(b), the list includes the calls of the original trees and anchors on the same leaves. Instances on a toy hash show that the hypotheses can be met. For the floor and the tree edit they are at this page's depths and within one epoch (`floor_at`, `ledger_at`). Other runs delete a check or a premise and show the attack. [A count of the circuit's operations](../../lean/wallets/paying-once/signed-floor/SignedFloor/CircuitOpCount.lean) gives the 290 and 65 hash calls. It is a program that runs in the interpreter, not a theorem. The three theorems, Lemma (origin) and Corollary (both edits) are argued on paper, on the lemmas below.

| Result | Lean |
| --- | --- |
| Lemma (floor)(a); (b) | `read_len`; `floor_complete` |
| Lemma (leaves)(a); (b) | `read_lt`, `read_at`; `read_blk`, `floor_bind`, `floor_form` |
| Tests (M3) and (M5) | `Fam.Ok.place`, `lay_of`; `read_off` |
| An untested floor that fails to bind; the fork without the floor | `flr_runs`; `fork_at` |
| Descent on the ledger | `kid_on`, `desc_out`, `desc_fee` |
| Chained change on the ledger; one start; threshold accounts; strict mode | `Fam.Ok.pay`, `payX`; `oneD`; `logged_quorum`; `KRun.strict` |
| The dated dummy | `donce` |
| Shared accounts: policy; spend authority; added seats | `Safe.policy`; `Safe.spend`, `spend_honest`; `extra_seats`, `gate_join` |
| All honest members signed; the roster is found; under the floor | `ready_show`, `ready_word`; `Safe.restore`; `floor_join`, `flrJ_of` |
| From the device's replies to these hypotheses; the compared word | `gate_world`, `gate_spend`; `word_named` |
| Two quorums with no honest member in common | `split_quorums` |
| Lemma (tree)(a); (b); a member fixes its txids | `path_any`; `ledgerT`; `mem_txid` |
| A proved epoch tree | `record_runB`, `recordT` |
| Bundles with no input; which bundles show the pair | `Safe.ledger`, `Safe.block`; `Safe.shape`, `class_of` |
| The second look-ahead; the planted entries | `plants`, `dominates`; `fault` |
