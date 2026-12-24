# The prime design: Tachyon's structure on a hash-based recursive proof

How much of Tachyon's layout can stay once its curves are gone? [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, uses a group for its proofs and for three things around them: value commitments that add, keys that can be shifted into unlinkable ones, and short commitments to sets. The *prime design* keeps the layout and does these jobs with hashes. Sums and shielded signatures move inside a hash-based recursive proof, and sets become hashed lists and sorted Merkle trees. The name is the prime mark, as in $x'$.

Much of the structure survives. Validators check for double spends against recent history only, and a service that holds no keys can prove the rest. Anyone can merge proofs. The ledger lets a signed payment be proved again, or have its fee raised up to a cap, under the same transaction id (txid). For a model of the rules, we prove in Lean that the shielded pool creates no value, that no note is spent twice, and that no more is taken from an account whose keys are safe than its signing device showed. The proof assumes that witnesses can be extracted from recursive proofs, that the hash and the signatures hold, that no transparent coin is spent twice, and that devices approve only what the model's device accepts.

The price is a proof of 107 kB on chain, against 17.7 kB for Tachyon's. Some proving must also follow the signature, and validators must sort old history. The weak parts are at the edges: the signing device asks a great deal of its owner, our wallets can lose track of funds along with their files, and no privacy theorem covers the default device.

The proof system is that of the [recursive design](recursive-design.md), a hash-based ledger with a layout of its own. The [hash-node](hash-node-design.md) and [lattice-node](lattice-node-design.md) designs follow Tachyon's architecture in other ways, and [Chapter 11](../../11-designs.md) compares all twelve designs. This page explains the design, and the exact rules are on three companion pages, for [the ledger](prime-design-rules.md), [the device](prime-device-spec.md) and [transparent coins](prime-transparent-spec.md).

## One payment

Alice holds two *notes*, or hidden coins, worth 60 and 50, and she wants to pay Bob 80. The shielded part of her transaction, its *bundle*, has four *actions*: two spends, an output of 80 and a change output of 28. The remaining 2 go into a *fee note*, which pays the fee and returns the rest to her as *fee change*. Each action publishes a pair of *tachygrams*, 32-byte values that look alike for a spend and for an output.

Her wallet has two halves. The *device* holds her seed, and the *host* is the untrusted computer that drives it. The host lays out the payment as a *plan*. The device shows the plan and, on her *approval*, signs it.

With curves, each action would now carry a signature and a value commitment, and validators would check them directly. Here the host proves it all: that it knows two unspent notes, that $60+50-80-28=2$, and that it holds a valid signature on these actions and this fee note. The signature takes 29 kB, but it never reaches the chain. What does is a body of 467 bytes, a memo that tells Bob of his note, and a *stamp*, which is a proof together with digests of what it covers. Anyone can merge her stamp with others and strip it from her transaction, so that one proof covers hundreds of payments.

## Keys and notes

A *word* is 32 bytes. $`H_{\mathsf{tag}}`$ is one hash on words, with a separate tag for each use, and our circuits take BLAKE3. Transaction and coin ids are BLAKE2b digests, written $\mathsf{B2}$. We assume that nobody finds a collision within or across these functions, or an output of zero, and that $H$ is a PRF when one of its words is secret.

An account is a single word,

```math
\mathsf{avk}=H_{\mathsf{pol}}(\mathsf{alg},t,\mathsf{kr},\mathsf{hv}).
```

This *account word* fixes a signature scheme $\mathsf{alg}$, a Merkle tree $\mathsf{kr}$ of public keys, and the number $t$ of them that must sign, with $1\le t\le 16$. It also fixes the hash $\mathsf{hv}$ of a secret viewing root $\mathsf{vr}$. For each address, $\mathsf{vr}$ gives a blinding word $\beta$ and a nullifier key $\mathsf{nk}$.

A note has an owner $\mathsf{pk}$, a value $v$, randomness $\mathsf{rcm}$, and a word $\psi$ that makes it unique. Its *nullifier*, which marks it as spent, changes with each *epoch* of $E=4096$ blocks, or 3.6 days.

| Word | Definition | Role |
| --- | --- | --- |
| $\mathsf{ak}$ | $`H_{\mathsf{ak}}(\mathsf{avk},\beta)`$ | The address's spend key |
| $\mathsf{pk}$ | $`H_{\mathsf{pk}}(\mathsf{ak},\mathsf{nk})`$ | The key to which notes are paid |
| $\psi$ | $\mathsf{tx}$ | The txid that creates the note |
| $\mathsf{cm}$ | $`H_{\mathsf{cm}}(\mathsf{rcm},\mathsf{pk},v,\psi)`$ | The note's commitment |
| $\mathsf{pad}$ | $`H_{\mathsf{pad}}(\mathsf{rcm},\mathsf{pk},v,\mathsf{rk})`$ | An output's second tachygram, beside $\mathsf{cm}$ |
| $\mathsf{mk}$ | $`H_{\mathsf{mk}}(\mathsf{rcm},\mathsf{nk},\mathsf{cm})`$ | The key to this note's nullifiers |
| $`\mathsf{nf}_e`$ | $`H_{\mathsf{nf}}(\mathsf{mk},e)`$ | The nullifier for epoch $e$ |
| $\alpha$ | $`H_{\mathsf{sp}}(\theta,\mathsf{cm})`$ for a spend, $`H_{\mathsf{ou}}(\theta,\mathsf{rcm},\mathsf{pk},v)`$ for an output | A commitment to the action, under a fresh word $\theta$ |
| $\mathsf{rk}$ | $`H_{\mathsf{rk}}(\alpha,\mathsf{au})`$ | The word that the action shows in place of a key |

Curves give a spend key $\mathsf{ak}$ and a rerandomized key $\mathsf{rk}$. Here both are hashes, and nothing is signed under either. Instead $\mathsf{rk}$ commits to the action and to the word $\mathsf{au}$ of whoever must approve it. For a spend, $\mathsf{au}$ is the spent note's $\mathsf{ak}$. For an output the payer chooses it.

### Why a note hashes its txid

Two notes with one commitment would share their nullifiers, so spending one could destroy the other. A wallet that may lose its files cannot watch for such repeats, and we want [consensus to rule them out](../../goals.md#r42). Our *txid rule* does this by setting $\psi$ to the txid of the transaction that creates the note.

The rule is not circular. The txid covers every $\mathsf{rk}$ and the id of every transparent (public) coin spent, but no new $\mathsf{cm}$, $\mathsf{pad}$ or $\psi$. That is why an output's $\alpha$ hashes the note's other fields, and not its commitment.

It remains to keep txids from recurring. Consensus rule 2, below, makes every transaction with an action use up something that its txid names: a transparent coin or a note. Neither can be spent twice, so that txid appears once. ([One induction on the chain](prime-transparent-spec.md#ids-and-single-spend) proves both facts.) The txid of a transaction with no action, input or output can recur, and the one note that such a transaction makes, its fee change, therefore hashes an epoch too. Under the hypotheses of our Lean theorem no commitment is then published twice, and so, barring collisions, no two notes share a nullifier.

The rule has three costs. Any edit to a plan changes every new commitment. A note does not depend on where it is mined, so an approval that a host withholds survives forks. It can even name a note that does not exist yet, so an owner who *sweeps* the account, spending every note that they know of, may fail to cancel it. And single spending comes to rest on three things outside the circuits: single-use coin ids, rule 2, and the code that computes txids. A node that joins without the set of coins [accepts one payment twice](../../code/systems/prime-design-rules/attacks.out).

## Bundles

With curves, a *binding signature* on the sum of the value commitments does two things: it shows that the bundle balances, and it ties the outputs to the transaction. Here the proof does both, so a bundle has no value commitments and no binding signature. Its body has two parts.

- The txid covers the first: the net value $\mathsf{vBal}$ that leaves the shielded pool apart from the fee, the number $n$ of actions, their $\mathsf{rk}$ in ascending order, a *fee-cap word* $\mathsf{fcw}$, and the memo.
- The second can change from one proved *version* of the transaction to the next: the pairs of tachygrams, the fee, and the commitment $`\mathsf{cm}_{\mathsf{chg}}`$ to the fee change, which counts as one more tachygram.

The fee-cap word does for the fee note what $\mathsf{rk}$ does for an action. It commits to the note's value $w$, a cap $\mathsf{feemax}\le w$ on the fee, the owner of the fee change, and a *last epoch* $\mathsf{emax}$. Each stamp is proved against an *anchor*, a digest of the chain up to some block, and the epoch $e$ of that anchor may not pass $\mathsf{emax}$.

```math
\mathsf{fcw}=H_{\mathsf{fcw}}\big(H_{\mathsf{fm}}(w,\mathsf{feemax},\mathsf{emax},H_{\mathsf{fb}}(\mathsf{pk},\mathsf{rcm})),\ \mathsf{au}\big),
```

```math
\mathsf{cm}_{\mathsf{chg}}=H_{\mathsf{cm}}\big(H_{\mathsf{cg}}(\mathsf{rcm},e),\ \mathsf{pk},\ w-\mathsf{fee},\ \mathsf{tx}\big).
```

A validator reads a body as a list of claims that need proof, and hashes each claim to a word, its *root*. Below, $m$ is the sighash, the digest of the transaction that signatures cover. It fixes $\mathsf{tx}$.

| Root | Claim |
| --- | --- |
| $`d=H_{\mathsf{dg}}(\mathsf{rk},\mathsf{tx},\mathsf{tg},\mathsf{tg}')`$, for each action | This is a valid spend or output, with tachygrams $\mathsf{tg}$ and $\mathsf{tg}'$ |
| $`f=H_{\mathsf{fee}}(\mathsf{fcw},\mathsf{fee},\mathsf{cm}_{\mathsf{chg}},\mathsf{vBal},e,\mathsf{tx})`$ | The bundle balances, and the fee and its change fit $\mathsf{fcw}$ |
| $`H_{\mathsf{au}}(\mathsf{rk},m)`$, for each action, and $`H_{\mathsf{af}}(\mathsf{fcw},m)`$ | This word was approved for this transaction. These are the *approval roots* |

In place of a set commitment we use a set's *name* $L(\mathsf{kind};\mathsf{words})$, a Merkle hash of its sorted list. The roots of a bundle have the name $A=L(\mathsf{act};\mathsf{roots})$, and the whole bundle comes down to one *bundle word*, $`H_{\mathsf{wd}}(A)`$.

## Anchors and epoch trees

Validators check each new tachygram against those of the current epoch and the one before, the *window*. A spend anchored in epoch $e$ may be mined in epoch $e$ or $e+1$, so its pair is $`\mathsf{nf}_e`$ and $`\mathsf{nf}_{e+1}`$. For each earlier epoch of the note's life, the spender must prove that the note's nullifier was not published.

Validators make that possible by sorting each epoch's tachygrams when it closes. Suppose that they were 17, 42 and 85, and that words ran from 0 to 99. The *epoch tree* $\mathsf{File}(e)$ is a Merkle tree over the pairs of neighbors,

```math
(0,17),\quad(17,42),\quad(42,85),\quad(85,99).
```

The leaf $(42,85)$ shows that 50 is absent, and also that 42 is present. In general a leaf $(g,g')$ shows that $x$ is absent if $`g<x<g'`$, and present if $x=g\ne 0$. So the same trees prove that an old note exists and that it is unspent, and the design needs no separate tree of notes. Proofs take the sort on trust. If validators got it wrong, a leaf could straddle a published nullifier, and a second spend would pass unseen.

Anchors tie these trees to the chain. The anchor is a running hash, which advances at three moments.

| When | The next anchor |
| --- | --- |
| After a stamp in epoch $y$, from anchor $a$ | $`H_{\mathsf{st}}(a,y,\mathsf{cT})`$, where $\mathsf{cT}=L(\mathsf{tg};\mathsf{tachygrams})$ names the stamp's tachygrams |
| After a block with stamps | $`b=H_{\mathsf{zb}}(T)`$, where $T$ is a Merkle tree of depth 20 over the epoch's anchors so far, its *positions* |
| After epoch $e$, whose first anchor is $\mathsf{entry}(e)$ and whose last is $\mathsf{final}(e)$ | $`\mathsf{entry}(e+1)=H_{\mathsf{ep}}(\mathsf{shut}(e),e+1)`$, where $`\mathsf{shut}(e)=H_{\mathsf{ez}}(\mathsf{final}(e),e,\mathsf{File}(e),\mathsf{entry}(e))`$ |

One path in $T$ *lifts* a proof from any earlier position of the epoch to the anchor $b$. A new note, whose epoch has no tree yet, is shown to exist by a path in its stamp's $\mathsf{cT}$, followed by a lift.

## Steps

A proof is assembled from 29 kinds of *step*, which Section 4 of [the ledger rules](prime-design-rules.md) lists. Each takes a witness and up to two earlier proofs, and yields a proof of a short typed statement, its *header*. The circuits fuse many of these steps, so that a payment like Alice's, from new notes, takes just one *recursive step*, or run of the prover.

**History.** A *sync service*, which holds no keys, takes a list of values, one per epoch, and proves each absent from its epoch tree. Its header holds a hash chain of the list. The step Bind recomputes a note's nullifiers and compares them with that chain, which gives a Clear header. Together with the note's inclusion, this yields a Live header: the note was published, and was unspent before the header's epoch.

**Value.** A header for a set of actions carries their net value in the clear. A spend enters with $\mathsf{net}=+v$ and an output with $\mathsf{net}=-v$, where $v$ is at most the largest value $\mathsf{MAX}$. Merging two sets adds their nets. The step FeeJoin then tests that

```math
\mathsf{net}=\mathsf{vBal}+w,\qquad \mathsf{fee}\le\mathsf{feemax}\le w\le\mathsf{MAX},\qquad -\mathsf{MAX}\le\mathsf{vBal}\le\mathsf{MAX},\qquad e\le\mathsf{emax}.
```

For Alice, $\mathsf{net}=w=2$ and $\mathsf{vBal}=0$. No later header holds a net.

**Sets.** To show that one list is the multiset sum of two others, the prover opens all three and routes the members from one side to the other through a switching network. The test is exact, and needs no random challenge.

## Authorization and the device

The default signature is [our variant of SPHINCS+C](../signing/recursive-hash-signer.md). Its key is a hash tree, which cannot be shifted into a fresh-looking key. So the key stays hidden and the proof checks the signature. An account signs one message per transaction,

```math
M=H_{\mathsf{msg}}(m,c,\mathsf{avk}),
```

where $c$ is a hash chain of the $\mathsf{rk}$ and $\mathsf{fcw}$ words that it approves.

Three steps turn signatures into approval roots. AuthSign checks one signature, and runs $t$ times, each at a different *seat* in the account's tree of keys. AuthWalk unwinds $c$, checks that each word's $\mathsf{au}$ belongs to this account, and adds the word's approval root. AuthJoin adds those roots to the bundle, which an account can join only once. Outputs and the fee note need approval just as spends do, which ties them to the transaction, as a binding signature would.

$M$ depends on no anchor, tachygram pair or fee. So the host can prove the payment again, or change the fee under its cap, without going back to the device, until $\mathsf{emax}$ or the transaction's expiry has passed.

The device keeps nothing but its seed. At each approval it recomputes every $\mathsf{rk}$, and $\mathsf{fcw}$, $m$ and $M$. It shows who is paid what, one number for the fee, the last height at which the payment can be mined, and a *short name* for one input. The short name lets an owner retry a payment, since two transactions that spend the same input cannot both be mined on one chain.

By default the device also rebuilds the memo's entries, so that the notes can be found later. We call these *checked memos*. With *opaque memos* the device signs the memo unread, and a malicious host can *strand* notes: they have the right owner, who cannot find them. With checked memos, and given the witnesses behind the proof, a scan of the chain finds the shielded change and, barring a decryption failure, every note paid to a properly issued address (Proposition 1 of [the device rules](prime-device-spec.md)), though a wallet may leave very small ones uncredited.

The device rules assume a secret seed that is backed up, genuine firmware whose builds all sign alike, and authentic channels and sources of information. Four optional *annexes* cover founding a shared account, paying jointly, approvals without a date, and shared transparent coins.

All this asks a good deal of the owner. A withheld approval stays valid up to the height shown, which the host chooses. An honest host allows from 40 blocks to 10.7 days. Owners have six duties, which call for a trusted node at each approval, and for a payee who has a device too.

## Stamps

A stamp's header, $\mathsf{Stamp}(a,Y)$, holds an anchor and the name of a list of bundle words. The step Gather merges two stamps that have been lifted to the same anchor. It may also *cut* any bundle words from the list, so a miner can drop a transaction without help from its wallet. A bundle is one word, and never splits.

To *release* a stamp is to hand it to strangers. Every release ends in a fresh recursive step of one fixed circuit, *masked* with randomness to hide its witness. This does the job of rerandomizing the proof. The result is still a *mergeable proof*. For a block it is *wrapped* into a shorter *block proof*, which cannot be merged again.

## Consensus rules

Block $h$ lies in epoch $y=\lfloor h/E\rfloor$. It must meet the nine rules below and [the rules for transparent coins](prime-transparent-spec.md), above all that a coin's id is used only once. A *branch* is a version of the consensus rules, and its *proof key* is the digest of its circuits.

1. **Format.** Transactions parse and are in range, as "Formats and checks" in [the ledger rules](prime-design-rules.md) sets out. Their format number, network and branch are the chain's at $h$. If $n=0$ then $\mathsf{vBal}=0$. The expiry is 0 or at least $h$, and any lock has passed.
2. **Something is used up.** A transaction with an action or a transparent output has a transparent input, or has $\mathsf{vBal}+\mathsf{fee}>0$. In the second case value leaves the pool, so a note is spent.
3. **Cover.** The block's txids are distinct, and exactly one stamp covers each bundle. The block is within its byte cap, and has at most 254 stamps and 131,071 tachygrams.
4. **Anchor.** A stamp's anchor is $\mathsf{entry}(y-1)$, $\mathsf{entry}(y)$, or the $b$ of an earlier block of either epoch. Anchors of epoch $y$, including $\mathsf{entry}(y)$, are allowed only from height $y\cdot E+10$. This *hold* gives validators time to sort.
5. **Contents of a stamp.** If a stamp covers $N$ actions in $B$ bundles, then $2N+B\le 8191$. Among them no $\mathsf{rk}$, no pair $(\mathsf{fcw},\mathsf{fee})$ and no tachygram repeats. The stamp's $\mathsf{cT}$ is the canonical name of these tachygrams.
6. **Proof.** The branch's proof key accepts the block proof of $\mathsf{Stamp}(\mathsf{anchor},Y)$. Here $Y=L(\mathsf{wd};\mathsf{words})$ lists the words of the covered bundles, which the validator rebuilds from each body, $m$, $\mathsf{tx}$ and $e$.
7. **Window.** Each tachygram in turn is looked up in epochs $y$ and $y-1$. If it is there, the block is refused. Otherwise it is inserted, before the next is looked up.
8. **Header.** Anchors advance as above, with stamps in block order. The block's header carries the anchor of ten blocks earlier, and commits to the block's transactions.
9. **Balance.** A transaction's balance is its transparent inputs less its transparent outputs, plus $\mathsf{vBal}+\mathsf{fee}$, which its bundle takes from the *pool counter*, the total value that is shielded. Every balance but the coinbase's is nonnegative, and so is the counter after each block.

## Transparent coins

The chain starts empty, and the coinbase issues transparent coins. They have no scripts, and validators check their signatures outside the circuit. We price them with SLH-DSA-SHA2-128f, as the recursive design does, which puts 17.2 kB on chain for each input. Each coin names its scheme, and [the rules for transparent coins](prime-transparent-spec.md) price others. ML-DSA is the smallest of them, at 3.8 to 7.3 kB by parameter set.

Shielding a coin takes a fee, an approval and two signatures: the coin's, and the account's, which stays off chain. The coin's record and the account's signature [come to](../../code/systems/prime-design/figures.py) 46.6 kB, or 33–37 kB for an ML-DSA coin. Shared coins cannot be shielded directly.

## What is proved

The proofs behind this page, of safety and of privacy, cover classical attackers.

A recursive circuit computes its own challenge hash, and so leaves the random-oracle model ([Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728); [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118)). So, as [is usual](../../07-recursion.md), we assume *extraction*: a feasible extractor recovers, for every stamp accepted since genesis, a finite derivation of it by the steps, at any depth. It must do so while devices are signing, and without their seeds. The assumption carries more here than it would with curves, since balance and approval now rest on it too, and we attach no security level to it.

Extraction is close to what we want to conclude, but it says only that each stamp was built by the rules. Our theorem adds that the rules are enough, over a whole chain and however proofs are merged, cut and lifted. We wrote the steps, the validator and the device as [programs in Lean](../../lean/systems/prime-lean-checks/README.md). Assume extraction, that no transparent coin id is used twice, and that every real approval is one that the Lean device accepts. Then `PrimeDesign.main` proves the following of every accepted chain, unless the run contains a hash collision or a hash output of zero.

- **Supply integrity.** The unspent notes are worth exactly the net amount that transactions have moved into the shielded pool. If validators also replay the set of transparent coins from genesis, then notes and coins together stay within what has been issued.
- **Single spending.** No note is made twice or spent twice, and each spent note was made in an earlier block.
- **Spend authority.** Take an account with fewer than $t$ compromised keys, and any list of its addresses. Unless the run contains a forged signature, every transaction that spends from them was approved on one of the account's honest devices, and takes no more than that device recorded as leaving.

These claims leave room for harm. An owner who approves a replacement for a withheld payment can *pay twice*, settling one debt with two valid payments. A note may be owned but unfindable. And the third claim says nothing once a thief holds $t$ keys or can forge a signature. It is the device rules that have to prevent this, and "Where it stops" gives two thefts that they answer.

The Lean model has about half of the ledger rules in full and a third in part, and about half of the device rules. Its txid and its transparent coins are simplified. Lean's kernel runs chains that meet the hypotheses at the design's parameters, with a toy hash, and, at small parameters, attacks that defeat 21 weakened variants of the rules (`PrimeDesign.fails`). Except for the bound on issuance, a second theorem carries the claims from the rules to the constraints that express the steps, for circuit files that pass a mechanical check. [Our circuits pass it](../../code/systems/prime-measured-costs/rows/lean.out), in a run of compiled code, which we trust. These constraints are about a quarter of those that connect the hash calls in [the circuits](prime-measured-costs.md). The rest belong to the proof system, and stay inside the extraction assumption. [A companion page](prime-lean-checks.md) states both theorems in full, with their scope.

## Costs

The *reference payment* is Alice's: two inputs, a payee and change, one signer, and no memo. Proof sizes and times are measured on [our prover](prime-measured-costs.md), on one core of an x86 server, and [a script](../../code/systems/prime-measured-costs/bytes.py) counts the bytes of bodies and blocks.

| | [Tachyon](../../code/shared/tachyon-sizes/README.md) | Prime design |
| --- | --- | --- |
| Block proof | 17.7 kB | 107 kB |
| Proof that a wallet sends for merging | 6.2 kB | 128 kB |
| Body of a payment | 915 bytes | 467 bytes |
| Balance and approval | Checked outside the proof | One recursive step after approval, about 0.8 s |
| Signature | 64 bytes, on chain | 29 kB, off chain, and [an estimated 6–9 s](../../code/systems/recursive-design/figures.out) on the device |
| Sets | A 32-byte commitment | Hashed lists and epoch trees. At ten payments per second, sorting an epoch takes a wallet 1 core-second and 0.84 GiB, and a validator 1.5 core-seconds |

**Bytes.** The block proof is six times as long as Tachyon's, but each body is about 450 bytes shorter. With equal memos, the two [break even](../../code/systems/prime-design/figures.py) at about 200 payments per stamp. So the design depends on merging: without it, a 2 MB block holds 18 payments, or 0.24 per second. We know no lower bound that forces 107 kB. The recursive design has [a variant](../recursion/self-verifying-proof-format.md) with a 60 kB block proof, and [the comparison of five designs](design-premises-and-costs.md#a-short-block-proof) lists shorter ones under further assumptions.

**Time.** A payment from new notes takes about 0.8 s to prove and 0.7 GiB of memory, once the prover has started. The proof has to wait for the signature, so we estimate 6–10 s from approval until the payment is ready, plus the time on the cable. This gives up [signing and proving in either order](../../goals.md#r6). Whoever proves the approval also sees the account word, and can link the account's addresses.

**Old notes.** A wallet needs a path from the tree of every closed epoch that its note has lived through, and by default it sorts those epochs itself. At ten payments per second, paying from a note that is 26 epochs old takes about 2 s of proving after 27 s of sorting, which is done once. A year of history [comes to](../../code/systems/prime-measured-costs/loads.out) 91 GB of reading and under two minutes of sorting.

**Beside our other designs.** The recursive design, which keeps a tree of notes, has smaller bodies, a smaller window and faster spends of old notes. It also has a procedure for raising a fee, where we only permit a new version under the cap and give wallets and relays no rule for making one. The [logged design](logged-design.md) derives its challenges from digests on chain, so its circuits compute no oracle. Given ideal oracles, collision resistance and correct circuits, it proves extraction, for merges of capped height too, by rewinding at squared work. [The comparison of five designs](design-premises-and-costs.md) sets their costs side by side.

## Finding payments

Bob still has to find his note. We ask that a wallet do so [from its seed and the chain alone](../../goals.md#r39), since files get lost, restored and copied. Our [wallet game](../wallets/prime-wallets.md) tests a weaker form of that goal, at two levels. At the *funds level*, lost, old or cloned state must cost no funds. At the *strict level* it must also link no payments, beyond links that the game excuses. We priced four wallets. For the game's sake all four forgo the new proofs and fee increases that the ledger allows. Even so, three lose at the strict level by stated attacks. The counter wallet and server scanning lose at the funds level too, as does the scanning wallet for a seed with a place in a shared account, and none is shown to meet either level. After lost state, each can also pay a debt twice on a new approval, which neither level counts.

- The **scanning wallet** puts an ML-KEM ciphertext in every payment, and tries to decrypt them all. Its addresses take 0.8–1.6 kB, by parameter set, and share eight KEM keys. A payment's split into inputs and outputs shows, and the wallet's own small outputs can go uncredited. It departs from the device rules in two of the owner's duties, the limit on retries and four of the host's duties.
- The **burst-leak wallet** uses the KEM only at first contact. Each later payment spends a zero-value note left by the one before, and the payee looks up that spend. First contacts and bursts of payments show, and lost state can cancel payments and link them. A restore that starts too late misses every later payment on a channel opened before its start, and a lone note worth up to three fee units is eaten by its fee.
- The **counter wallet** also uses the KEM once, and then looks up numbered tags. First contacts show, lost state repeats tags on chain, notes can be stranded, and a restore that starts too late misses every later payment on a channel opened before its start.
- **Server scanning** hands the scanning wallet's decryption keys to a server. That adds no link on chain. But the server learns every arrival forever, with its value if it knows the address, and funds depend on its honest answers.

The scan is costly. The table is for the reference payment with a memo and 16 bytes of text, [computed](../../code/systems/prime-measured-costs/bytes.out) for full merging and 2 MB blocks.

| Scanning wallet | Bytes per payment | MB read per day, at ten payments per second | Payments per second that the chain carries |
| --- | --- | --- | --- |
| ML-KEM-1024 | 2,175 | 1,879 | 11 |
| ML-KEM-768 | 1,695 | 1,464 | 14 |
| ML-KEM-512 | 1,375 | 1,188 | 17 |

The burst-leak and counter wallets are the *lookup wallets*. Their repeat payments take a quarter to a third of the bytes in the first row, and [the page on wallets](../wallets/prime-wallets.md) estimates that they read 16–18 MB per day to find their payments at that load. The estimate is for 30 peers, and for a wallet that trusts a digest of the server's table. Unless a server supplies it, they also need the evidence that their notes are unspent. That is the day's tachygrams, which a scan has already read: 249 MB, or 359 MB with the burst-leak wallet's six actions per payment. No theorem forces these costs. Whether a wallet can read little and meet the strict level is open, and Appendix E prices the published ways out of the scan.

## Four options

**Option 1: who indexes closed epochs.** By default validators sort them, and the circuits' limit on the size of an epoch tree caps the rate at 194 payments per second, where Tachyon [aims at tens of thousands](../../goals.md#r32). In the [*builder variant*](prime-consensus-rules.md), outside builders index history by proofs instead. The rules for their index leave room for Tachyon's rate, though either way 2 MB blocks fill first, at about 40 payments per second even without memos. The variant takes separate circuits, a further assumption and three recursive steps per payment. At ten payments per second, builders prove 34,576 steps per epoch, or [6.2 core-hours](prime-measured-costs.md), and spend 7 core-hours more on the proofs that lift a payment within an epoch, all unpaid. A restoring wallet that no builder serves must prove the index itself, where the default sorts ten years in 17 core-minutes. The choice is made at genesis.

**Option 2: a simulation trapdoor.** In the technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010), one extra step accepts any statement from whoever knows a hash preimage, so that the simulator in a privacy proof can prove anything. If the target, a public constant, is chosen honestly, nobody generates a secret. But whoever found a preimage could forge proofs, and whoever is free to pick the constant could plant one. A wiring mistake in that step would also let value be created. In return, [the passage to real proofs](../zero-knowledge/ideal-real-privacy-lifting.md) needs PRFs of only ordinary strength (Theorem 4 there), if the constant is drawn at random or comes from a random oracle that no circuit or signer calls, or if a preimage exists, is hard to find and is no help against the PRFs. Theorem 4 also assumes one extractor for all values of the constant. We have no proof that only a simulator can use the step. The default leaves the step out, and only the first proof key can include it.

**Option 3: signature schemes.** The default is the recursive design's hash signer, sized for $2^{64}$ signatures per key, a limit that nothing enforces. A new proof key may add schemes, but never remove one. Candidates are ML-DSA-44, -65 and -87, with signatures of 2.4, 3.3 and 4.6 kB, [our AES proof signature](../signing/aes-proof-signature.md) at 7.1–7.8 kB, and SLH-DSA-128f at 17 kB.

**Option 4: the fee note.** By default the fee note holds only the cap. Change is an ordinary output, whose commitment stays fixed across forks and fee increases. Folding the change into the fee note saves one action, or 96 bytes, but its commitment then moves with the fee and the epoch. Appendix C explains the trade. The memo format makes this choice or, with opaque memos, each plan does.

## Privacy

In our [privacy game](../zero-knowledge/privacy-game.md) the attacker gives honest wallets pairs of instructions, and guesses which side was run. With opaque memos the design does not pass it. We measure the shortfall in *clauses*: added restrictions on the attacker, each of which concedes a leak. For example, a payment cannot be proved again after its hidden last epoch, and the failure is visible, so one clause bars the attacker from asking for that.

Three clauses suffice in a simplified model, with an ideal hash, ideal proofs and notes delivered out of band. The two sides must agree on whether a payment's inputs have several owners, new proofs must stay within the last epoch, and the third clause restricts fees. [Lean proves this](../../lean/zero-knowledge/privacy-game-proofs/README.md) for a plain wallet, which keeps all its state, owns no transparent coin, and either never adds change (`PrimeOpaque.counted`) or never changes a fee (`PrimeChange.counted`).

Realistic wallets need more than three, since each further reason to refuse a request can leak, and the device rules give hosts several (G4). Counted the same way, for a plain wallet, the recursive design needs five clauses in symbolic runs, and we have not proved that five suffice. This design too comes to five if we count its two refusals of service, under rule 2 and during the hold (Appendix C of the privacy game).

No theorem covers the default device, because the game lets the attacker write the memo, and a device that checks memos will not sign it. With ideal encryption, in an altered game that has memos on chain and whose own clause on memos we do not count, Lean proves that six clauses suffice for a simplified builder of checked memos, without padding or the device's tests (`PrimeChecked.counted`).

Our [theorem that lifts privacy from ideal to real proofs](../zero-knowledge/ideal-real-privacy-lifting.md) is stated for the builder variant, and reaches this design only in modes other than the default. It assumes that masked proofs hide their witnesses. Proposition B of [the coding analysis](../short-proofs/self-verifying-proof-coding.md) proves that for the 128 kB format, given uniform randomness and conditions on the circuits that we assume of ours. Without option 2, its simulator finds a hash collision by brute force, so it also assumes that the PRF withstands $2^{151}$ to $2^{186}$ classical calls, for $2^{30}$ uploads, against $2^{256}$ for generic key search. We have proved that of no concrete hash.

## Where it stops

**Two thefts, and the rules against them.** Suppose that a device did not show which seat of a shared account it holds. An owner who means to hold two seats of a 2-of-3 account with one seed would see both checks pass at the same seat, while a dishonest founder fills the other two. So the device shows its seat, and the members compare seats. Separately, our hash signer is secure only if all its builds sign bit for bit alike, since otherwise a one-time key signs twice. So the rules fix the signer to the byte, for life. Both defenses are duties of people: of the members at founding, and of those who write firmware. No validator can test them. [The device rules](prime-device-spec.md#attacks-that-shaped-the-rules) give both attacks and four lesser ones.

**Relay and incentives.** We have no rule for relaying merged proofs that [withstands floods](../wallets/merged-proof-relay.md). Nobody is paid to merge stamps, or to keep the archives that old notes need.

**Upgrades.** Upgrades are trusted. What stays fixed for the life of the chain is listed in rule C9 of [the ledger rules](prime-design-rules.md); everything else may change through a branch, and the only such change that our proofs cover is new circuits for the same steps, with every other rule kept. Since safety is an all-or-nothing property reckoned from genesis, the proofs give no guarantee for a chain that has ever had a faulty proof key.

Appendix D lists the main rules with what each gives and costs, and Appendix G the goals that the design gives up.

## Appendix A. Where the exact rules are

Each row pairs a part of this page with its labels in [the ledger rules](prime-design-rules.md). Where the Lean model covers a rule, its tests also apply.

| On this page | In the ledger rules |
| --- | --- |
| Words, hashes and constants | W1–W5 |
| Keys, notes, roots and the signed message | K1–K13 |
| Names, anchors, epoch trees and gaps | A1–A9 |
| The 29 steps, some sharing a label, and their general checks | S0–S24 |
| Circuits, fused steps, releases and proof keys | N1–N12 |
| Bodies, stamp parts and block headers | X1–X3 |
| Consensus rule 1; rule 2; rule 3 | C1; C1a; C2 and C2a |
| Rule 4; rule 5; rule 6 | C3 and C3a; C4; C5 |
| Rule 7; rule 8; rule 9 | C6; C7; C8 |
| What upgrades may not change | C9 |
| Duties of validators and mempools, and the fee count | U0–U6 |
| What the ledger needs from transparent coins | T0–T6 |
| Intended properties, and limits | P1–P6, L1–L4 |

[The device specification](prime-device-spec.md) has rules V1–V9, the memo standard with its tests M0–M6, the owner's duties O1–O6, the limits R and U, the host's duties G1–G7 and the four annexes.

## Appendix B. The model, and another uniqueness rule

**The model and the rules.** The Lean model leaves out the block header, the cap on tachygrams, changes of rules, the duties, founding, firmware, export, coin addresses and the screen for opaque memos. It accepts more than the specification does on locks, branches, maturity and coinbases, and less on shared coins. It proves that the pool counter is nonnegative, in place of testing it. By our reading the missing tests only refuse, so safety should carry over to the specification, except for shared coins. That is a reading and not a proof, but a test agrees with it. On 167 cases built to probe the rules, the Lean validator gives the verdict of [our implementation](../../code/systems/prime-design-rules/) in 147, and accepts the other 20 under rules that it omits. The claim that notes are found does not carry over in this way, since the real reader of memos tests more, and we argue it separately (Proposition 1 of the device rules).

**Payments go through.** Besides safety, `PrimeDesign.main` proves that, barring collisions, a host can derive approved payments that meet rule 2, regroup stamps and build blocks that pass if the proof check accepts what it derived. The statement says only that such a host exists, so for the design's own hash one has to read the host in the proof and check that it holds no collision. This host holds the whole archive, and its steps are free of the circuits' caps. During the hold it takes an older anchor, which duty G4 forbids. Through the default device, a general theorem follows just one kind of spend from approval to block, a sweep of one note of a one-key account, with no payee. It has side conditions, chiefly that the new commitments are not on chain already. For other spends Lean's kernel has only runs, which use a toy hash and a toy KEM, and whose tests of signatures and proofs accept everything. The device rules that the model leaves out, such as those on the real memo and on signing, are [tested](prime-device-spec.md) and not proved, and a wrong reading of one can strand funds or let them be stolen.

**The circuit link.** `PrimeDesign.CircuitLink.whole` reads only the constraints that express the steps, and files with no verifier of child proofs pass its check. It covers the default signer and no other, does not reach the code that computes txids, and bounds neither the depth nor the probability of its exceptions. [The recursive design's link](recursive-design-theorem.md) is stronger, since it reads the verifier.

**An alternative uniqueness rule.** In [the builder variant](prime-consensus-rules.md) $\psi$ is $\mathsf{rk}$, and the key to a note's nullifiers hashes the epoch in which the note is published. A note then does not depend on its txid, so a plan can be edited without changing its other commitments, and rule 2 is needed only for transparent outputs. A withheld approval can spend a note that is not yet made only if the note is published in the epoch that the approval fixes for it. The price is that a fork which moves a note across an epoch boundary changes its nullifiers and voids the approvals of its spend, and that a commitment published again after the window is a second note. Lean's theorem on builders keeps the txid rule. Section 8 of the variant's page proves on paper that funds are safe under the alternative, on one chain under one set of steps, given witnesses and the four duties of its transparent pool, and barring collisions, zero outputs, a randomized test that passes on a false equation, and forged signatures. It does not cover forks or signing devices.

## Appendix C. Further limits

### The proof system

The proof system is a Reed–Solomon and sumcheck argument over binary fields. It is sized by our own query counts and the cube-root bound, Lemma 4(i) of [the coding step of a self-verifying proof](../short-proofs/self-verifying-proof-coding.md). A step defers some checks of its children's proofs. A *fold* combines the deferred checks, and a *decider* finally makes the combined check. Masks draw on a pseudorandom generator, so hiding is at best computational.

Any new signer takes a new proof key, which voids the proofs that wallets hold. The epoch trees stay, and wallets prove their old notes again. The design keeps a device that never proves, whereas with a signature in the style of [Feneuil and Rivain's CAPSS](https://eprint.iacr.org/2025/061) the device would prove.

Two questions are open. A node can check only parsing, ids, balance and conflicts before it must verify a 128 kB proof, and we would like a cheaper filter. And outputs need approval although $d$ already binds $\mathsf{tx}$. The claims about screens use this rule, and we do not know whether it can be dropped.

### Withheld approvals

A host can keep an approval and use it later. The owner's natural defense is to sweep the account, but that need not work. The approval may spend a note or coin that only a later transaction makes, or one that a fork has orphaned and that is mined again. Before its last height, only an upgrade or the spending of one of its inputs is sure to end it.

A payment that is rebuilt on other notes can therefore be mined beside the first. The safe retry is one whose screen shows the same short name. At most one of the two is mined on a chain, so the retry, once final, cancels the old approval. The last height is the backstop, and the owner has to judge it, since a device with no clock cannot tell that it is far off.

### Fees and caps

We fix no fee rule. To price wallets, we charge a transaction with $n$ actions, $\ell$ bytes of memo and $i$ transparent inputs

```math
\max\big(2,\ n-2,\ \lceil \ell/1800\rceil\big)+5i
```

fee units, and nothing for proofs (U6). That divisor is for ML-KEM-1024, and with ML-KEM-768 it is 1,300.

The circuits hash at most 29 levels of an epoch tree. Fuller epochs would need a new proof key, though the old trees could stay. Full 2 MB blocks can publish [nearly five times](../../code/systems/prime-design/figures.py) the tachygrams of our load of ten payments per second, and the sort grows with them. At that load, tachygrams alone fill 0.9 TB of archive per decade.

A bundle of 4,095 actions fits in a 2 MB block if its memo is short. But a checked memo needs a further entry, with a ciphertext, for each action past six. With ML-KEM-1024 such an action takes 1,769 bytes, so [a block holds](../../code/systems/prime-measured-costs/bytes.out) a bundle of at most 1,074 actions. With ML-KEM-768 it takes 1,289 bytes, and the cap is 1,472. With ML-KEM-512 1,957 would fit, but the device stops at 1,473 (M1).

### More on privacy

Rule 2 refuses a fully shielded payment that has no fee, and the hold refuses payments at 9 of the 4,096 tips in each epoch. These are the two refusals of service. Like for like, our only gain on the recursive design is that we need no clause on the age of notes. Shielding one's own coins adds a clause, Definition (Funder) in [the rules for transparent coins](prime-transparent-spec.md). We conjecture that this one is enough, and Lean proves a simplified form of that (`PrimeOpaque.funder_counted`). The counts shift the game's epochs by the lag between a wallet's anchor and the tip. Without that shift `PrimeOpaque.counted` takes a fourth clause, and `PrimeChange.counted` and `PrimeChecked.counted` do not apply. The counts leave out the age of firmware, the annexes, most of the host's duties, the owner's lookups, and refusals by the memo check and by duty O5.

[The theorem that lifts privacy to real proofs](../zero-knowledge/ideal-real-privacy-lifting.md) assumes more liveness than our Lean theorems deliver. It does not cover the default fee note, memos on chain, joint payments, hired provers or quantum attackers. [Gunsing](https://eprint.iacr.org/2022/283)'s bound for BLAKE3 reaches 1 at $2^{128}$ calls, and so says nothing about a PRF that must withstand the simulator's search (Section 6 of the theorem's page).

### The trade in option 4

Where should the change go? A fee cap below the payment's change leaks in [the privacy game](../zero-knowledge/privacy-game.md), because the attacker can ask for a fee that the payment could afford, and watch for a refusal. But [the wallet game](../wallets/prime-wallets.md) favors change that a host cannot spend and a fork cannot move. We have shown no setting to pass both.

- **Approve all the change as fee cap.** The cap then needs no clause (`Cap_none`), and this is the setting of the theorem on real proofs. But a host can burn the change as a fee, and its commitment moves under forks.
- **Keep the change as an output,** the default. Its commitment stays fixed under forks and fee increases. If the cap equals the fee, this costs one clause, that the fee never changes (`PrimeChange.counted`).
- **Fold the change into the fee note, under a cap.** This costs one clause too, that fees stay within the cap (`PrimeOpaque.counted`), and example plays need it even if the cap is a public constant (`PrimeOpaque.Run.cap_needed`). The commitment to the change again moves with the fee and the epoch, so by our reading a wallet is safe from forks only if each approval has just one version.

### Archives and services

Old notes depend on services. Pruned nodes drop old lists, bodies and txids, and no rule makes anyone serve these or the epoch trees. Archives, sync services and mergers all go unpaid. And a wallet that fetches its paths from a server, to avoid sorting, shows the server prefixes of its commitments and nullifiers.

### Assumptions, beside two other designs

The table gathers the assumptions that we have identified, and sets them beside those of [the recursive design](recursive-design.md) and [the logged design](logged-design.md). The first five concern proofs, 6 and 7 the primitives, 8 to 12 the chain, 13 the devices, 14 the model, and the last two privacy and liveness. We also treat [plain BLAKE3 calls](hash-modes.md) as a random oracle.

| | Prime | Recursive | Logged |
| --- | --- | --- | --- |
| 1 | A feasible extractor, given all provers' randomness and devices' replies, finds satisfying assignments for every stamp since genesis, at any depth. That they merely exist would say nothing | Same, and for its inner proofs too | Proved by rewinding, for merges too |
| 2 | It works beside signing devices, without their seeds. [Fiore and Nitulescu](https://eprint.iacr.org/2016/112) show that this cannot hold for every signature scheme | Same | Proved for victims fixed in advance, with an ideal PRF and AES |
| 3 | Extraction ends, although depth is not capped | Same. A variant with capped depth is sketched | Height is capped at 16 |
| 4 | As part of 1, the verifier, fold, decider, circuit sizes, masks, wrap and our query counts are sound. This is about three quarters of the constraints that connect the hash calls, all outside Lean. We know of no guard in it against the attack of [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) | Same prover. [Lean reads its verifier](recursive-design-theorem.md), on keyed BLAKE3, and assumes the folds | Proved by lemmas, with the checks in merge proofs only tested |
| 5 | The application constraints express the steps. The circuit link proves this for files that pass a mechanical check. We trust that no circuit is missing, and we trust the compiler, the reader of the files, the hash program, the layout of columns, the recipe for the proof key, and the validator's test of each proof's key and circuit id | Similar, on keyed BLAKE3 only | Tested |
| 6 | Hash inputs are framed injectively, and nobody finds a collision or a zero output, in BLAKE2b either. The circuit link extends this to the hash calls of circuits and of proofs' headers | Also a simulation trapdoor, TurboSHAKE128 and, where used, keyed BLAKE3 | Collisions have [an assumed cost](design-premises-and-costs.md) |
| 7 | Our hash signer and SLH-DSA are unforgeable, given a PRF under the seeds and no hardware fault. Our signer needs builds that agree, which is a rule for firmware, and at most $2^{64}$ signatures per key, which nothing enforces | Same | AES, signatures on coins, and no fault. Builds may differ, since a device's randomness hashes its firmware's id |
| 8 | Validators run every rule from genesis, and sort epochs correctly. There is one chain, with forks shallower than 100 blocks. In Lean, a node that joins later trusts the height, anchor and pool counter | Similar | Similar |
| 9 | Coin ids never recur. With rule 2, this carries single spending | Same, with its rule on inputs inside the circuits | Same |
| 10 | On every branch, the code for txids and sighashes binds the words, ids and outputs. Only in this design does every note hash the result | Needed for signatures, ids and mints | Needed for approvals and signatures on coins |
| 11 | Transparent amounts are as transactions state them, or are checked by replaying the coins from genesis. Issuance is trusted | Same | Same |
| 12 | There is one list of circuits (N12 of [the ledger rules](prime-design-rules.md)). Later proof keys, which the circuit link does not reach, express the same steps. Upgrades are trusted | Same | A fixed family of circuits |
| 13 | Firmware is genuine, seeds secret, randomness good and channels authentic. Shared accounts are founded as meant, duties are kept, short names do not clash, and fewer than $t$ keys are compromised. Every approval is one that the Lean device accepts | Similar | Similar |
| 14 | The Lean model stands for the design, and its claims survive the tests that it omits. The claim that notes are found is an exception (Appendix B) | Same | Same |
| 15 | Privacy takes 1, 2, 6, 7, 9 and 16, the added clauses, PRFs, ML-KEM, masks that hide, and fresh randomness. The PRF must withstand $2^{151}$ to $2^{186}$ classical calls, for $2^{30}$ uploads | Same, with the trapdoor in place of that strength of PRF | Sketched |
| 16 | Finding and spending notes take correct decapsulation, archives that serve, and complete circuits | Same | Same |

No constraint stops a commitment from being published twice. Given 1 and 6, it is assumptions 8 to 10 that do.

The recursive design has a second proof system, for the history of notes. This design does without it. It also does without the trapdoor, and pays for that in privacy. It has no variant with capped depth. The logged design proves 1 and 2 for its proof formats, from ideal oracles, collision resistance and coding lemmas that include our [projected-quotient test](../short-proofs/projected-quotient-testing.md). It has [further assumptions of its own](logged-design-premises.md), which have no row here.

## Appendix D. What each rule gives and costs

| Rule | What it gives | What it costs |
| --- | --- | --- |
| Net values in headers | Balance is checked inside the proof. Sums in a group [meet a barrier](../../02-commitments.md), and [lattice sums](../commitments/lattice-value-commitment.md) take more bytes | Whoever merges actions sees their nets, and the perfect hiding of Pedersen commitments is given up |
| A hashed $\mathsf{rk}$, with approval inside the proof | Hidden spend authority from hash keys, which cannot be shifted | A proof must follow the signature, and a stripped body holds no evidence that it was approved |
| Hashed lists and exact set tests | Sets from hashes alone, compared with no challenge | Lists travel with proofs, and the constraint matrices are larger |
| An account word under $\mathsf{ak}$, with up to 16 keys and a viewing root | One approval serves all of an account's addresses. With a key per address, each would take its own 29 kB signature | Circuits open $\mathsf{ak}$, and whoever proves the approval can link addresses |
| Approval of outputs and of the fee note | The job of a binding signature. Lean's claims about screens use it | A plan that no device signs needs a throwaway account, and a transaction that only carries a merged stamp, with no action of its own, must be signed too |
| A binary field, one hash, one hash call per nullifier, and hash chains | A good fit with our prover | A chain cannot drop its start, so a list must be split wherever a suffix is wanted |
| Fused steps, one release circuit, and the wrap | Less proving time, and one size for every release | More circuits |
| The txid rule and rule 2, with $\mathsf{rk}$ in the pad and the epoch in the fee change | [Unique notes](../../goals.md#r42) for stateless wallets. Approvals survive forks, as they do not in the builder variant | No fully shielded payment without a fee. Actions wait for the final plan, a new expiry can show which are outputs, and a sweep need not cancel an approval. Fee change differs by epoch, and single spending rests on coin ids |
| A device that sees the whole bundle, with one list of words per account, short names, and a range of addresses for change | [Lean's claims about screens](prime-lean-checks.md) cover whole approvals | One privacy clause. In the annex for joint payments, a screen only bounds the account's loss |
| Checked memos | The aim is that notes can be found [from seed and chain alone](../../goals.md#r39) | Firmware runs a KEM and is tied to one memo format. The device refuses joint payments, and our wallets' approvals last 40 blocks. No privacy theorem applies |
| No set of tachygrams in headers | Validators rebuild the lists, under rules on order and size | Nothing on chain |
| One word per bundle, and Gather | A cut can drop any bundles | A bundle cannot split |
| Steps that pack a service's proofs of absence into a tree, and one that carries a new note into the next epoch | A sync service need not split its lists | Steps that the scanning wallet leaves idle |
| A hidden last epoch, and an expiry | A stateless wallet can [learn that an approval is dead](../../goals.md#z30), given a source that has all txids (limit R) | New proofs end at $\mathsf{emax}$, which takes one privacy clause |
| Transparent coins with post-quantum signatures | A transparent pool without curves | 17 kB per input with SLH-DSA-128f. There are no scripts, a coin cannot be spent in the block that makes it, and a coinbase has no action |
| Epoch trees, the tree of positions, and the hold | History needs no outside builders (option 1) | Validators sort, no evidence is built while an epoch runs, and the header's anchor trails by ten blocks |

The design borrows a good deal from [the recursive design](recursive-design.md): epoch trees, the account word, the signer, free cuts, the last epoch, checked memos, and the idea that a transaction's inputs make its notes unique. It leaves behind that design's groups of four actions, the ring that passes nonces among them, its tree of notes, its lagged epochs, and its date on unshielding. As a result a body with no memo takes 467 bytes against 352, and one proof covers 910 reference payments against 4,095 bundles. That design's theorems, wallet and relay rule do not carry over.

## Appendix E. Ways out of the scan

[The comparison of five designs](design-premises-and-costs.md#alternatives-for-each-job) prices the alternatives for each job: shorter block proofs, commitments that add, other signatures, keys that shift and digests of sets. Here we take the job on which this design spends most bytes.

The scanning wallet is meant for single signers, and assumes that ML-KEM is key-private. At ten payments per second with ML-KEM-1024 it reads 1,879 MB per day. Its addresses also share keys. The two levels of [the wallet game](../wallets/prime-wallets.md) excuse that, but the goals of [fresh](../../goals.md#r20) and [unlinkable](../../goals.md#r41) addresses do not. Our [diversified KEM](../delivery/diversified-kem.md) gives unlinkable addresses under one key, with hashes as random oracles and the corrupt wallets fixed in advance, if Module-LWE stays hard with unlimited samples and no wallet reveals that it accepted a payment. We derive no security level in bits for it, and fitting it to this wallet is an open task.

Can a wallet be *light*, reading less than about 200 MB per day? Shorter ciphertexts do not get there. The 768 bytes of ML-KEM-512, at NIST category 1, against 1,568 for ML-KEM-1024 at category 5, cut the scan to 1,188 MB, and with no ciphertext at all the rest of the bodies still takes 524 MB.

To do much better, a wallet needs a server, and the literature has several good ways to use one. In most, the payer attaches a *clue* to each payment, and the server tests it with the wallet's *detection key*. We have shown none of them to meet both levels of our game. These judgments are made by hand, and they measure each route against our game, whose attacker holds every server, rather than against its authors' model.

- **Fuzzy detection.** [Beck, Len, Miers and Green](https://eprint.iacr.org/2021/089) give the server a key that matches the wallet's payments along with a chosen fraction of the others, here $2^{-10}$. [Pu, Thyagarajan, Döttling and Hanzlik](https://eprint.iacr.org/2023/1148) build a post-quantum version, with an address of 346 kB, and a far cheaper one that trusts the server to route each clue. Funds fare as in the scan, but the strict level is missed, since the server can test for arrivals.
- **A key per period.** Beck et al. also suggest keys that are limited in time. In our version an address holds one ML-KEM key per period, the memo's ciphertext serves as the clue, and the wallet hands over the secret key late. Ten years of ML-KEM-1024 keys make an address of 1.6 MB at one per epoch, or 137 MB at one per hour. Funds fare as in the scan, with a delay, but the server learns past arrivals and, for each address that it holds, their values and texts (rule 5 of [the memo standard](prime-device-spec.md#addresses-and-memos)).
- **Oblivious detection.** [Liu and Tromer](https://eprint.iacr.org/2021/1256) have the server scan under homomorphic encryption, so that it does not learn the result. [Liu, Sotiraki, Tromer and Wang](https://eprint.iacr.org/2024/510) and [Lee and Yeo](https://eprint.iacr.org/2024/1814) make this much faster. Their parameters miss a payment with probability about $2^{-30}$, which both our levels count as stranding it. [Fisch, Liu, Tromer and Wang](https://eprint.iacr.org/2026/910) save most of the server's work by letting its reply grow linearly, and their second parameter set misses with probability $2^{-128}$. Whether that meets the strict level is open.
- **Private lookup.** The lookup wallets could fetch their tags by the batch private information retrieval of [Mughees and Ren](https://eprint.iacr.org/2022/1262). Funds then fare as in those wallets, and the strict level is missed because the tags show.

The figures in the table assume ten payments per second and a million wallets, each holding one key. Published times are [scaled linearly](../../code/systems/prime-design/figures.py). For the third row we count one [decapsulation](../delivery/trial-decapsulation.md) for each payment–wallet pair. The sizes of clues, keys and replies are taken from the papers. The comparison is a rough one, as the sources differ in machines and security levels.

| Route | Clue, bytes | Wallet reads, MB per day | Server cores |
| --- | --- | --- | --- |
| Fuzzy detection | 17,200 | 1.8 | 112 |
| Fuzzy detection, routed | 800 | 1.8 | 0.03 |
| A key per period | 0 | 0 | 41 |
| Oblivious detection | 956–2,565 | 0.1–1.4, after sending a key of 99–183 MB | 14,000–210,000 |
| Oblivious detection, linear reply | 2,565 | 8.6, after a key of 30 MB | 515 |
| Private lookup of 256 tags, once per day | 0 | 1, after a key of 9.3 MB | 47 |

The rows count only the detection of arrivals, apart from the matches that a wallet reads in the first two. In the two oblivious rows the wallet must still fetch its payments, and a fetch in the clear shows them to the server. Liu and Tromer's retrieval of 612-byte payloads takes seven times the work of their detection alone, and Fisch et al. put private retrieval at 50–92% of their server's time. Mughees and Ren time a batch of 32 records of 2 kB, out of a million, at 68 s by their scheme. It takes 38 s, with about twice the traffic, by the batching of [Angel, Chen, Laine and Setty](https://eprint.iacr.org/2017/1142) over the Spiral scheme of [Menon and Wu](https://eprint.iacr.org/2022/368). One such batch per wallet and day [adds](../../code/systems/prime-design/figures.out) about 780 or 440 cores.

The last row is for Mughees and Ren's table of a million 32-byte entries, about one for each payment of the day, while [the lookup wallets' index](../wallets/prime-wallets.md) has 10 or 19 entries for each. These wallets must also fetch their payments and read the lists of first contacts.

A wallet must also track its own notes. Unless services may see its spends, that means reading the day's tachygrams, 249 MB, or [340 MB](../wallets/prime-wallets.md) with the fields by which the scanning wallet finds its change.

Clues add to a payment's bytes unless they are kept off chain, as Liu and Tromer discuss, and spam can force a wallet back to scanning. Every route also needs a server that is trusted not to drop payments, or a proof against block headers, which this design does not provide. The remarks on funds assume one or the other.

Private signaling offers another route: [Madathil et al.](https://eprint.iacr.org/2021/853) construct it from two servers or from trusted hardware, and [Jakkamsetti, Liu and Madathil](https://eprint.iacr.org/2023/572) make it scale. Our strict level rules it out by definition, as colluding servers or the hardware would see all arrivals.

## Appendix F. Steps and throughput

[The page on measured costs](prime-measured-costs.md) has the times.

**When one step is enough.** A payment takes one recursive step if it has one signer (or only the last remains), at most four actions, and at most two old inputs, aged 18 epochs or less. A payment with more actions can mostly be proved before approval. With one signer, [what remains](../../code/systems/prime-design-rules/steps.out) is one step for up to 15 actions, five for up to 511, and twelve for 4,095.

**Help with history.** A sync service spares the wallet its sorting, but no proving. For a year-old note, tying the service's proofs to the note takes the wallet five steps, where proving the history itself takes two. In [the builder variant](prime-consensus-rules.md), a payment from new notes takes three steps, two of them after approval, and one from notes aged 2 and 26 epochs takes five.

**Throughput.** With full merging and no memos, 2 MB blocks [carry](../../code/systems/prime-measured-costs/bytes.out) 40 reference payments per second. Larger blocks would meet the caps of rule 3. Only a new proof key can raise the 194 per second that its 131,071 tachygrams [allow](../../code/systems/prime-design/figures.out). Its 254 stamps allow 3,082, for the life of the chain.

## Appendix G. Goals given up

The table gives the cause for most of [the goals](../../goals.md) that we read in Tachyon and that this design gives up, keeps in part or leaves open. The last column says what the scanning wallet loses besides.

| Goal | Cause | With the scanning wallet |
| --- | --- | --- |
| [A spend needs ownership and approval](../../goals.md#r3) | It rests on builds of the signer that agree, which no validator can test | |
| [Proving can be hired out](../../goals.md#r4) | The prover of the approval sees the account word, which links addresses | |
| [A small device that never proves](../../goals.md#r5) | Its reply takes 29 kB, in place of a 64-byte signature | |
| [Signing and proving in either order](../../goals.md#r6) | A recursive step follows approval | |
| [Proving again without signing again](../../goals.md#r7) | It ends at the hidden last epoch, which the host sets | One version, valid for 40 blocks |
| [Raising the fee after signing](../../goals.md#r8) | The ledger permits it under the cap, but wallets and relays have no rule for it | The cap equals the fee |
| [No setup, and 128 bits](../../goals.md#r10) | There is no setup, but the design as a whole has no figure in bits: extraction is assumed | |
| [Threshold custody](../../goals.md#r12), a goal that we infer | Each signer adds a 29 kB reply and a step, and founding rests on the members' comparison of screens | |
| [The four privacy notions](../../goals.md#r13) | The rules on owners, dates and fees leak, even with opaque memos | Its own rules leak too, and no theorem covers it |
| [Spends and outputs look alike](../../goals.md#r14) | | Hiding the split would cost a second ciphertext |
| [Blind, keyless sync](../../goals.md#r15) | We specify no wallet that uses the service | It uses no service |
| [Hidden age of notes](../../goals.md#r17) | Released proofs have one size, but proving time grows with age | |
| [Unlinkable released proofs](../../goals.md#r18) | Hiding rests on conditions that we assume of the circuits | |
| [Retroactive privacy](../../goals.md#r19) | Open, since no theorem covers quantum readers or the default device | |
| [Fresh, unlinkable addresses](../../goals.md#r20) | Duty O3 has each address read on a device, and the account word links them | Addresses share eight KEM keys |
| [A core that is blind to payments](../../goals.md#r22) | A note hashes its txid | The device checks the memo |
| [Outsourced, incremental sync](../../goals.md#r23) | Using a service takes more proving than syncing at home, and no wallet for it is specified | It uses no service |
| [Evidence built while an epoch runs](../../goals.md#r24) | Validators sort after it closes, during the hold | |
| [Quick spends](../../goals.md#r25) | Hosts credit a received note only at depth 100 (G6) | |
| [Anyone can aggregate](../../goals.md#r26) | Only whole transactions can be dropped, and there is no relay rule | |
| [Finding payments without a scan](../../goals.md#r28) | | It tries every payment, and an address has no short handle |
| [Proving on a phone](../../goals.md#r29), a goal that we infer | | It sorts whole epochs at home |
| [Cheap validators that prune](../../goals.md#r30) | They also sort epochs | |
| [Scale](../../goals.md#r32) | Blocks of 2 MB carry about 40 payments per second with no memos, in the builder variant too. Without builders, larger blocks would meet the caps of rule 3 | |
| [No block-wide accumulator](../../goals.md#r33) | Validators build the tree of positions, and sort epochs | |
| [Capacity, and the shape of a step](../../goals.md#r34) | Our prover, fused steps and epoch trees change them, under every option | |
| [Little data on chain](../../goals.md#r35) | [Shorter proofs](design-premises-and-costs.md#a-short-block-proof) rest on more | |
| [Block rules](../../goals.md#r36) | Transparent signatures are long, and there are no scripts or mints. The header and coinbase have rules of their own, and no fee rule is fixed | |
| [Viewing and disclosure](../../goals.md#r37) | Open. An account has one viewing secret, and we specify neither view keys nor disclosure | |

On paper, builders (option 1) ease two of these, the evidence built while an epoch runs and the block-wide accumulator. The price is unpaid proving, slower spends, new assumptions and new circuits, and the effect on privacy is open. The two goals on sync need a wallet that uses the service, and blind sync also needs a server for private reads. We expect the recursive design's [stateful wallet](../wallets/file-keeping-wallet.md) to be a poor fit, since the txid rule breaks the way in which it binds its memos.
