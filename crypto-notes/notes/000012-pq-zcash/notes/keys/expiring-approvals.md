# Approvals that expire without a clock or log

A wallet sends a payment, and the payment is not mined. When is it safe to try again? If the second attempt spends one of the same notes, the ledger accepts at most one of the two. But the wallet may have been restored from its seed, and have forgotten which notes it used. Then both attempts can be valid, and the user [pays twice](../../10-wallets.md) for one debt. The usual remedy is to wait until the first attempt has expired.

Expiry is awkward when the keys are on a *device* that holds a seed and has no clock, no log and no view of the chain. It relies on its *host*, the untrusted computer that drives it and makes the proofs. The device can sign a deadline, but it cannot tell whether that height is an hour away or a year. The [cell design](../systems/cell-design.md), our experimental ledger made of identical units that each spend two notes and create two, hides the deadline inside the proof. Where it is hidden, a restored host cannot read it either. It has to assume the latest deadline that an honest host may choose, and wait 1,216 blocks, which is about a day at 75 seconds per block.

Here the device signs the hash of a recent block in place of a deadline. Whatever the host says, an ordinary approval then runs out 72 blocks after a block that already existed when the user gave it. The circuit grows by two hash calls, and the transaction gains no field. The real price is that a delayed payment needs the device again.

## The idea

A shielded payment is proved against an *anchor*, a recent block whose note tree holds its inputs. In our ledger every eighth block is an anchor, and a proof can be mined up to 64 blocks above its anchor. So proofs already expire. But the signatures are checked inside the proof, and whoever holds them and the rest of the witness can prove the payment again at a later anchor. We call each proved instance a *version* of the payment. To make the approval expire, we must limit the anchors at which it works.

Suppose that the chain is at height 10,013. The host hands the device a payment, together with the height and hash of block 10,000, and the device signs all three. We say that the approval *names* that block. A validator who receives a version with anchor $h$ looks up blocks $h$ and $h-8$ in its own chain, and the proof must show that the signature covers the hash of one of them. This approval therefore works at anchors 10,000 and 10,008, and is useless after height 10,072.

The device cannot check the hash, and it has no need to. A made-up hash gives a signature that no validator accepts. A host that wants an approval good at height 20,000 would have to supply the hash of a block that nobody has mined yet. Short of mining in private, the most that it can do is name block 10,008.

The hash also ties the approval to one history. Suppose that our payment is never mined. The host waits until block 10,072 can be used as an anchor, reads the blocks up to it, and finds no trace of the payment. It then has the device approve a retry that names block 10,072. A fork may yet replace those blocks with others that include the first attempt. But such a fork replaces block 10,072 too, and the retry is invalid there. The retry can be mined only on top of the very blocks that the host inspected.

Transactions that name a recent block in the clear are well known. In a shielded ledger we would rather not show when a payment was approved, and that is why there are two blocks to choose from. The choice stays inside the proof, so a signer who is overtaken by one new anchor can use it, like everyone else.

Some shared accounts need hours to gather their signatures. For these *slow* accounts, validators offer two more blocks, at the last two multiples of a long period such as 1,024. At anchor 10,008 those are blocks 9,216 and 8,192. Members can name one of them and sign at leisure. The circuit insists, however, that at least one of an account's signatures be *quick*, naming $h$ or $h-8$. So the last signer starts the short clock. Each signature picks one of the four blocks in secret, and all accounts use the same circuit.

## What it gives and costs

The setting is an account that is not slow, in which the adversary holds fewer keys than a spend requires. For such an account we establish the three results below. The proofs are on paper, in a game that hands over the witness of every proof. All figures assume a segment of chain over which the consensus rules remain unchanged.

- **Approvals expire** (Theorem 1). No matter how hosts, provers and miners act, a payment is mined no more than 72 blocks above the block that one of its approvals names. Provided the block hash is modeled as a random oracle with classical queries, that block already existed when the approval was given. It might have been mined privately and only later joined the chain. Unless someone compares it with a clock, our signed deadline sets no limit of its own (Proposition 6).
- **A retry is safe on every fork** (Theorem 2). Assume that no key of the account leaks and that its devices are called only by honest hosts connected by private, authenticated channels. Under these conditions, a retry passing a simple test and the attempt it was tested against are never both mined on one chain. The error term covers the probability that two builds reuse a nonce. Lemma 4 bounds this probability for a host with a hidden key or with random oracles.
- **A restored host needs no log** (Theorem 3). Again the hosts are assumed honest and no key leaks. In addition, the restored host's chain is no lower than any chain an earlier host built on. After waiting 65 to 72 blocks, the host reads the chain up to the newest anchor and builds on that anchor. Every payment built before the restore is then either in the blocks the host read or can never be mined alongside the newly built one. When earlier hosts may have lied, the same holds for payments approved before the restore, if no key leaks and every later call of a device comes from an honest host, on a session that honest hosts built after the restore. The restored host then has to begin at the current tip and wait 75 to 82 blocks plus an allowance for private mining, and the proof relies on classical random oracles. The 24-byte nonce limits its bound to 95 [bits](../../conventions.md#bits), unless the builds after the restore draw fresh randomness (the values after Lemma 4).

The short window keeps the wait short, and a short fixed deadline would do the same for honest hosts. The block hash adds the bound against a lying host and the safety across forks. The limit on what one approval can cost is inherited from the deadline rule (Corollary 1). When a payment has a single builder with a hidden key and an honest prover, a version does not reveal which block was named (Proposition 7), though behavior can (Section 9).

In exchange we give up two of our goals, [proving again without signing again](../../goals.md#r7) and [raising the fee after signing](../../goals.md#r8). Consensus lets an approved payment move by one anchor only. Once a version is out, relays take no replacement unless a fork removes its anchor, and a fork that removes the named block cancels the approval. The user has 16 to 23 blocks, or 20 to 29 minutes, to approve, prove and broadcast, against 56 to 63 blocks with the default deadline.

Slow accounts cost more. If one of their keys leaks, a payment can stay alive for 2,104 blocks. And since an account's kind is hidden, an outsider who wants to know that a payment is dead must allow that long for every payment, against 1,216 blocks with a deadline.

## 1. Notation and assumptions

$H_x$ is a 256-bit hash that the circuit evaluates, and $B(\mathsf{x};\cdot)$ is a 256-bit hash evaluated outside the circuit. Each tag has its own domain. A block hash covers the header, which holds the parent's hash and commits to all the block's data. We need it to resist collisions like any other digest, so a ledger with wider digests would need a wider block hash too.

A *collision* is a pair of different evaluations with the same output, across tags and functions as well. In proofs, equal outputs have equal inputs, or else the reduction outputs a collision. We write $`\varepsilon_{cr}`$ for the probability of a collision, $`\varepsilon_{euf}`$ for that of a signature on a new message under an unleaked member key, and $\varepsilon_X$ for the same under an unleaked transparent key. All are taken over all the instances in the game.

For a block $b$, $|b|$ is its height and $[b]$ is the chain that ends at it. On a chain with tip $T$, the *newest anchor* $h_0$ is the greatest multiple of 8 that is at most $T-10$. So $T-17\le h_0\le T-10$.

A *branch* is a set of consensus rules. One branch is *active* at each height, by a schedule fixed in advance. A branch fixes the *life* $L$ of a version and the slow *period* $P$, which are multiples of 8 with $16\le L\le P$, and its anchors are at least $2P$. Our running values are $L=64$ and $P=1{,}024$. The windows of a quick and a slow approval are

```math
W_0=L+8,\qquad W_1=2P-8+L,
```

always with the constants of the branch for which the approval was given. At the running values they are 72 and 2,104.

## 2. The ledger

We work in the cell design, which builds each transaction from identical *cells* with a proof each ([overview](../systems/cell-design.md), [specification](../systems/cell-specification.md)). We use it without pruning, as do our [scanning wallet](../wallets/scan-stateless-wallet.md), whose files are only a cache, and our [joint-payment protocol](../wallets/session-memory-joint-payments.md). We recall here what we need. Where those pages differ from this one, the definitions below apply.

**Accounts and notes.** An account $Z$ lists a threshold $t\ge 1$ and up to 15 members with distinct keys. Its *policy* digest $\pi(Z)$ hashes $t$ and the root of a tree of depth 4, which is a function of $Z$. The first leaves hold the members' keys. The others are in another domain, and leaf 15 holds a digest of $Z$. An *opening* is the tuple from which nested hashes give a policy $\pi$, the note's leaf in the note tree, its value, and the *nullifier* $nf$ that is published when it is spent. It is an opening *under* $Z$ if its policy is $\pi(Z)$. Let $f$ be the number of member keys that leaked, counting any that the adversary made. The account is *honest* if $`f<t`$.

**Fact N (one opening).** A nullifier has one opening, which fixes $\pi$, $t$ and the root. A leaf has one nullifier. If $\pi(Z)=\pi(Z')$, then $Z=Z'$. A path of length 4 to the root of $Z$'s tree, at index $ix$, starts at leaf $ix$ of that tree.

*Proof.* The nullifier hashes the leaf, the leaf hashes the commitment, and the commitment hashes the owner key. That key hashes $\pi$ and the nullifier key, and $\pi$ hashes $t$ and the root. Every field of the opening lies on this descent from the leaf, and equal outputs have equal inputs. For the last two claims, descend from the root level by level. Two trees with one root have the same leaf 15, and so the same digest of the account. ∎

**Transactions.** A transaction has $m$ cells, where $1\le m\le 2{,}048$. Each cell has a 24-byte nonce $N$ and two *actions*, which we number $a=0,\ldots,2m-1$. An action shows a nullifier, real or dummy, and the commitment to a new note. The transaction also declares its data $X$ in the transparent pool, Zcash's public coins. Its *sighash* $\sigma$ is a tree of $B$-hashes over the branch id, $m$, all the cells' fields and $X$. A version adds an anchor height $h$, a public salt $s$ and $m-1$ *links*. A link hashes the state that one cell passes to the next, with a secret salt of its own. The fee $\varphi(h)$ is a function of $(m,X)$ and the chain up to $h$, and consensus deducts it from the value of output 0.

An *input* of $\sigma$ is a note of positive value, identified by its leaf, or a transparent output that it spends. A *conflict value* is any nullifier or transparent input that it shows.

**Ranges and scopes.** Several payers can share a transaction, so a signature approves a *range* of consecutive actions. Its *scope* gives the ends $lo$ and $hi$ of the range and a cap on the fee. Each action has room for one signature check, and the state counts signatures toward the threshold.

**Builds and sessions.** A host *builds* a payment by choosing its inputs and computing its cells. It derives their nonces from the *intent* $V$, a hash of what it is building. The result is kept in a *session*, which goes to the host of each signer. In a joint payment, the payers agree on a *layout* and each builds its own cells. Finally someone proves a version and *releases* it to the network, whose relays take only the two newest anchors.

**The deadline rule.** This is the rule that we replace, and our point of comparison. The scope is $(lo,hi,D,\mathrm{cap})$, members sign $`H_{\mathrm{msg}}(\sigma,\text{scope})`$, and the circuit checks that the hidden deadline $D$ satisfies $h+64\le D\le h+1216$. The life is $L=64$, and by default $D=h_0+112$.

## 3. The construction

**Digests.** An approval has a class $c$, which is 0 for quick and 1 for slow. For a height $x$ and a string $\beta$, define the *block tag*

```math
\mathrm{tg}(c,x,\beta)=B(\mathsf{tg};L,P,c,x,\beta).
```

Take a version with anchor $h$ on a chain $C$. Put $e=P\lfloor h/P\rfloor$, so that the four blocks on offer have heights $`(x_0,x_1,x_2,x_3)=(h,\,h-8,\,e,\,e-P)`$. For bits $c,j$ and $k=2c+j$, the validator computes

```math
g_k=\mathrm{tg}(c,x_k,\text{hash of block }x_k\text{ of }C),\qquad d_k=B(\mathsf{shk};\sigma,g_k).
```

All of this happens outside the circuit, which only has to select one of four digests. The scope loses its deadline and becomes $sc=(lo,hi,\mathrm{cap})$. No field of a transaction or header changes.

**The cell relation.** The statement of cell $i$ holds $d_0,\ldots,d_3$ in place of $\sigma$. As in the joint-payment protocol, it also holds $i,m,h,\varphi$, the root of the note tree at $h$, the cell's nullifiers, commitments and links, the net outflow from the pool, and $s$. The hidden state has seven parts.

| Part | Meaning |
| --- | --- |
| $u$ | the running balance |
| $o$ | 1 while a range is open |
| $sc$ | the scope of that range |
| $\pi$ | the policy whose signatures are being counted |
| $\nu$ | the number of signatures still needed |
| $\lambda$ | the index of the last signer, counted from 1 |
| $\omega$ | the *quick bit*, which is 1 while a quick signature is still needed |

The state is *closed* if every part but $u$ is 0. Cell 0 starts closed, and every other cell opens its incoming link $`H_{\mathrm{lk}}(\theta,\text{state})`$, where $\theta$ is the link's salt.

For each action $a$, the witness has a flag $sw$ that starts a new count, a flag $act$ that turns on the signature check, and a choice $(c,j)$ of digest. The joint-payment protocol's rules for Merkle paths, outputs and balance (S2, O and B) are unchanged. The other rules are these, in which only the choice of digest and the quick bit are new.

- **S.** A witnessed opening yields $nf_a$. Call its policy $\pi_a$ and its threshold $t_a\ge 1$.
- **A1.** If $o=0$, a scope with $lo=a$ is witnessed, and $sw=1$. Always $a\le hi$. If $a=0$, then $\varphi\le\mathrm{cap}$, and the cap is at most the value of output 0.
- **A2.** If $sw=1$, require $\nu=\omega=0$, and set $(\pi,\nu,\lambda,\omega):=(\pi_a,t_a,0,1)$. Otherwise require $\pi_a=\pi$.
- **A3.** If $act=1$, require that $\nu>0$, and that a signature verifies on $`H_{\mathrm{msg}}(d_{2c+j},sc)`$ under a key at member leaf $ix$ of the tree of $\pi_a$, with $ix+1>\lambda$. Set $\lambda:=ix+1$ and $\nu:=\nu-1$, and if $c=0$ set $\omega:=0$.
- **A4.** If $a=hi$, require $\nu=\omega=0$ and close the state. Otherwise set $o:=1$.

Cell $m-1$ must end with $o=0$, and every other cell commits to its state in its outgoing link. An honest prover takes $c=j=0$ where $act=0$.

Range checks apply to packed fields, and bit constraints apply to $o,\omega,sw,act,c,j$. Expiry is not the only thing that depends on these checks. The circuit we use updates the quick bit as $\omega:=c\,\omega$ at an active check, and stores $\omega$ and $\nu$ together in a single word of the link. If $c$ could be any field element, a leaked key would sign the digest selected by such a $c$, and $c$ could be picked to make $\omega$ cancel $\nu$ within the word. The following cell would then see $\nu=\omega=0$. [A test](../../code/keys/expiring-approvals/named-cell/tests/rules.rs) carries out this attack with real proofs. Once the check on $c$ is removed, a single leaked key of a 2-of-5 account suffices to spend.

**Consensus.** A version is *verified on* $C$ if $8\mid h$, all $m$ statements have witnesses, and $X$ meets the rules of the transparent layer (Appendix A.6 of [the cell design](../systems/cell-design.md)). The statements are computed from one pair $(\sigma,h)$, from $C$ and from the constants of the version's branch, and adjacent cells read the same link field. Of the transparent rules we use two. Each transparent input carries a signature on a digest that fixes $\sigma$, and the digests of transactions without cells differ from these.

The version is *accepted at height* $y$ if in addition its branch is active at $y$, $y-L\le h\le y-11$, and its conflict values are new. Going through the block in order, each conflict value must not yet be *recorded* on $C$, and is then recorded. A transparent output is recorded when any transaction spends it, with or without cells. We say that $\sigma$ *executes* at $y$.

**Kinds of account.** $Z$ declares one of three kinds: *single* (one key), *shared*, or *slow*, which requires $t\ge 2$. The kind is fixed when the account is created. It enters the key derivation path and the account digest on the device's screen, and it is part of enrollment and export.

**The device.** The device stores its seed and a table of branch constants. A call of Approve takes one shared or slow account, or up to four single accounts. Each is rebuilt from its $Z$ and must hold this seed's key. The call also takes the cells and $X$, a scope, and a triple $(c,x,\beta)$.

1. The device recomputes $\sigma$, reading the cells of the range in full. It opens every nullifier of the range under one of the accounts, and checks the outputs and $X$ as it does under the deadline rule (rules D1 to D5 of the joint-payment protocol).
2. It refuses unless $c=0$ and $8\mid x$, or else $c=1$, $P\mid x$ and the account is slow. It does not check $\beta$.
3. It shows its usual screen, with the class and "valid to height $x+W_c$" in place of the deadline.
4. If the user consents, it signs $`H_{\mathrm{msg}}(B(\mathsf{shk};\sigma,g),sc)`$, where $g=\mathrm{tg}(c,x,\beta)$.

That consent is an *approval* of $(\sigma,sc,c,x,\beta)$. It *names* block $b$ if $x=|b|$ and $\beta$ is the hash of $b$.

The device signs for transparent inputs of its seed, on a digest that fixes $\sigma$, only if $lo=0$ and action 0 opens under their single account. Their keys otherwise sign only transactions without cells, which our results do not cover. Spend keys otherwise sign only messages $`H_{\mathrm{msg}}(\sigma',\cdot)`$ with $\sigma'$ a $B$-hash under another tag. These are attestations, and approvals for branches that use the deadline rule.

The device that signs for action 0 refuses transparent inputs whose keys come from another seed. So a wallet with such inputs does all its signing on its host (Appendix B.7 of [the cell design](../systems/cell-design.md)), and our theorems do not cover it. Its transparent signatures name no block, so the host sets the public expiry height in $X$ to $h_0+W_0$.

**Without slow accounts,** there are two digests, no class and no quick bit. What remains is a signed anchor with one hidden bit. Every signature is quick, and Sections 4 and 5 still hold.

## 4. How long an approval lasts

**The game.** The challenger runs the devices of unleaked members and logs their approvals, which we call *honest*. Which keys leak is fixed when they are made. The adversary knows every $Z$ and every leaked key, and controls all hosts, provers and miners. It grows a tree of blocks. It outputs valid chains, versions verified on them with all their witnesses, and any openings that it likes. A nullifier *opens under* $Z$ if one of the openings in the game, from a witness, a call of Approve or the adversary's output, yields it and is under $Z$.

The proofs also allow signing keys that leak during the game, if a key counts as leaked when it leaks by the end, and $`\varepsilon_{euf}`$ and $\varepsilon_X$ are read in that game. For $K$ independent keys, either error is at most $K$ times the advantage against one key, since a reduction can guess the key of the forgery, which it is then never asked to reveal. That costs 30 bits for $2^{30}$ keys, unless the scheme has a tighter bound for many keys. For member keys derived from seeds, the error of one seed's derivation is added to that advantage, inside the factor $K$. Which keys $\eta$ of Lemma 4(b) and Proposition 7 stay hidden must still be fixed at the start.

Our results are stated given witnesses, and a witness here is never the cell design's [simulation trapdoor](../../conventions.md#proofs). To apply them to a real chain one must assume that witnesses can be extracted from its proofs, [as is usual with recursion](../../07-recursion.md).

Lemma 1(b), the step establishing that a named block existed before its approval, models the block hash as a random oracle and places its queries in a time order. It applies only to classical queries. Theorem 1(c) and the first form of Theorem 3 depend on it and carry the same restriction. Part (d) of Lemma 4 and Corollary 2(b) are limited in the same way, because they also order the queries in time. Part (c) of Lemma 4 and the remark following Proposition 7 count queries to random oracles, and we give the quantum form of each beside it. All remaining proofs on this page are sequences of reductions that run the adversary a single time and inspect only its classical messages. Through [the one-run lift](../../12-quantum-proofs.md#the-one-run-lift), those results extend to quantum adversaries that send classical messages, with witnesses still taken as given, provided each error term is evaluated against such adversaries. In that setting, $\varepsilon_X$ is small only when the transparent keys are post-quantum.

**Lemma 1 (what an approval fixes).**

(a) A message $`H_{\mathrm{msg}}(B(\mathsf{shk};\sigma,\mathrm{tg}(c,x,\beta)),sc)`$ fixes $\sigma,sc,L,P,c,x,\beta$. A block hash fixes the block and the chain below it.

(b) Model the block hash as a random oracle. Let there be $q$ approvals and $Q$ queries to it, counting all parties and the final check of the chains. Except with probability $Q(q+Q)/2^{256}$, an approval that names a block $b$ of an output chain comes after the first hashing of every header of $[b]$.

*Proof.* (a) The message is three nested hashes of these values. For the chain, use induction along the parent fields.

(b) Call a fresh query bad if its answer is the $\beta$ of an earlier approval, or the parent field of a header queried so far, its own included. The answer is uniform and there are at most $q+Q$ such strings, so a union bound over the $Q$ queries gives the probability. If no query is bad, then $b$ was hashed before the approval, and each parent before its child. ∎

The next lemma reads the rules A1 to A4 across a whole transaction.

**Lemma 2 (tiling and the quick signature).** The actions of a verified version split into ranges, each under one scope $sc$, and each range splits into *runs*. All the openings of a run have one policy. Keys at $t$ distinct member leaves of its tree have valid signatures, each on $`H_{\mathrm{msg}}(d_{2c+j},sc)`$ for its own $(c,j)$, and at least one of these has $c=0$.

*Proof.* Adjacent cells open one link to one state. So the witnesses form a single execution, from a closed state to $o=0$, and all the cells hold the same four digests. A scope is set only when none is open and is kept until $a=hi$, and the last action closes a range. This gives the ranges.

A run starts at each $sw=1$, which is forced at $lo$, with $\nu=t$ and $\omega=1$. It ends at the next $sw=1$ or when the range closes, and both require $\nu=\omega=0$. Inside the run, $\pi$ fixes the root. The count $\nu$ falls only at an active signature check, by one and at a rising index, and $\omega$ falls only at an active check with $c=0$. ∎

The quick signature shortens a payment's life only if an honest device made it. In a slow account, a leaked key can supply it at any time. So we call an honest account *prompt* if it is not slow, or if $f=0$. Parts (a) to (c) of the theorem say that a payment from a prompt account executes within $W_0$ blocks of an honest approval, and one from any honest account within $W_1$. Parts (d) to (f) say what bounds the fee and what the device read.

**Theorem 1 (approvals expire).** Except with probability $`\varepsilon_{euf}+\varepsilon_{cr}`$, the following holds whenever a version with anchor $h$, verified on $C$ under a branch that follows Section 3, shows a nullifier that opens under an honest account $Z$, in a range with scope $sc$.

(a) At least $t-f$ distinct unleaked members approved $(\sigma,sc,c,x,\beta)$, each with its own $(c,x,\beta)$. Each approval names block $x$ of $C$, with $`x\in\{h,h-8\}`$ if $c=0$ and $`x\in\{e,e-P\}`$ if $c=1$. If the version is accepted at $y$, then $`x<y\le x+W_c`$, which is the height that the device showed.

(b) If $Z$ is prompt, one of these approvals is quick.

(c) With $Q(q+Q)/2^{256}$ added to the error as in Lemma 1(b), each of these approvals has $y\le T^{\ast}+W_c$. Here $T^{\ast}$ is the greatest height up to which all the blocks of $C$ were hashed before that approval.

(d) The fee is at most the cap of the range of action 0, and at most the value of output 0, from which it is deducted. For the approval of (b), it is $\varphi(x)$ or $\varphi(x+8)$ on $C$.

(e) Each of these calls of Approve had $Z$ among its accounts, read the cells of this range, this $X$ and this scope, and opened each nullifier of the range with the witness's opening. The sighash executes at most once on a chain.

(f) Add $\varepsilon_X$ to the error, and take any version, verified under a branch that follows Section 3, with a transparent input whose key is unleaked and whose single account is honest. Then action 0 opens under that account, so (a) and (b) give a quick approval by it.

*Proof.* (a) By Fact N, the run of that action has the policy $\pi(Z)$. By Lemma 2 and Fact N, the keys of $t$ distinct members of $Z$ have valid signatures. At least $t-f$ of them are unleaked, and each of those signed its message, or we have a forgery. The message's first argument has the tag $\mathsf{shk}$, so it was signed in Approve. By Lemma 1(a), the approved tuple and constants are those that the validator used.

For $c=0$ we have $y\le h+L\le x+8+L$. For $c=1$ we have $h\le e+P-8$, since 8 divides $h$ and $P$, and $e\le x+P$. So $y\le x+2P-8+L$. In both cases $`x\le h<y`$.

(e) The call recomputed $\sigma$, which fixes every cell and $X$. It opened each nullifier of the range under one of its accounts. By Fact N its opening is the witness's, and for our action the account is $Z$. The sighash fixes the nullifier of action 0, which is recorded only once.

(b) If $f=0$, the signature with $c=0$ in Lemma 2 is under an unleaked key. If $Z$ is not slow, take any approval from (a). By (e), $Z$ is among the accounts of its call. A slow account is always alone in a call, so the device required $c=0$.

(c) Lemma 1(b) gives $x\le T^{\ast}$.

(d) This is rule A1, with $`h\in\{x,x+8\}`$.

(f) The input carries a signature on a digest that fixes $\sigma$. Unless it is a forgery, it comes from a call on this transaction that opened action 0 under the single account. That account is honest and prompt. ∎

The adversary has two ways to stretch the bound. Private blocks count in $T^{\ast}$, so a miner whose private lead later wins gains that lead. And the host picks the branch from the device's table. The branch must be active when the payment executes, but near a change of branch a lying host can get the greater of two windows.

### What one approval can cost

Under the deadline rule, Theorem 2(d) of the joint-payment protocol bounds what accounts can lose by what their devices showed. Changing the message leaves that bound intact. For each account in a call, the device adds up the value $\mathrm{in}$ of that account's inputs and the value $\mathrm{kept}$ of its own outputs, counting output 0 minus the cap. Its screen lists these sums, the total $\mathrm{named}$ of the outputs that it names, and the remainder across the whole call, $\mathrm{rest}=\mathrm{in}-\mathrm{kept}-\mathrm{named}-\mathrm{cap}$. For a call with several accounts, it insists on $\mathrm{kept}\le\mathrm{in}$ for each, and the cap is 0 unless $lo=0$.

**Corollary 1 (loss).** Take an accepted version and a set $S$ of honest accounts. For each range that holds an action under $S$, pick one approval from Theorem 1(a). The *loss* of $S$ is the value of its leaves that are spent, plus the transparent inputs counted for it, less the own outputs made for it. Except with probability $`\varepsilon_{euf}+\varepsilon_{cr}`$, it is at most $\sum(\mathrm{in}-\mathrm{kept})$ over the picked calls and the accounts of $S$ in each, and at most $\sum(\mathrm{named}+\mathrm{cap}+\mathrm{rest})$ over the picked calls.

*Proof.* By Lemma 2 the ranges are disjoint, and every action under $S$ lies in a picked range. By Theorem 1(e) and Fact N, a picked call counts each input of its range once, under its true account and with the witness's opening. That opening gives the value of the spent leaf, by the supply theorem of the joint-payment protocol (Theorem 1 there), whose proof uses rules S, S2, O and B and the bound on the fee in A1. The call also recomputed the commitment of each own output, which $\sigma$ fixes and consensus files. Such an output is worth at least what $\mathrm{kept}$ counts for it, by Theorem 1(d) at output 0. This gives the first bound.

If a picked call has an account outside $S$, then it has several accounts, each with $\mathrm{in}-\mathrm{kept}\ge 0$. So we may sum over all its accounts, and the total is $\mathrm{named}+\mathrm{cap}+\mathrm{rest}$. ∎

Theorem 2(h) of the scanning wallet carries over in the same way, with its own error bound. It applies to a device that obeys rules D0 to D4 of that page and whose only changes are the signed message and the deadline line. The signature rules enter its proof only via Lemma E.2 of that page and the clauses about ranges, runs and the fee in its Lemma B.2. Here, Lemma 2 and Theorem 1(a), (d) and (e) take over their role.

No sighash executes twice, and sighashes that share an input conflict with each other. As a result, there is only one way for [lost or stale files](../../goals.md#r39) on a host to cost an account more than the screens for one sighash showed: through approvals of two sighashes on disjoint inputs. That case is the subject of the next section.

## 5. When it is safe to try again

A host that retries wants to know that the two attempts cannot both execute. It sees only one chain, which may not be the one that wins. So it looks for a block at which the first attempt is *dead*, whatever is mined on top, and has the retry name that block.

Let action $a_1$ of sighash $\sigma_1$ open under a prompt account, and let the branch of $\sigma_1$ follow Section 3. An approval is *on* $(\sigma_1,a_1)$ if it approves $\sigma_1$ with a range that holds $a_1$. A quick approval $(x,\beta)$ has *lapsed at* block $b$ if $x+W_0\le|b|$, or if no chain holds both $b$ and a block that the approval names. The attempt $(\sigma_1,a_1)$ is *dead at* $b$ if $\sigma_1$ does not execute in $[b]$, and either one of its conflict values is recorded in $[b]$, or every honest quick approval on it, in the whole game, has lapsed at $b$.

**Lemma 3 (a dead attempt stays dead).** Outside the error events of Theorem 1(a) and (b), let $\sigma_2$ execute on $C^{\ast}$, under an approval from Theorem 1(a) that names $b$ or a descendant of $b$. If $(\sigma_1,a_1)$ is dead at $b$, then $\sigma_1$ does not execute on $C^{\ast}$.

*Proof.* $C^{\ast}$ holds the named block, and hence $[b]$ by Lemma 1(a). So $\sigma_1$ could execute only at a height $y>|b|$. A recorded conflict value bars that. Otherwise Theorem 1(a) and (b) give an honest quick approval on $(\sigma_1,a_1)$ that names a block of $C^{\ast}$ and has $x+W_0\ge y>|b|$. That approval has not lapsed at $b$, a contradiction. ∎

### One block for each sighash

Being dead involves every approval in the game, and a host cannot see them all. A clone of the host might have the same sighash approved tomorrow, naming a later block. We prevent this by making the sighash depend on the block, through the cells' nonces.

**The one-block rule** binds the hosts of single and shared accounts.

- A build fixes the block $b$ at the newest anchor of its chain. In a joint payment it takes the layout's block, which must be one of the two newest anchors of each party's chain. All its inputs, transparent ones too, lie in $[b]$.
- The height and hash of $b$ go into the session, and into the intent $V$ from which every nonce $N$ is derived. $V$ also holds the branch id, $L$, $P$ and $m$. Otherwise a host with stuck randomness could repeat a nonce across branches, and so link two transactions.
- A host calls Approve only on a session that it built, or that it received unaltered from the host of the account that built it. The call names $b$. Its sighash holds the whole build, and its range covers only that build's cells.
- If $b$ has left the chain, or no usable anchor remains, the host builds again.

A single or shared account is *intact* if none of its members leaks, its hosts keep this rule, only they call its devices, and sessions pass between them over private, authenticated channels. In this section the challenger runs the hosts of intact accounts, and a *build* is a build by such a host. The adversary may clone these hosts, roll them back, choose their randomness and show them chains of its choosing. Every version that it shows to a host is among its outputs, with all its witnesses. Co-payers and provers may be malicious.

**Lemma 4 (one block).** Let $\varepsilon_N$ bound the probability that two builds at different blocks have a nonce in common.

(a) Except with probability $`\varepsilon_N+\varepsilon_{cr}`$, the following holds for any action $a$ under an intact account. Every honest approval on $(\sigma,a)$ follows a build that made the cell of $a$, all the builds that made this cell have one block, and all these approvals name it.

(b) Suppose that a build computes $r=F(\eta;z,V)$ and $N_i=F(r;i)$, where $z$ is the host's randomness and $F$ is a PRF with error $`\varepsilon_{prf}`$ under many independent uniform keys, chance repeats of a key included. Let the keys $\eta$ of the hosts be independent, uniform and hidden from the adversary. If $\eta$ and $r$ are used only as keys of $F$, and at most $n$ cells are built, then

```math
\varepsilon_N\le\varepsilon_{cr}+2\varepsilon_{prf}+n^2/2^{193}.
```

If values $r$ are revealed, for example to a prover, the bound holds with $n$ replaced by 2,048 times a bound on the number of builds.

(c) Suppose instead that $V$, $r=G(z,\eta,V)$ and $N_i=F(r;i)$ are computed by random oracles, with 256-bit answers for $V$ and $r$. If all parties make $Q$ queries in all, then $`\varepsilon_N\le\varepsilon_{cr}+Q^2(2^{-193}+2^{-257})`$, whoever knows $\eta$.

(d) In the model of (c), let the block hash be a random oracle too, and let $Q$ also bound the number of cells in all calls of Approve. Fix a moment $\tau$, and take an account with no leaked member that meets the other conditions of an intact account only after $\tau$: every later call is on a session built under the rule after $\tau$. Except with probability $`\varepsilon_{cr}+Q^2/2^{191}`$, the following holds whenever such a build, at a block $b$ that was first hashed after $\tau$, makes the cell of an action $a$ under such an account. All honest approvals on $(\sigma,a)$ come after $\tau$ and name $b$.

*Proof.* (a) By Fact N, an approval on $(\sigma,a)$ has the account among the accounts of its call. So the call is on a session whose build made the cell of $a$, and it names the block of that build. The sighash fixes the cell's nonce. Two builds that made the cell share the nonce, and therefore have the same block.

(b) Different blocks give different $V$, or we have a collision. Replace $F(\eta;\cdot)$, and then each $F(r;\cdot)$, by independent random functions, and take a union bound over pairs of 192-bit nonces. If $r$ is revealed, draw all the values $r$ in advance after the first step. A repeat among all the $F(r;i)$ is then an event that does not involve the adversary.

(c) Different blocks have different hashes, or we have a collision. Unless two 256-bit answers are equal, different blocks then give different $V$ and so different $r$. The two nonces are then answers at different points. There are at most $Q^2/2$ pairs of queries, and a pair agrees with probability $2^{-256}$ in the first case and $2^{-192}$ in the second.

(d) Approvals after $\tau$ name $b$ as in (a), with the bound of (c). It remains to exclude an approval on $(\sigma,a)$ before $\tau$, which would have read the cell's nonce $N$. Call a fresh answer bad if it equals the block hash in an earlier query for $V$, the $V$ in an earlier query for $r$, or the key in an earlier query of $F$. This has probability at most $Q^2/2^{256}$. Otherwise the build's queries for $V$, $r$ and $N$ were each first made after the answer that they contain, and so after $\tau$. Then $N$ is a fresh answer that equals one of at most $Q$ nonces read before $\tau$, which has probability at most $Q^2/2^{192}$. The terms sum to less than $Q^2/2^{191}$. ∎

**In our wallets,** $\eta$ is the *hedge key*, derived from the seed that also gives the signing keys. If that seed is hidden, making $\eta$ uniform and independent of all else that the seed gives adds the error of the derivation to (b), and twice that error to Proposition 7. Clones and restored copies of a host share one $\eta$. The proof of (b) allows this, since different $V$ are still different points. In the scanning wallet and the cell design, a host with no hedge key derives one from $Z$, which the adversary knows. For such a host, (b) and Proposition 7 apply only with $z$ as the key: it must be uniform and hidden, and $r$ must be pseudorandom under it. Parts (c) and (d) need no hidden key, which matters because a lying host keeps the hedge key that it was given.

The block hash is part of $V$ in all three of our wallets. The scanning wallet and the cell design compute $r$ and the nonces in the form that (c) assumes. The joint-payment protocol makes its secret a sum of PRFs. When one of a session's keys is hidden, the proof of Theorem 9(c) for that protocol yields $`\varepsilon_N\le 3\varepsilon_{prf}+\varepsilon_{cr}+Q^2/2^{191}`$, with $Q$ as it is defined there. Its nonces also have the form of (c) and (d) if its hashes and PRFs are random oracles. The session id, which hashes the layout and so the block hash, stands for $V$, and the session's secret stands for $(z,\eta)$.

**Values.** The 24-byte nonce limits the oracle bounds, which [a script](../../code/keys/expiring-approvals/bounds.py) evaluates. The term in (c) reaches 1/2 at $Q=2^{96}$ and the term in (d) at $Q=2^{95}$, well short of the $2^{128}$ classical queries of [profile P1](../../conventions.md#profiles-p1-and-p2). For $\varepsilon_N$ in (c) the figure is tight, since whoever knows $\eta$ and chooses $z$ can search for two equal nonces by birthdays. A 32-byte nonce, at 8 more bytes per cell, would give about 127 bits in both. In (b) the last term is $2^{-113}$ for $n=2^{40}$ cells.

Fresh randomness also lifts the limit in (d). Suppose that every build after $\tau$ draws a fresh uniform $z$ of 256 bits and derives its nonces from it at once, as in (c), and let $n$ bound the cells of these builds and of all calls of Approve. Then $Q^2/2^{191}$ gives way to $nQ/2^{255}+n^2/2^{191}$, for any block $b$, in (d) and so in Corollary 2(b). Indeed, a build's queries for $r$ and for its nonces are new unless its $z$ or its $r$ appears in an earlier query, which has probability at most $2Q/2^{256}$. Each nonce is then a fresh answer, and equals one of at most $2n$ others with probability at most $2n/2^{192}$. At $n=2^{40}$ and $Q=2^{128}$ the new terms are about $2^{-87}$, and the term of Lemma 1(b), which gives about 127 bits, becomes the limit.

**Quantum queries.** The PRF-based bounds carry over by the one-run lift (Section 4). If $F$ is a random oracle with 256-bit keys, and $Q$ counts the honest queries too, [Lemma K5](../quantum-proofs/quantum-oracle-kit.md#k5-a-quadratic-bound-for-static-keys) gives $`\varepsilon_{prf}\le 4Q^2/\lfloor 2^{256}/U\rfloor+U^2/2^{257}`$ in each step of (b), where $U$ bounds the number of keys $\eta$ and the number of builds. That is $2^{-86}$ at $U=2^{40}$ and $Q=2^{64}$. In (c) the term becomes $3Q^3/2^{192}$, which reaches 1/2 near $Q=2^{63}$. By [Lemmas K4c and K4e](../quantum-proofs/quantum-oracle-kit.md#k4-the-compressed-oracle), the oracle's database holds two equal answers with probability at most $\frac{8}{3}Q^3/2^{192}$, and it misses one of the six evaluations of the two builds with probability at most $5/2^{192}$. We have no quantum form of (d).

### The retry test

What a host knows of an earlier attempt is an *entry*. It consists of $(\sigma_1,a_1)$, the conflict values, a block $b_1$ and a last height $D_1$, and it arises in one of two ways.

- The host logs it before its own call of Approve, for an action $a_1$ in the range of that call. Then $b_1$ is the session's block, and $D_1=|b_1|+W_0$.
- The host makes it from a version that it has seen, with anchor $h'$, verified on a chain $C'$. It cannot tell which of two blocks was named, and allows for both. So $b_1$ is block $h'-8$ of $C'$, and $D_1=h'+W_0$.

A retry is *named* if the host knows which entry it repeats. A build at block $b_2$ *passes the test* for that entry if the host has read the bodies of $[b_2]$ above $|b_1|$ without gaps, $\sigma_1$ does not execute there, and one of the following holds.

- (tied) The build spends an input of $\sigma_1$.
- (i) The attempt has expired: $D_1\le|b_2|$.
- (ii) A rival got there first: a conflict value of $\sigma_1$ is recorded in $[b_2]$.
- (iii) The attempt is on another fork: $|b_1|\le|b_2|$ and $b_1\notin[b_2]$.

If it can establish none of these, for instance because it lacks the hash for (iii), the host waits or refuses. The conditions are read at $b_2$ rather than at the tip, because $b_2$ is all that the retry's approval fixes.

**Theorem 2 (named retry).** Let action $a_1$ of $\sigma_1$ and action $a_2$ of $\sigma_2\ne\sigma_1$ open under intact single or shared accounts, and let the branches of both sighashes follow Section 3. Let $\sigma_2$ hold the cells and transparent data of a build that made the cell of $a_2$ and passed the test for an entry of $(\sigma_1,a_1)$. Except with probability $`\varepsilon_{euf}+\varepsilon_{cr}+\varepsilon_N`$, no valid chain executes both, whoever holds the signatures and witnesses.

*Proof.* If the build is tied, the two show a common conflict value, by Fact N if the input is a note. That value can be recorded only once.

Otherwise let $b$ be the one block that all approvals on $(\sigma_1,a_1)$ name, by Lemma 4. For a logged entry, $b=b_1$. For an entry made from a version, Theorem 1(a) and (b) show that $b$ is block $h'$ or $h'-8$ of $C'$. In both cases $b$ is $b_1$ or a descendant, and $|b|+W_0\le D_1$. Any execution of $\sigma_1$ lies above $|b|$, so the host's reading shows that there is none in $[b_2]$.

Under (i), every approval has lapsed by height. Under (ii), a conflict value is recorded. Under (iii), a chain through $b_2$ has another block at height $|b_1|$, so it holds neither $b_1$ nor $b$. In each case the attempt is dead at $b_2$. If $\sigma_2$ executes, its approval on $a_2$ names $b_2$ by Lemma 4, and Lemma 3 applies. ∎

With even one leaked member the conclusion fails, so an honest account does not suffice. The following attack works on our construction in a 2-of-3 account. The first attempt names block 10,000, and a retry that is not tied passes (i) at block 10,072. The leaked member hands the retry's session, with its block changed to 10,064, to an honest co-signer whose host has no entry for the first attempt. Then a fork that replaces block 10,072, which is at least 11 deep, can execute the first attempt at that height and the retry above it. In [a scaled-down model](../../code/keys/expiring-approvals/retry_lines.py), random search turns up such a chain for 167 of 984 untied retries with the block one anchor lower. With the true block, it finds none. A co-signer refuses if its host has the entry and runs the test at the block that it names. The attack therefore depends on a host that has lost the entry or does not test the session against it, or on a co-signer who was not in the first quorum. In the last case a double payment needs no fork at all (Section 7).

The test concerns one sighash, so a retry must pass it for every entry of its request. A version in which the host finds no action of its own single or shared accounts may come from a slow account, and needs the longer wait of Section 9. The cell design's own retry rules let a host go ahead in more cases, which the theorem does not cover. For example, the retry may spend a note descended from an input of the first attempt, the first attempt may have no input, or the new build may be a cancellation, which never waits.

### A host with no log

A restored host has no entries and no knowledge of what was approved earlier. It knows, though, that those approvals named old blocks. It can thus wait until every one of them must have expired, and only then read the chain. Theorem 3 uses $T_0$ to bound the heights that earlier approvals could name, in a way that differs between the two forms, and $\tau$ stands for the moment of the restore. If the branch does not change, $`\bar{W}_0`$ and $W_0$ coincide.

**Theorem 3 (wait and read).** Fix a height $T_0$ and a valid chain $C$. Let every branch that is active above $T_0$ follow Section 3. Let $`\bar{W}_0`$ be the greatest $W_0$ of a branch that is active at some height in $(T_0,T_0+W_0]$, where each branch is measured by its own $W_0$.

Let action $a_1$ of $\sigma_1$ open under a prompt account. Let action $a_2$ of $\sigma_2$ open under an honest account, let the branch of $\sigma_2$ follow Section 3, and let all honest approvals on $(\sigma_2,a_2)$ name a block $b_2$. In each of the following two cases, $C$ executes both sighashes only if $\sigma_1$ executes in $[b_2]$, which the host reads first.

*First form, for any earlier hosts.* Fix a moment $\tau$. Every honest quick approval on $(\sigma_1,a_1)$ precedes $\tau$ or names a block that was hashed before $\tau$. The height $T_0$ bounds that of the blocks of $C$ that were hashed before $\tau$, and $`|b_2|\ge 8\lfloor T_0/8\rfloor+\bar{W}_0`$. The error is $`\varepsilon_{euf}+\varepsilon_{cr}+Q(q+Q)/2^{256}`$.

*Second form, for low approvals.* All honest quick approvals on $(\sigma_1,a_1)$ have $x\le T_0-10$, and $`|b_2|\ge 8\lfloor(T_0-10)/8\rfloor+\bar{W}_0`$. The error is $`\varepsilon_{euf}+\varepsilon_{cr}`$.

*Proof.* Since $\sigma_2$ executes, $C$ holds $[b_2]$ by Theorem 1(a). Let $\sigma_1$ execute at $y$. The branch active at $T_0+1$ gives $`\bar{W}_0\ge 24`$, so $T_0\le|b_2|$ in both forms, and we are done if $y\le T_0$.

Otherwise Theorem 1(a) and (b) give a quick approval with $8\mid x$ and $y\le x+W_0$, where $W_0$ belongs to the branch active at $y$. In the first form block $x$ of $C$ was hashed before $\tau$, by Lemma 1(b) or by hypothesis, so $x\le T_0$. In the second $x\le T_0-10$. So $y$ lies in $(T_0,T_0+W_0]$, which gives $`W_0\le\bar{W}_0`$ and $y\le|b_2|$. ∎

The hypotheses on approvals come from Lemma 4.

**Corollary 2 (a restored host).** (a) Let $a_1$ and $a_2$ open under intact accounts. Let a build on a chain with tip at most $T_0$ make the cell of $a_1$, and let a build at $b_2$ make the cell of $a_2$. Then the hypotheses on approvals of the second form hold, with $\varepsilon_N$ added to the error.

(b) In the model of Lemma 4(d), let $a_1$ and $a_2$ open under accounts as there. Let some honest approval on $(\sigma_1,a_1)$ precede $\tau$. Let a build after $\tau$ make the cell of $a_2$, at a block $b_2$ that was first hashed after $\tau$. Then the hypotheses on approvals of the first form hold, with $Q^2/2^{191}$ added to the error.

*Proof.* (a) An intact account is prompt. By Lemma 4(a), all approvals on $(\sigma_1,a_1)$ name the block of the first build, whenever they are given. That block is one of the two newest anchors of a chain with tip at most $T_0$, so its height is at most $T_0-10$. Likewise all approvals on $(\sigma_2,a_2)$ name $b_2$.

(b) With no leaked member, the account of $a_1$ is prompt. An approval on $(\sigma_1,a_1)$ after $\tau$ names the block of a build after $\tau$ that made the cell of $a_1$. That block was hashed before $\tau$, since otherwise Lemma 4(d) would exclude the earlier approval. The claim on $\sigma_2$ is Lemma 4(d). ∎

If $T_0$ is the tip at the restore, the newest anchor gets to the required height 65 to 72 blocks later in the second form, and 75 to 82 blocks later in the first. This is a requirement on the block of the new build. For a joint payment laid out on the older of the two newest anchors, both figures grow by 8 blocks.

The restored host has no view of $T_0$ and must work with a bound on it. Under the second form, its own tip is an adequate bound only if no earlier host built on a higher one. Consider an earlier host that saw block 10,018 and named block 10,008, and a restored host whose starting tip is 10,017. The restored host reads as far as block 10,072, yet the first payment can execute as late as height 10,080, and no fork is needed for that. Waiting 75 to 82 blocks accounts for earlier tips as much as 10 blocks above the host's own. For a host that is given a stale chain and later fast-forwarded, the wait falls short in either form.

Under the first form, $T_0$ is the public tip plus any private lead that later prevails. That lead is invisible to every host, yet the bound must include it. A host that lies is free to name a private block at the next multiple of 8. If the lead then wins, $\sigma_1$ can execute up to 8 blocks above a $b_2$ chosen relative to the public tip. Because $b_2$ is itself 65 or more blocks above the public tip, hashing it before the restore would take a private lead of that length.

A shared account with one leaked member can break either hypothesis on approvals. In our opening example, have the payment come from a 2-of-3 account, and restore a host at height 10,013 that reads up to block 10,072. The leaked member may have steered its co-signer into naming block 10,008 for the first payment, which then executes at heights up to 10,080. Alternatively, as in the attack after Theorem 2, it may get a co-signer to name block 10,064 for the new payment.

From the chain, the host learns only which payments executed. The payee is visible only if the payment recorded one, and no one but the user can distinguish a retry from a new debt.

When a host may delete an entry is an open question, and the obvious rule fails. In [our wallet model](../../code/keys/expiring-approvals/wallet_model.py), a host drops the entries of a request 128 blocks after the last of them expires, as measured on the chain it is being shown. Later on, the same host can be given a stale chain and build at a block at which the forgotten attempt has not yet expired. Across runs in which single and joint payers follow every other rule, the wait after a restore among them, both attempts could execute in 2 of 69 pairs of attempts on disjoint notes. If hosts kept their entries, none of 56 pairs could.

### A line of retries

A retry may itself be retried, by a host that has lost all entries but the latest. It is still safe if an input of the first attempt has been handed down the line, because the first and last attempts then conflict.

**Lemma 5 (lost ancestors).** Take builds $v_1,\ldots,v_k$ of intact single or shared accounts, at blocks $b_1,\ldots,b_k$. Let $v_1$ have an input, and let each $`v_{i+1}`$ be a named retry of $v_i$ alone, whose host has scanned its chain completely and follows two rules.

- It spends all the inputs of $v_i$ that lie in $`[b_{i+1}]`$ and are unspent on its chain, however old the entry is.
- It waits while $`|b_{i+1}|<|b_i|`$ (or $`|b_{i+1}|<h'`$, for an entry made from a version), and while an input of $v_i$ is spent above $`b_{i+1}`$ on its chain.

Suppose that $[b_k]$ holds $`b_2,\ldots,b_{k-1}`$. Let $\sigma_1\ne\sigma_k$ hold the cells and transparent data of $v_1$ and $v_k$, under branches that follow Section 3. Then, with the error of Theorem 2, both execute on a chain only if $\sigma_1$ executes in $[b_k]$.

*Proof.* Suppose that both execute on $C^{\ast}$, the first above $|b_k|$. By Theorem 1 and Lemma 4, $C^{\ast}$ holds $b_1$ and $b_k$. So it holds all the $b_i$, and by the first wait their heights do not fall. An input $\iota$ of $v_1$ lies in $[b_1]$, and is unspent on $C^{\ast}$ through height $|b_k|$.

If $v_i$ spends $\iota$, then $\iota$ lies in $`[b_{i+1}]`$ and is unspent there. By the second wait it is not spent higher up on the host's chain, so $`v_{i+1}`$ spends it too. Thus $v_k$ spends $\iota$, whose conflict value can be recorded only once. ∎

The conditions matter. In [the scaled-down model](../../code/keys/expiring-approvals/retry_lines.py), 71 of 8,062 pairs of attempts that are not neighbors in their line can both execute, and each of the 71 has an intermediate block outside $[b_k]$. If hosts take only the last input, or skip a dead entry, or drop both waits as a cancellation does, then both attempts can execute even when $[b_k]$ holds every intermediate block.

## 6. Two lower bounds

The deadline rule checks that $D\le h+1216$, which looks like a limit on an approval's life. But the anchor $h$ is chosen when the proof is made, so the check only says that a distant deadline must be used late. The same trick, with a leaked key, shows that the slow window in Theorem 1 cannot be shortened.

Say that a rule has *horizon* $W$ for a class of accounts if no payment from an account of the class executes more than $W$ above the greatest height that existed at its last honest approval.

**Proposition 6 (lower bounds on the horizon).** Let devices and users have no clock, let the branch stay active up to the heights named, and let the fee stay under the cap.

(a) Under our deadline rule, a payment approved at tip $T$ can execute at any height $D\ge T+64$ that is a multiple of 8 and fits the scope's field. So the rule has no horizon short of the end of the branch.

(b) Under the construction of Section 3, slow accounts with $`1\le f<t`$ have no horizon below $W_1$.

*Proof.* (a) The host picks $D$ and gets the approval now. Later it proves at $h=D-64$. The inputs are still under the root, and a miner includes the version at height $D$.

(b) At a tip $x\ge P$ with $P\mid x$, the host gets $t-f$ slow approvals that name block $x$. At the anchor $h=x+2P-8$ we have $e-P=x$, so they still count. The leaked keys supply the other signatures as quick ones, and a miner includes the version at $h+L=x+W_1$. ∎

Both cases are exercised on the prototype's ledger by [the circuit's tests](../../code/keys/expiring-approvals/named-cell/tests.out).

## 7. Which ways of paying twice remain

Our wallets under the deadline rule risk paying twice in several ways, which are discussed in Sections C to E of [the scanning wallet](../wallets/scan-stateless-wallet.md) and around Proposition 3 of [the joint-payment protocol](../wallets/session-memory-joint-payments.md). For single and shared accounts, naming a block closes or shortens those that come from a long-lived approval.

| Under the deadline rule | With a named block |
| --- | --- |
| A prover revives a dropped payment, up to 1,216 blocks past its anchor. | It has two anchors, and 72 blocks from the named block (Theorem 1). |
| A host gets a far deadline past a device with no clock. | At most 72 blocks above the tip, plus any private lead that wins (Theorem 1(c), for a classical random oracle). |
| A restored host cannot read $D$, and must wait up to 1,216 blocks. | If no member leaks, it waits 65 to 72 blocks after honest hosts that saw no higher chain. After lying hosts it waits 75 to 82 from the current tip, plus any private lead that wins (Theorem 3, Corollary 2). |
| A version that the host has seen does not bound later approvals. | For an intact account, that sighash cannot execute above $h'+72$ (Lemma 4). Other sighashes for the same debt are not bounded. |
| A fork might revive the first attempt beside a named retry. The joint-payment protocol excludes this for one honest host that proves for itself and has a complete log (Proposition 3(d) there). A spent transparent input does not end an approval there, so the retry may have to wait for the deadline. | Closed for intact accounts and retries that pass the test, even with delegated provers (Theorem 2). |
| One entry in a line of retries is lost. | Closed for intact accounts whose hosts keep the two rules of Lemma 5, if the lost attempt has an input and was not already mined, and the line stays on one chain. |

What remains is mostly a matter of two approvals that know nothing of each other.

**Attempts that are never tested.** Two live clones of a host can pick disjoint notes. So can two retries of the same entry, a restored host that builds at once, a request that is not marked as a retry, and a joint payment whose new layout is treated as a new request. The window for these is shorter than before, but it is still there. A user can also approve again after an unlogged payment was mined, or overrule the host's warning.

**Tests that see too little.** Further cases appear in Section 5: a host that deletes entries or begins from a stale chain, a line of retries that leaves its chain, and the retries the cell design permits without the test.

**Revived sessions.** Two sessions for one request may both be built before either is approved, so that neither has an entry to test. The remedy is to run the test again before every call of Approve, in one step with logging the new entry. Theorem 2 then applies if one host calls on both sessions and keeps its log between the calls. When $2t$ exceeds the number $n_Z$ of members, the two quorums share a member, so this holds if that member uses one host, which is not cloned, rolled back or restored in between. The test must be run on $[b_2]$ itself, identified by its hash. [Our scenarios](../../code/keys/expiring-approvals/scenarios.py) show both attempts executing when the host runs it on some other view of the chain.

**Disjoint quorums.** When $2t-n_Z\le f$, two quorums may have no honest member in common, and the party that collects the signatures can then pay twice without anyone approving twice.

**A lying host.** A host can simply ask the user twice. Within one account and one note format, the request tokens of [the joint-payment protocol](../wallets/session-memory-joint-payments.md) prevent this, for requests carrying an identifier with an expiry height $\mathrm{xp}$, if the user approves only by the request's code. As there, hosts and devices refuse a request whose format is not the branch's. Paying such a request requires spending a worthless note derived from the account and the request. Among the device's rules in that protocol is T3, which requires $\mathrm{xp}-1152\le D\le\mathrm{xp}$. We replace it with T3′: if the screen names an output under a request's code, then $x+W_c\le\mathrm{xp}$.

**Corollary 3 (request tokens).** Theorem 14 of the joint-payment protocol holds for the construction of Section 3, with rules T1, T2 and T3′.

*Proof.* Its proof uses rules A1 to A4 in three places. In (b) it needs an approved call that opened the token's nullifier, which Theorem 1(a) and (e) give. In (a) it bounds the height $y$ at which a screen is executed, that is, at which a witness uses its message. By Lemma 1(a) the screen's $(c,x,\beta)$ is then one that the validator offers, so $y\le x+W_c\le\mathrm{xp}$ as in Theorem 1(a). In (d) it needs the fee to be at most the value of output 0, which is Theorem 1(d). ∎

T3's lower bound exists only for privacy: it limits how long a request can be used to recognize an account. Accounts other than slow ones can retain it, in the form $\mathrm{xp}-1152\le x+W_0$.

**Copied mints.** A *mint*, a note paid from a miner's reward, needs no approval. A rival miner can still copy it into a sibling block, at its own expense.

The construction adds two cases of its own. One is the leaked member of a shared account, in Section 5. The other is slow accounts, whose window is $W_1$ and whose retry rules we only sketch, in Section 9.

## 8. Timing and cost

The table's figures are counts of blocks past $T$, the tip at the time of an honest build. The spread of each range depends on where $T$ sits relative to the anchors. The values are derived from the formulas by [a script](../../code/keys/expiring-approvals/heights.py), both for the life of 64 that we use and for a shorter life of 48.

| Event | Height | $L=64$ | $L=48$ | Deadline rule |
| --- | --- | --- | --- | --- |
| Last possible execution | $h_0+W_0$ | 55–62 | 39–46 | 95–102 by default, and up to 1,206 |
| The same with a lying host, counted from $T^{\ast}$ | $8\lfloor T^{\ast}/8\rfloor+W_0$ | 65–72 | 49–56 | to the end of the branch, unless the user checks the date |
| First tip at which a retry passes (i), for a logged entry | $h_0+W_0+10$ | 65–72 | 49–56 | 105–112 |
| The same for an entry made from a version at $h_0+8$ | $h_0+W_0+18$ | 73–80 | 57–64 | 1,217–1,224, as $D$ is hidden |
| Last execution of a version at $h_0$ | $h_0+L$ | 47–54 | 31–38 | 47–54 |
| Last tip at which the approval fits the newest anchor | $h_0+25$ | 8–15 | 8–15 | 48–55 |
| Last tip at which it fits an anchor that relays take | $h_0+33$ | 16–23 | 16–23 | 56–63 |

The second row needs the block hash. The first, the third and the last three do not: they would be the same under the deadline rule with life $L$, if hosts always set $D=h_0+W_0$. Nor is the first row especially short: the default expiry of [our recursive design](../systems/recursive-design.md), whose hash-based proofs anyone can merge, is 40 to 47 blocks.

If a joint payment is laid out on the older of the two newest anchors, take $h_0$ to be the named block. Every row except the second then drops by 8 blocks. When it is the retry that is laid out this way, rows three and four each gain 8. A retry passes (ii) between 10 and 17 blocks after a rival spend is mined.

The slow window can be traded against the time that a quorum has to sign. At $L=64$ it is 2,104 blocks for $P=1{,}024$, and 1,080 for $P=512$. An outsider who sees a version at anchor $h$ cannot tell the account's kind. Even if hosts keep their rules, including those sketched in Section 9, and no key has leaked, it knows that the sighash is dead only at height $e+W_1$, which can be as late as $h+2{,}104$. Under the deadline rule it waits until $h+1{,}216$, and without slow accounts until $h+72$.

**In the circuit.** [We added the construction](../../code/keys/expiring-approvals/named-cell/) to [the cell prototype](../../code/shared/cell-prototype/), which uses BLAKE3 in its standard mode. For the two depths of the note tree, 48 and 57, one cell needs 828 and 846 hash calls respectively, compared with 826 and 844 under the deadline rule. The two additional calls hash the longer statement. The proof layout already provides for 831 and 863 calls, so it stays unchanged. Under both rules the proofs come to 59.2 and 59.3 kB, and the circuits that merge them make identical numbers of calls. On one core of a Xeon Platinum 8488C, a proof takes 0.12 s at the first depth and 0.11 s at the second, and about 0.8 ms to verify, under either rule.

**Outside the circuit.** These costs are counted. Each validator computes four hashes for every anchor and four for every version, and it stores three older block hashes. A cell's statement gains 96 bytes that are never transmitted. The device computes two more hashes and takes 37 bytes of input in place of the 4-byte deadline, with no added round trip. Each host caches every eighth hash of the most recent $W_1+P$ blocks, amounting to 12.5 kB. All hosts do so, because an on-demand fetch of an old hash would expose a slow account.

**Models.** [The code](../../code/keys/expiring-approvals/README.md) has two executable models, with ideal cryptography and a single branch. One grows random trees of blocks, and the other walks at random through a wallet's retry rules, with forks, clones and lost logs. With all the rules in place, neither finds a retry of an intact account that can execute beside the attempt it was tested against. Both find such pairs once approvals no longer cover the block's hash. The counts from "the scaled-down model" in Section 5 are from the first, with an anchor at every second block and $L=6$.

## 9. Privacy, slow hosts and relays

### What a version shows

Each of the four digests is a public function of the chain, $h$ and $\sigma$, while the values $c,j,\omega$ appear nowhere except in witnesses and salted links. The one-block rule additionally lets the named block into the nonces, though only via $r$. So a version should not disclose which block was named. Two error terms come from [the joint-payment protocol](../wallets/session-memory-joint-payments.md#notation-and-assumptions): $`\varepsilon_{wi}`$, for distinguishing a proof made with a valid witness from one made with the simulation trapdoor, and $`\varepsilon_{salt}`$, for distinguishing links with uniform salts from uniform strings.

The game is for a payment with one builder. The adversary knows the accounts and chooses a chain, an anchor $h$, a public salt $s$ and a *plan*, which gives the inputs, the payments, the scopes and $X$. It also chooses two *namings*. A naming gives the block of the build and, for each action, the signer and $(c,j)$, such that the honest prover's witnesses are valid at $h$. The challenger takes naming $\gamma$, for a hidden bit $\gamma$, and builds with $r=F(\eta;z,V)$. The key $\eta$ is as in Lemma 4(b), and is never otherwise evaluated at the point $(z,V)$ of either naming. The cells are a function of $r$ and the plan. The challenger gets the approvals, proves at $h$ with uniform link salts and uniform randomness, and returns the version with its proofs and the signatures in $X$.

**Proposition 7 (the choice is hidden).** The probabilities that the adversary outputs 1 for $\gamma=0$ and for $\gamma=1$ differ by at most $`2(\varepsilon_{prf}+\varepsilon_{wi}+\varepsilon_{salt})`$.

*Proof.* Fix $\gamma$. Replace $r$ by a uniform string ($`\varepsilon_{prf}`$). Then make every proof with the trapdoor in place of the witness ($`\varepsilon_{wi}`$). Now each link salt is used only in its link, so replace the links by uniform strings ($`\varepsilon_{salt}`$). In the last game the cells and $\sigma$ are a function of the plan and a uniform $r$. The statements are computed from these, the chain, $h$, $s$ and uniform links, and the signatures in $X$ are on a digest that contains no block tag. Nothing depends on $\gamma$. ∎

The same first step handles the derivation $r=G(z,\eta,V)$ of Lemma 4(c). If $\eta$ is hidden, uniform and 256 bits long, and $Q$ classical queries go to the random oracle $G$, the term $`\varepsilon_{prf}`$ gives way to $Q/2^{256}$, which accounts for a query at the point of the build. For $Q$ quantum queries, [Lemma K5](../quantum-proofs/quantum-oracle-kit.md#k5-a-quadratic-bound-for-static-keys) with one key gives $4Q^2/2^{256}+2^{-257}$, which is $2^{-126}$ at $Q=2^{64}$. For a host that derives its link salts and the prover's randomness from a secret, the bound picks up the error of that derivation.

The adversary may choose $z$, and may see other builds under $\eta$ whose inputs do not depend on $\gamma$. The condition on $(z,V)$ matters: if a host with a repeated $z$ has already shown the same plan built at one of the two blocks, the repeated nonces give the block away. The errors $`\varepsilon_{wi}`$ and $`\varepsilon_{salt}`$ cover all $m$ proofs and $m-1$ links, so each is at most 2,048 times its value for one. The same proof handles many challenges under one bit $\gamma$, each under the same condition on its two points, with the errors taken over all of them. The game excludes joint payments, which involve several builders.

Behavior can still show. A signer who takes more than 8 to 15 blocks has to use the older anchor. A payment that is later still must be built again, and a retry repeats nullifiers. The public expiry height that goes with transparent keys from another seed (Section 3) reveals $j$. A second release, or a long wait, tells the mempool that an account is slow. We ask of the cell design that no visible option divide its users. With slow accounts, or with keys from another seed, the construction falls short of that.

### Two sketches

The rules below are sketches, without proofs.

**Hosts of slow accounts.** The slow approvals name the block at $e$, computed from the build's anchor. The last, quick approval names a descendant of the build's block, at a height of at most $e+2P-16$. A quorum thus has at least $P-8$ blocks to sign, or about 21 hours, although in that time the fee may outgrow its cap. Entries live until $e+W_1$. A restored host waits $W_1$ blocks and looks back $2W_1$.

**Relays.** A relay takes one version of each sighash, until height $h+L$ or until a fork removes block $h$. The approval's second anchor, $h_0+8$, stops being one of the two newest after tip $h_0+33$, which comes before $h_0+L$ at both lives in the table. So relays see that anchor only in a late first release, or after the loss of block $h_0+8$. Later it is of use only to miners and provers, and a prover can keep the inputs tied up until $h_0+W_0$. There is no renewal. A payment that is late, or is evicted from the mempool, is built and approved again. Relays take a tied retry after $h+L$, and an untied one has to pass the test of Section 5.

## Related work

[Gaži, Kiayias and Russell](https://eprint.iacr.org/2018/248) put the hash of a recent block in each transaction, in the clear, so that it cannot be replayed on an attacker's private chain. They trace the idea to Larimer. [Dashjr](https://bips.dev/115/)'s BIP 115 proposes it for Bitcoin, with a safe retry as one motive. If a payment spends unconfirmed coins and a double spend voids them, the payment is issued again from other coins and names the block that holds the double spend, much as in case (ii) of our test. The [signed floor](../wallets/paying-once.md#the-signed-floor) on our page about paying a debt once is a hidden form of the same idea. [Solana](https://solana.com/docs/advanced/confirmation)'s transactions combine such a hash with a window of validity. [Stifter, Judmayer, Schindler and Weippl](https://eprint.iacr.org/2021/1182) point out the other side of this binding, which applies here too: a deep enough fork cancels the payment, at the payee's expense. In Vault, [Leung, Suhl, Gilad and Zeldovich](https://eprint.iacr.org/2018/269) make each transaction valid for a bounded window of blocks.

[Abadi, Ciampi, Kiayias and Zikas](https://eprint.iacr.org/2019/644) sign a recent beacon value, derived from the chain, so that a signature cannot be postdated. The block hash plays that part in Lemma 1(b). The short-lived signatures of [Arun, Bonneau and Clark](https://eprint.iacr.org/2022/190) expire in another sense, by becoming forgeable after a delay.

[Zhang et al.](https://eprint.iacr.org/2018/096) consider an enclave that has no trusted clock and no view of the chain. It signs a transaction that spends a fresh output under a relative lock time. That transaction is valid only on a chain that has held the output unspent for the delay, much as our retry is valid only above the block that it names. [Kaptchuk, Miers and Green](https://eprint.iacr.org/2017/201) rely on a ledger to supply state to a stateless device sitting behind a malicious host. [Arapinis, Gkaniatsou, Karakostas and Kiayias](https://eprint.iacr.org/2019/034) formally model a hardware wallet together with its host and its user. Threshold signers are threatened by clones, repeated randomness and restored disks too, though there what is lost is keys, not payments; [note 000001](../../../000001-threshold-ml-dsa/ideas/across/state.md) covers this.
