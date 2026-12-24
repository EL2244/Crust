# A pruned shielded ledger from hashes, signatures and proofs

[Tachyon](../../01-tachyon.md), the protocol proposed for Zcash, has an attractive workflow. Validators forget all but their recent history, and a signed payment can be proved again later, at a different fee, without going back to the signer. It relies on elliptic curves to show that a payment balances and that its owner approved it. Much of this workflow survives with only a hash function, an ordinary signature scheme and a proof system.

We split the inputs and outputs of a transaction into groups of four and publish one hash for each group, its *descriptor*. Proofs that open the descriptors do the jobs of value commitments, rerandomized keys and the binding signature. They also make the nonce of every note unique, although validators do not remember old nonces.

Given a witness for each accepted proof, we show that no value is created, that no note is spent twice and that only approved spends pass, unless the attacker has forged a signature or found a collision or a preimage of zero. The ledger's public coins are modeled as an ideal service. With ideal proofs and a random oracle, we also prove privacy up to an explicit leak, for transactions with one payer and public memos.

Other pages call this the *base ledger*. It is a simplified form of [the tower design](tower-specification.md), which stacks four fixed levels of proof. [The recursive pruned ledger](recursive-pruned-ledger.md) extends it to [the recursive design](recursive-design-specification.md), whose proofs anyone can merge. [The supplement](hash-signature-ledger-games.md) proves privacy for a fixed hash function and traces the steps from here to the tower design. Most of the parts are known, and Section 10 credits them.

## 1. Introduction

### A ring of sums

Each shielded input or output of a transaction is an *action*. We want to prove each group of four actions separately, but only the whole transaction balances. With curves, the validator can add up homomorphic commitments to the values. Hashes cannot be added, so we pass a running sum from one proof to the next, hidden inside the descriptors.

Take two groups, and ignore the fee. The first spends 7 more than it pays out, and the second pays out 7 more than it spends. The payer picks a random starting point, say 40, and hides 47 in the first descriptor and 40 in the second. Each group's proof opens its own descriptor and the previous one, where the group before the first is the last.

| Group | Sum in the previous descriptor | Inputs less outputs | Sum in its own descriptor |
|-|-|-|-|
| first | 40 | $+7$ | 47 |
| second | 47 | $-7$ | 40 |

The sum comes back to where it started, so the transaction balances. Had the second group paid out 8, it would have had to open its descriptor to 39, while the first group opened the same descriptor to 40. That would be a hash collision.

### One signature, inside a proof

A descriptor also hides the notes of its group and the keys that own the inputs. The payer signs once, on a digest that covers all the descriptors. For each group, a second proof shows that the hidden keys belong to an account that signed this digest. Neither the account's key nor the signature is published.

What the descriptor leaves out matters as much. It mentions no state of the chain, and it fixes only a cap on the fee. So when a payment is delayed, or needs a higher fee, only the proofs of balance have to be made again.

### Nonces that stay unique after they are forgotten

A spent note is marked by a *nullifier*, and a Zerocash validator keeps every nullifier forever. [Bowe and Miers](https://eprint.iacr.org/2025/2031) propose evolving nullifiers instead: a note has a different one in each *epoch*, a fixed run of blocks. Validators keep two epochs of them. For earlier epochs the burden moves to the spender, who proves that the note's nullifier is absent from each one since the note's birth ([Chapter 5](../../05-sets.md)).

Each action publishes two values. A spend publishes its nullifiers for this epoch and the next, and an output publishes the new note's commitment and a nonce. The two kinds of pair look alike.

Suppose that a payer could make the same note twice. The payee would see two payments, but the copies would share their nullifiers, so spending one would destroy the other. This is the Faerie Gold attack. The nonce prevents it if nonces never repeat, but a validator that forgets cannot check this by looking.

So we derive each new note's nonce from a blinded hash of an input that the transaction uses up. That hash travels around the ring with the running sum, and so reaches groups that have no input of their own. Now two transactions can make the same nonce only by using the same input.

The argument looks circular. Nonces are unique because no input is spent twice. No input is spent twice because the spender's proof of absence reaches back to the note's birth, and a note has only one birth because nonces are unique. But a note is always born in an earlier block than the one that spends it, so a single induction along the chain proves both facts (Theorem 1).

### What we prove

An account's seed lives on a *device*, which displays a payment and signs it on the user's approval. An untrusted computer, the *host*, prepares payments and makes the proofs. Under the assumptions above, the following hold on any one chain.

- **Supply integrity.** The net deposits into the shielded pool equal the value of the unspent notes. No note is spent twice, no nonce is made twice and no transaction is mined twice (Theorem 1).
- **No interference.** A mined note's nullifier appears only when that note is spent. A transaction proved against the chain can have its nullifiers or outputs preempted only by one that uses one of its inputs (Theorem 2).
- **Spend authority.** While an account's seed is secret, its notes move only as its device displayed, with the fee within the signed cap (Theorem 3).
- **Pruning.** A validator's state for the shielded pool is bounded (Theorem 4).
- **One signature lasts.** Until a last epoch that the payer signs, a payment can be [proved again](../../goals.md#r7), and [its fee changed](../../goals.md#r8) within the cap, and it passes the shielded pool's checks. This needs complete proofs, correct signatures, the payment's secrets and an archive of the chain. The inputs must be mined, unused and not too old (Theorem 5).

Theorems 1 to 5 are proved in Lean (Section 9). They hold whoever produced the chain and its witnesses. Our bound on forgeries also covers a quantum attacker whose requests to the devices are classical, if the signature scheme and the key derivation are secure against one.

Privacy is the subject of Section 7. For a classical attacker, we simulate everything that it sees in our model from an explicit leak. The error is at most $QZ/2^{256}$, where $Z$ counts the honest parties' secrets and hashes and $Q$ counts all the hash answers and other values in play (Theorem 6). It follows that owners, inputs, payees and undisclosed values are hidden from observers who hold no honest keys or witnesses. Those observers include earlier payers, and *sync services*, which watch the chain for a wallet's nullifiers, as long as no payment shows one that they were given. The main conditions are that the payments compared have the same public shape and are accepted or refused alike, that no nullifier recurs elsewhere, and that inputs are at most 1,024 epochs old (Corollary 3). If payments use fresh randomness, and notes are disclosed at once or never, pseudorandomness and preimage resistance can replace the random oracle in that corollary (Theorem 7).

### The price

| Job | Tachyon | Here |
|-|-|-|
| Balance | value commitments and a binding signature | a ring of sums, inside proofs |
| Spend authority | one signature per action, under a rerandomized key | one signature per payer, inside proofs |
| Pruning | nullifiers change by epoch, and two epochs are kept | the same, with one of an action's two published values recorded |
| Older history | recursive proofs of absence, and a sync service | one Merkle path per epoch, up to a cap |
| Signing and proving | in either order | one proof at any time, and one after signing |

Moving the signature into a proof gives up [signing and proving in either order](../../goals.md#r6). Deriving nonces from inputs means that every transaction needs an input, shielded or public. Proving absence without recursion costs a spend one Merkle path per epoch of age, or 103 per year with 75-second blocks and 4,096-block epochs. We cap the paths at 4,096 per group, so a note more than about 40 years old cannot be spent until the cap rises.

Two further costs are less visible. Proving one payment in two different epochs shows which of its actions are spends, because only their published values change. And the device here does not check the memo that tells a payee about a new note, so a malicious host can leave an output that its owner cannot find.

In bytes, the transaction itself is small. With $n$ actions it takes $60+32\lceil n/4\rceil+64n$ bytes in the tower design's wire format (Section 17 of [its specification](tower-specification.md)), leaving out the memo, optional fields, the reference to the chain and the proofs. Two inputs and two outputs, with a third new note that returns the unused fee, take 348 bytes.

The proofs are the expensive part. A wallet using [the tower design's wallet prover](../../code/shared/wallet-proof/) uploads [145 kB](../../code/systems/tower-specification/blocks.out) of proofs per group, compared with [our estimate](../../code/shared/tachyon-sizes/) of 7.2 kB for a complete unmerged Tachyon payment with the same three new notes. The 145 kB rests on [our polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md), which gives these proofs 132 bits of soundness per round, where published bounds guarantee them 37 to 39, or 45 to 46 through Lemma 6 of [the page on folded openings](../short-proofs/folded-tower-openings.md).

The miner swaps the wallets' proofs for one block proof. Counting its part of that block proof, our payment puts fewer bytes on chain than Tachyon's when a block is full at 910 payments, and more when a block holds 75. The figures are in Section 17 of the specification.

## 2. Hashes, breaks and trees

A *word* is a string of 256 bits, ordered as an integer. For each *tag* $t$, the function $H_t$ maps lists of words to words. Tags include a ledger identifier, which fixes the signature scheme, the function that computes memos, and all the parameters of Section 3 except $K$. Numbers are encoded as words, and are natural unless we say otherwise. Nested lists carry their lengths, so arguments parse uniquely. Sums and comparisons are in the integers, except for the running sum $\sigma$.

We would like to reason as if the hash were injective, but collisions exist. We follow [Rogaway](https://eprint.iacr.org/2006/281) in giving an explicit reduction, which says where to find a collision whenever a claim fails.

A *call* is a tag with its arguments. A list of calls is *clean* if distinct calls have distinct values, even across tags, and no value is 0. We exclude 0 because it marks an empty place. On a clean list, a value fixes the tag and the arguments that produced it. The *finder* evaluates a list of calls and compares the values. A claim holds *up to a break* on a list if either it holds or the finder outputs a *break*, meaning a collision or a preimage of 0. If all the $H_t$ are one hash function applied to tagged strings, that is a collision or preimage for that function. Sections 5 and 6 use no other property of $H$.

Our Merkle trees have two layers, so that a path shows which block, or which epoch, a member belongs to. For a list $l$, the root $T_t^d(l)$ is 0 if $l$ is empty, and the first member of $l$ if $d=0$. Otherwise it is $H_t$ of two roots: $T_t^{d-1}$ of the first $2^{d-1}$ members, and $T_t^{d-1}$ of the rest. Fix depths $d,d'\ge 1$. The *forest root* of lists $`l_0,\ldots,l_{m-1}`$ is $T_t^{d'}$ of their roots $T_t^d(l_i)$.

A *path* consists of $d+d'$ pairs of a bit and a sibling. It *climbs* from a word by hashing it with each sibling in turn, where the bit 1 puts the sibling on the left. The last $d'$ bits, lowest first, spell the path's *index*.

**Lemma 1 (paths).**

- (a) Let a path of index $i$ climb from $x\ne 0$ to the forest root. If the calls that compute the climb and the root are clean, then $`i<m`$ and $x\in l_i$.
- (b) If $m\le 2^{d'}$ and $|l_i|\le 2^d$, then each member of $l_i$ has such a path.

*Proof.* (a) Suppose that $\delta$ steps climb from $x\ne 0$ to $T_t^{\delta}(l)$. The climb does not end at 0, so $l$ is not empty. If $\delta>0$, the last step and the top call of the root have the same value, hence the same arguments, and we descend to the half that the bit names. At $\delta=0$ we find that $x$ is the member whose position the bits spell. Apply this to the last $d'$ steps, which start from the value of a call and so not from 0, and then to the first $d$. (b) Take the true siblings. ∎

## 3. The ledger

### Parameters

| Symbol | Meaning | In the tower design |
|-|-|-|
| $C$ | positions for actions in a group | 4 |
| $M$ | the largest value of a note | below $2^{51}$ |
| $`n_{\mathrm{max}}`$ | the most actions in a transaction | 4,095 |
| $E$ | blocks in an epoch | 4,096 |
| $L$ | the *lag*, in blocks, which lets a closed epoch settle | 512 |
| $\nu$ | the most leaves that a block adds to the tree of notes | $2^{16}$ |
| $d'$ | the depth of a forest's upper layer | 32 |
| $K$ | the *age cap*: the most proofs of absence in a group | 4,096 |

The theorems hold for any parameters with

```math
C\ge 1,\qquad (n_{\mathrm{max}}+2)M<2^{64},\qquad L<E,\qquad \nu>n_{\mathrm{max}},\qquad E\nu<2^d.
```

The tower design's lower trees have depths of their own; here $d=29$ fits. With these values, a group can spend four notes that are each $K/C=1024$ epochs old, about ten years. [The recursive design](recursive-design-specification.md) has a lag of 511 and $K=16384$.

### Keys and notes

An *account* has a seed $\mathrm{sk}$, which stays on its device. The signature scheme derives a key pair from $`r=H_{\mathrm{key}}(\mathrm{sk},5)`$, and its public key is the word $\mathrm{avk}$. The host holds $\mathrm{avk}$ and the viewing secret $`\mathrm{vr}=H_{\mathrm{key}}(\mathrm{sk},4)`$. From these it derives, for *address* $k$, a blind $\beta$, a nullifier key $\mathrm{nk}$, a blinded account key $\mathrm{ak}$ and the word $\mathrm{pk}$ that payers are given:

```math
\beta=H_{\mathrm{key}}(\mathrm{vr},1,k),\qquad \mathrm{nk}=H_{\mathrm{key}}(\mathrm{vr},2,k),\qquad \mathrm{ak}=H_{\mathrm{ak}}(\mathrm{avk},\beta),\qquad \mathrm{pk}=H_{\mathrm{pk}}(\mathrm{ak},H_{\mathrm{nk}}(\mathrm{nk})).
```

A *note* $N=(\mathrm{pk},v,\psi,\mathrm{rcm})$ has an owner, a value, a *nonce* $\psi$ and a blind $\mathrm{rcm}$. Its commitment $\mathrm{cm}$ is computed in two steps, of which the first hides the owner:

```math
\kappa=H_{\mathrm{own}}(\mathrm{rcm},\mathrm{pk}),\qquad \mathrm{cm}=H_{\mathrm{cm}}(\kappa,\psi,v).
```

A *full note* adds keys $(\mathrm{ak},\mathrm{nk})$ that give $\mathrm{pk}$. It has a key $\mathrm{mk}$ of its own, and from that a nullifier for each epoch $f$:

```math
\mathrm{mk}=H_{\mathrm{mk}}(\mathrm{nk},\mathrm{ak},\mathrm{rcm},\psi),\qquad \mathrm{nf}_f=H_{\mathrm{nf}}(\mathrm{mk},f).
```

It is a note *of* the account $\mathrm{avk}$ if it comes with a $\beta$ such that $`\mathrm{ak}=H_{\mathrm{ak}}(\mathrm{avk},\beta)`$.

### Groups and descriptors

An action is of one of two *kinds*: a *spend* of a note, or an *output*. Its randomizer $\alpha$ commits to the kind and the note under a blind $\theta$. It is $`H_{\mathrm{sp}}(\theta,\mathrm{cm})`$ for a spend and $`H_{\mathrm{out}}(\theta,\mathrm{cm})`$ for an output.

The $n$ actions of a transaction form its *bundle*, and fill $c=\lceil n/C\rceil$ groups in order. Group $j$ publishes the descriptor

```math
A_j=H_{\mathrm{cell}}(\mathrm{rk},\mathrm{rest}).
```

The first half holds the keys, one for each position, under a blind $\gamma$. The second half holds everything else:

```math
\mathrm{rk}=H_{\mathrm{rk}}(\gamma,\mathrm{ak}_1,\ldots,\mathrm{ak}_C),\qquad \mathrm{rest}=H_{\mathrm{link}}(B,\rho,\sigma,o,\bar{e}),\qquad B=H_{\mathrm{acts}}(\alpha_1,\ldots,\alpha_C,\alpha_{*}).
```

Here $\sigma\in\mathbb{Z}/2^{64}$ is the running sum, and $\rho$ is the source of the group's nonces. The bit $o$, for *owed*, says that $\rho$ has yet to be tied to an input. The number $\bar{e}$ is the last epoch for which the group may be proved. An unused position $p$ has $\alpha_p=0$.

The extra entry $`\alpha_{*}`$ lets the fee change after signing. The payer sets aside an amount $w$, out of which a fee of at most $\mathrm{cap}$ is paid. What remains becomes one more note, the *change*, for the hidden owner $`\kappa_{*}`$. The last group has $`\alpha_{*}=H_{\mathrm{fee}}(\kappa_{*},w,\mathrm{cap})`$, and the others have $`\alpha_{*}=0`$.

The *opening* of $A_j$ is $(\mathrm{rk},B,\rho,\sigma,o,\bar{e})$. Indices $j\pm 1$ are read modulo $c$, so the groups form a *ring*, and a lone group is its own predecessor. No descriptor hashes its neighbor, so there is nothing circular to compute.

### Transactions and their versions

What the payer signs is the digest $\mathrm{tx}$, which is $`H_{\mathrm{tx}}`$ of the *effecting data*

```math
(n,\mathrm{vb},\mathrm{id},\mathrm{ext},\mathrm{memo},A_0,\ldots,A_{c-1}).
```

The integer $\mathrm{vb}$ is the value that leaves for the *transparent pool*, Zcash's public coins. It is negative for a deposit. The word $\mathrm{id}$ names a transparent input, or is 0 if there is none, and we put $`u=H_{\mathrm{pub}}(\mathrm{id})`$. The ledger treats $\mathrm{ext}$, the instructions for the transparent pool, and $\mathrm{memo}$ as opaque.

A *version* is one proved instance of a transaction. It adds unsigned data: the length $\ell$ of the chain against which it is proved, an epoch $e$, a pair of words $`(\mathrm{tg}_0,\mathrm{tg}_1)`$ for each action, the $\mathrm{fee}$, and the commitment $`\mathrm{cm}_{*}`$ of the change. We say that an action *shows* the words of its pair, which Tachyon calls tachygrams. The word $`\mathrm{tg}_0`$ is *dated* $e$, and $`\mathrm{tg}_1`$ is dated $e+1$. A spend will show its nullifiers for these two epochs, so that the version can be mined in either.

### The chain and its anchors

A chain starts empty. Block $h=0,1,\ldots$ is a list of versions, and lies in epoch $\lfloor h/E\rfloor$. A spender needs to prove two things about the chain: that a commitment is present, and that nullifiers are absent. There is one forest for each.

For presence, the *leaves* of a block are, version by version, each $`\mathrm{tg}_0`$ and then $`\mathrm{cm}_{*}`$. The word $`\mathrm{rt}_{\ell}`$ is the forest root, under the tag $\mathrm{nd}$, of the leaves of blocks $0,\ldots,\ell-1$.

For absence, let $F_f$ be the set of words that validators record under the date $f$, by rule N4 below. A word is absent from a sorted set if it falls between two neighbors. So the *gaps* of $`F_f=\{q_1<\ldots<q_m\}`$ are the pairs $(0,q_1),(q_1,q_2),\ldots,(q_m,0)$, or just $(0,0)$ if the set is empty. The *epoch tree* of $F_f$ is the tree over the list that holds $`H_{\mathrm{gap}}`$ of each gap. The word $`\mathrm{hist}_e`$ is the forest root, under the tag $\mathrm{hn}$, of these lists for $`F_0,\ldots,F_{e-1}`$.

A *read* of a word $q$ at $f$ is a proof of absence. It consists of a pair $(q^{-},q^{+})$ with $`q^{-}<q`$, and with $`q<q^{+}`$ unless $q^{+}=0$, and a path of index $f$ from $`H_{\mathrm{gap}}(q^{-},q^{+})`$ to $\mathrm{hist}$.

The *anchor* of the first $\ell$ blocks commits to both forests:

```math
\mathrm{an}_{\ell}=H_{\mathrm{an}}(\mathrm{ep}(\ell),\mathrm{rt}_{\ell},\mathrm{hist}_{\mathrm{ep}(\ell)}),\qquad\mathrm{ep}(\ell)=\lfloor\max(\ell-1-L,0)/E\rfloor.
```

So the anchor's epoch $\mathrm{ep}(\ell)$ runs $L$ blocks behind the chain. Only blocks of epoch $f$ record words in $F_f$, and $\ell\ge\mathrm{ep}(\ell)E$, so the sets that an anchor covers are final.

### The value statement

Each group has two statements to prove. The *value statement* $V_j$ says that the descriptor matches the published pairs, that the spent notes exist and were not spent in an earlier epoch, and that the group takes its step around the ring.

The instance holds a word $\mathrm{an}$, which validators set to $`\mathrm{an}_{\ell}`$. It also holds $e$, $\mathrm{id}$, the descriptors $`A_{j-1}`$ and $A_j$, the group's pairs, and whether the group is first and whether it is last. The first group's instance adds $\mathrm{vb}$, and the last group's adds $\mathrm{fee}$ and $`\mathrm{cm}_{*}`$.

Position $p$ is *used* exactly if the group has a $p$-th pair. The witness holds:

- the roots $\mathrm{rt}$ and $\mathrm{hist}$, and an opening $(\mathrm{rk}',B',\rho',\sigma',o',\bar{e}')$ for the previous descriptor;
- words $`\gamma,\rho,\tau,g,\mathrm{ak}_1,\ldots,\mathrm{ak}_C`$, the number $\bar{e}$, two bits *new* and *clear*, and in the last group $`(\kappa_{*},w,\mathrm{cap})`$;
- for each used position, its kind, $v$ and $\theta$;
- for a spend at position $p$, the words $\mathrm{nk},\psi,\mathrm{rcm}$, which with $`\mathrm{ak}_p`$ and $v$ make a full note, and also a path and reads;
- for an output, $\kappa$ and a blind $s$. The output's nonce is $`\psi=H_{\mathrm{pad}}(\rho,s)`$, which we call its *pad*.

The group's running sum $\sigma$ is $\sigma'$ plus the values spent, less the values output, less $\mathrm{vb}$ if the group is first, and less $w$ if it is last.

The two bits manage $\rho$. A group that is *new* starts a $\rho$, and any other group inherits one. A group that *clears* shows that its $\rho$ is the hash of an input $g$ under a blind $\tau$. From the time a $\rho$ is started until it is cleared, that proof is owed:

```math
o=(\mathrm{new}\vee o')\wedge\neg\mathrm{clear}.
```

For example, let there be three groups, with the only input in the middle one. Group 0 starts $\rho$ and passes it on with $o=1$. Group 1 clears it, and passes it on with $o=0$. Group 2 inherits it, and hands $o=0$ back to group 0, which would have accepted nothing else.

The statement is that the following rules hold.

- **V1.** $`\mathrm{an}=H_{\mathrm{an}}(e,\mathrm{rt},\mathrm{hist})`$.
- **V2.** The primed opening gives $`A_{j-1}`$.
- **V3.** The opening computed from the witness gives $A_j$.
- **V4.** (a) The first group is new. (b) A new group has $o'=0$. (c) A group that is not new has $\rho=\rho'$. (d) A group that clears has $`\rho=H_{\mathrm{rho}}(\tau,g)`$, where $g$ is the $\mathrm{cm}$ of a spend of this group or, if $\mathrm{id}\ne 0$, the word $u$.
- **V5.** Every $v\le M$, and $e\le\bar{e}$. In the last group, $\mathrm{fee}\le\mathrm{cap}\le w\le M$ and $`\mathrm{cm}_{*}=H_{\mathrm{cm}}(\kappa_{*},A_j,w-\mathrm{fee})`$. So the nonce of the change is the last descriptor.
- **V6.** The pair of a spend is $`(\mathrm{nf}_e,\mathrm{nf}_{e+1})`$. The pair of an output is $(\mathrm{cm},\psi)$.
- **V7.** The path of a spend climbs from $\mathrm{cm}$ to $\mathrm{rt}$. Its index $i$ gives the *birth epoch* $b=\lfloor i/E\rfloor$.
- **V8.** A spend has a read of $`\mathrm{nf}_f`$ at $f$ for each $`b\le f<e`$. A group has at most $K$ reads.

Validators treat the pairs of spends and outputs alike, which hides the kinds. As a result, some leaves are nullifiers, and some recorded words are commitments or pads.

### The signature statement

The *signature statement* $S_j$ says that all the keys in a group belong to one account, and that this account signed the transaction. A transaction can have several payers, so a signature names the *range* $[\mathrm{lo},\mathrm{hi})$ of groups that it approves.

The instance is $(A_j,j,\mathrm{tx})$, and the witness is $(\mathrm{avk},\gamma,\mathrm{rest},\beta_1,\ldots,\beta_C,\mathrm{lo},\mathrm{hi},\mathrm{sig})$.

- **S1.** $`A_j=H_{\mathrm{cell}}(H_{\mathrm{rk}}(\gamma,H_{\mathrm{ak}}(\mathrm{avk},\beta_1),\ldots,H_{\mathrm{ak}}(\mathrm{avk},\beta_C)),\mathrm{rest})`$.
- **S2.** $`\mathrm{lo}\le j<\mathrm{hi}`$.
- **S3.** $\mathrm{sig}$ verifies under $\mathrm{avk}$ on $`\mathrm{msg}=H_{\mathrm{msg}}(\mathrm{tx},\mathrm{lo},\mathrm{hi})`$.

The two statements meet only in the descriptor. Since $V_j$ does not mention $\mathrm{tx}$, it can be proved before signing. Since $S_j$ mentions no anchor, epoch or fee, one proof of it serves every version.

### The validator

Block $h$, of epoch $y$, is *accepted* if $`h+1<2^{d'}`$, it has at most $\nu$ leaves, and its versions pass the following rules in order.

- **N1.** $`1\le n\le n_{\mathrm{max}}`$, there are $n$ pairs and $\lceil n/C\rceil$ descriptors, and $|\mathrm{vb}|\le M$.
- **N2.** $\ell\le h$ and $y-1\le e\le\mathrm{ep}(\ell)$. So $`y\in\{e,e+1\}`$.
- **N3.** The $2n$ words of the pairs and $`\mathrm{cm}_{*}`$ are distinct.
- **N4.** Action by action, $`\mathrm{tg}_0\notin F_e`$ and $`\mathrm{tg}_1\notin F_{e+1}`$. The action's word dated $y$ is then recorded in $F_y$.
- **N5.** Every group has accepted proofs of $V_j$ and $S_j$.
- **N6.** The transparent pool accepts $(\mathrm{tx},\mathrm{id},\mathrm{ext},\mathrm{vb},\mathrm{fee})$. It never accepts a nonzero $\mathrm{id}$ twice on a chain.

The shielded pool's balance, or *pool balance*, is $-\sum(\mathrm{vb}+\mathrm{fee})$ over the versions on the chain.

The transparent pool is an ideal functionality. Our theorems use only its promise not to repeat an $\mathrm{id}$, but it has three more duties. It allows $`\mathrm{vb}<0`$ only when the deposit is funded and $\mathrm{id}\ne 0$. It pays out as $\mathrm{ext}$ says. And it takes an input $\mathrm{id}$ only when that input's owner has approved $\mathrm{tx}$.

### The device

The device never sees the chain and keeps no state. It is a function of $\mathrm{sk}$ and a request, from which it recomputes the descriptors that it is asked to approve.

A request holds the effecting data and a range with $`\mathrm{lo}<\mathrm{hi}\le c`$. For each group of the range, it holds at most $C$ actions (each a kind, a note and $\theta$), words $\beta_1,\ldots,\beta_C,\zeta,\rho$, and numbers $\sigma,o,\bar{e}$. A group may also come with a *fee note* $`(\mathrm{pk}_{*},\mathrm{rcm}_{*},w,\mathrm{cap})`$, which describes the change, with $`\kappa_{*}=H_{\mathrm{own}}(\mathrm{rcm}_{*},\mathrm{pk}_{*})`$.

The *net* of some groups is an integer: their inputs less their outputs, less $w$ if the last group is among them. The device computes the net of its range, taking $w$ from the fee note of group $\mathrm{hi}-1$ if there is one. It refuses unless both of these hold.

- **D1.** The request gives each $A_j$ of the range, with $`\mathrm{ak}_p=H_{\mathrm{ak}}(\mathrm{avk},\beta_p)`$ and $`\gamma=H_{\mathrm{rng}}(\zeta,\mathrm{lo},\mathrm{hi})`$.
- **D2.** $\mathrm{net}\le\mathrm{vb}$ if group $\mathrm{hi}-1$ has a fee note, and $\mathrm{net}\le 0$ if it has none. In addition, $\mathrm{net}\le\mathrm{vb}$ whenever $\mathrm{id}\ne 0$.

Without D2, a host could show the device an input of 10 and an output of 3, and collect the other 7 in a group that the device never sees. The rule has a price for joint transactions: a payer cannot fund outputs outside their own range, and a transaction with a deposit has only one payer.

The device displays the effecting data, the range, the actions, the fee note and the least $\bar{e}$. On approval it signs $\mathrm{msg}$. We call such an approved request a *run*.

### The host

The host has three functions. Each depends only on its arguments, the account's keys and a chain, so the host keeps no state either.

$\mathsf{Accept}(k,N)$ decides whether a note counts as money received at address $k$. It checks that $\mathrm{pk}$ is that address, that $\mathrm{cm}$ is a leaf, and that no version on the chain has an action with $`\mathrm{tg}_0=\mathrm{nf}_e`$, for that version's own $e$. If so, it *credits* the note. More generally, we call any full note *credited* if it passes the last two tests.

$\mathsf{Plan}(\mathrm{req},z)$ lays out a payment for one payer. It takes a fresh word $z$ and a request, which holds inputs $(k,N)$, payees $(\mathrm{pk},v)$, the triple $`(\mathrm{pk}_{*},w,\mathrm{cap})`$, the fields $\mathrm{vb},\mathrm{id},\mathrm{ext},\bar{e}$, and a text. It refuses unless:

- N1 and the ranges of V5 hold;
- the inputs have distinct $\mathrm{cm}$, and each has the $\mathrm{pk}$ of its address;
- the inputs less the outputs less $w$ equal $\mathrm{vb}$;
- there is an input, or $\mathrm{id}\ne 0$.

Its randomness consists of the *seeded words* $`H_{\mathrm{co}}(\mathrm{hk},z,\mathrm{req},i)`$, where $`\mathrm{hk}=H_{\mathrm{key}}(\mathrm{vr},3)`$ and each index $i$ has a fixed role. Each action gets an *order word*, and sorting these shuffles the actions. Another seeded word gives the *mask* $`\sigma_{c-1}`$, the starting point of the running sum. Others give $\tau$, every $\theta$, $s$ and $\mathrm{rcm}$, a $\zeta$ for each group, and $\beta_p$ for each position $p$ that holds no spend.

Only group 0 is new. It clears with $u$ if $\mathrm{id}\ne 0$, and otherwise the group of the first spend clears with that spend's $\mathrm{cm}$. The other groups put $\tau=g=0$. The range is $[0,c)$, and $\mathrm{memo}$ is any function of the text, the notes and further seeded words. The resulting *plan* consists of these openings and the device's signature. It does not keep $z$, the order words or the word behind the mask.

$\mathsf{Prove}(P,\ell,\mathrm{fee})$ turns a plan $P$ into a version. It puts $e=\mathrm{ep}(\ell)$, and takes paths, and reads of absent words, from the first $\ell$ blocks. So it needs an *archive*, a copy of the blocks that validators may have forgotten. It refuses unless Accept credits every input and V1 to V8 hold.

### What the model leaves out

We do not model the transparent pool's own rules, expiry, upgrades, encodings, memo protocols, threshold accounts, aggregation or the proof system. Adding a rule that only refuses more transactions preserves Theorems 1 to 3. Three features of the full designs accept more, and so need an argument: upgrades, *mints* (notes created in the clear) and *lifts* (which move a proof to a later anchor). Section 9 takes these up.

## 4. Games

Only the devices and the validator are honest. The adversary plays all hosts, provers, payers and miners. It gets $\mathrm{avk}$ and $\mathrm{vr}$ for each of $U$ accounts, and so knows every $\beta,\mathrm{nk},\mathrm{ak}$ and $\mathrm{pk}$. It sends requests to the accounts' devices, which log each run and return the signature. It may also *corrupt* an account and get its $\mathrm{sk}$. An account is *uncorrupted* if this has not happened by the end of the game.

Proofs are ideal: we take the witness of every accepted proof as handed over. A version is *witnessed* if each of its statements comes with a witness. A chain is witnessed if it is accepted and each of its versions is witnessed at its own anchor $`\mathrm{an}_{\ell}`$. One witness is fixed for each statement of each version, at each place where the version occurs. With real proofs, an efficient extractor would have to supply these witnesses. Their mere existence would say nothing, since collisions exist too.

The witnesses tell us what a version does. It *spends* the full notes of its spends. It *makes* the triples $(\kappa,\psi,v)$ of its outputs, and also the change $`(\kappa_{*},A_{c-1},w-\mathrm{fee})`$. Its *grounds* are the inputs from which it may derive nonces: the commitments that it spends, and $u$ if $\mathrm{id}\ne 0$.

At the end the adversary outputs witnessed chains, witnessed versions that meet N1, and full notes. It can win in any of these ways.

| Game | The adversary wins if | Theorem |
|-|-|-|
| Balance | a version does not balance, or credited notes with distinct $\mathrm{cm}$ are worth more than the pool balance | 1 |
| One spend, replay | a chain spends one $\mathrm{cm}$ or $\mathrm{mk}$ twice, or holds one $\mathrm{tx}$ twice | 1 |
| Faerie Gold | two notes that are leaves of one chain share a nullifier | 2 |
| Burn | a chain shows a nullifier of a note that is one of its leaves, and does not spend the note | 2 |
| Preemption | a chain shows a word from the pairs of a version proved at one of its anchors, yet uses neither an input of that version nor its nonzero $\mathrm{id}$ | 2 |
| Spend authority | a note of an uncorrupted account is spent, and no run of the account on that $\mathrm{tx}$ truthfully lists the note as an input | 3 |
| Malleability | a nullifier of such a note is shown under a $\mathrm{tx}$ that no run of the account signed, or two versions with one $\mathrm{tx}$ differ by more than Theorem 3(f) allows | 3 |
| Freeze | the version built from a plan that is due (Section 6), or the version of Theorem 5(d), fails N1 to N5 in a block of its own | 5 |

The games for balance, one spend and spend authority are relatives of the balance game BAL of Zerocash ([Ben-Sasson et al.](https://eprint.iacr.org/2014/349)), and malleability corresponds to its game TR-NM. Faerie Gold is treated in the Zcash protocol specification. [Ruffing, Thyagarajan, Ronge and Schröder](https://eprint.iacr.org/2018/612) showed how an attacker could burn someone else's coins in Zerocoin. Preemption aims a similar attack at a transaction that is waiting to be mined. [Jivanyan and Feickert](https://eprint.iacr.org/2021/1173) point it out for Lelantus Spark, and suggest binding unique data into each coin. Freeze is a failure of completeness.

A win will give us one of two things. The first is a break on the list $\mathcal{D}$ of the calls that compute everything a claim mentions. These are the validator's calls on the chains and versions named, the calls that check V1 to V8, S1 and $\mathrm{msg}$ on their witnesses, and the calls that compute the notes, plans and runs named. A nullifier is always named together with its epoch. Appendix A spells the list out.

**Lemmas 2 to 6 assume that $\mathcal{D}$ is clean. Theorems 1, 2, 3 and 5 and their corollaries hold up to a break on $\mathcal{D}$.**

The second is a *forgery*: a witness whose $\mathrm{sig}$ verifies on that witness's $\mathrm{msg}$ under the key of an uncorrupted account, although no run of the account signed that $\mathrm{msg}$. By the theorems, every win gives a break or a forgery. For the freeze game this needs a correct signature scheme.

Let the seeds be independent and uniform, and let signing be a function of $r$ and the message. Then a forgery has probability at most

```math
U(\epsilon_1+\epsilon_2).
```

Here $\epsilon_1$ is the advantage in forging a signature on a new message under one key, given signatures on chosen messages, and $\epsilon_2$ is the advantage against $`H_{\mathrm{key}}(\mathrm{sk},\cdot)`$ as a pseudorandom function. The second term is there because the adversary holds $\mathrm{vr}$, which comes from the same seed as $r$. A public key longer than a word, such as ML-DSA's, is hashed to $\mathrm{avk}$ and carried in $\mathrm{sig}$, and $\epsilon_1$ then includes the advantage in finding a second key with that hash.

The bound sums two reductions for each account. They stop if that account is corrupted, so the bound also covers an account that is corrupted later, for the versions that come with their witnesses before then. They run the other accounts' devices themselves, so honest signing counts as their work.

The factor $U$ matters at scale. Take [the tower design's signer](../signing/stateless-hash-signer.md), with at most $2^{64}$ signatures for each account, and with each game of its Theorem A as hard as for a random function. The bound on $U\epsilon_1$ then reaches 1 at $2^{124.4}$ classical calls for one account, and at $2^{94.4}$ for $U=2^{30}$. The latter is vacuous past $2^{77}$ signatures in all, and its quantum form at once. Theorem B and Lemma 7(b) there take the hashes to be random functions and avoid the factor. For $2^{30}$ accounts that each sign $2^{64}$ times, their bound reaches 1 at $2^{126.99}$ classical evaluations or $2^{62.49}$ quantum queries.

Each claim below is about a single chain or about versions, so the adversary is free to build forks. [The recursive design's safety statements](recursive-safety-statements.md) restate the claims in a form that also covers that design.

## 5. Integrity

### What one version guarantees

On a clean list, every hash in the ledger is a binding commitment to its arguments.

**Lemma 2 (openings).**

- (a) $\mathrm{cm}$ fixes $(\kappa,\psi,v)$. Among full notes it also fixes $\mathrm{rcm}$, $\mathrm{pk}$ and $\mathrm{mk}$, since $\mathrm{pk}$ fixes $(\mathrm{ak},\mathrm{nk})$.
- (b) $`\mathrm{nf}_f`$ fixes $f$ and $(\mathrm{nk},\mathrm{ak},\mathrm{rcm},\psi)$.
- (c) $A_j$ fixes its opening. Wherever they are computed, $\mathrm{rk}$ fixes $`(\gamma,\mathrm{ak}_1,\ldots,\mathrm{ak}_C)`$, $B$ fixes every $\alpha$, a nonzero $\alpha_p$ fixes its kind and $\mathrm{cm}$, and $`\alpha_{*}`$ fixes its arguments.
- (d) $\mathrm{tx}$ fixes the effecting data.

*Proof.* Values fix tags and arguments. Unfold the definitions. ∎

So two neighboring groups agree on what is in the descriptor between them, although they are proved separately. That is all the ring needs.

**Lemma 3 (ring).** Let a version meet N1 and have witnesses for all $V_j$.

- (a) Its inputs equal its outputs plus $(w-\mathrm{fee})+\mathrm{vb}+\mathrm{fee}$, as integers.
- (b) The word $\rho_j$ of every group $j$ is the value of a listed call $`H_{\mathrm{rho}}(\tau,g)`$ in which $g$ is a ground of the version.

*Proof.* By V2, V3 and Lemma 2(c), the primed opening in $V_j$ is the opening that $`V_{j-1}`$ computes.

(a) Add up the equations for $\sigma_j$ around the ring. The running sums cancel, so the inputs less the outputs less $w$ less $\mathrm{vb}$ come to 0 modulo $2^{64}$. By V5 and N1 this integer is at most $`(n+2)M<2^{64}`$ in absolute value, so it is 0.

(b) Call a group *good* if the claim holds for it. First, every group with $o_j=0$ is good, by induction upward from 0. Either such a group clears, and V4(d) applies, or it is not new and $`o_{j-1}=0`$. In the second case $j>0$ by V4(a), and $`\rho_j=\rho_{j-1}`$ by V4(c).

Next, every group is good, by induction downward from $c-1$. Group 0 is new, so $`o_{c-1}=0`$ by V4(b), and the last group is good. If $`j<c-1`$ and $o_j=1$, then group $j+1$ cannot be new, so $`\rho_j=\rho_{j+1}`$. ∎

**Lemma 4 (sharing).** Two versions as in Lemma 3 have a common ground if they make notes with the same $\psi$, or share a descriptor, or share $\mathrm{tx}$. They then spend the same $\mathrm{cm}$ or have the same nonzero $\mathrm{id}$.

*Proof.* The nonce of a made note is a pad or a descriptor, and equal nonces have the same tag. Equal pads have equal $\rho$, and so do equal descriptors. By Lemma 3(b), equal $\rho$ have equal $g$. Equal $\mathrm{tx}$ have equal $A_0$. Finally, the tags of $\mathrm{cm}$ and $u$ differ, and $u$ fixes $\mathrm{id}$. ∎

### One spend and one birth

**Lemma 5 (birth and absence).** Let a spend occur in a witness of a value statement at an anchor $`\mathrm{an}_{\ell}`$ of a witnessed chain. Then $e=\mathrm{ep}(\ell)$, and:

- (a) the index $i$ of the spend's path is below $\ell$, and a version in block $i$ makes the spend's $(\kappa,\psi,v)$;
- (b) $`\mathrm{nf}_f\notin F_f`$ for $`b\le f<e`$;
- (c) any note whose $\mathrm{cm}$ is a leaf of a witnessed chain, spent or not, is made on that chain.

*Proof.* V1 gives $e$, $`\mathrm{rt}=\mathrm{rt}_{\ell}`$ and $`\mathrm{hist}=\mathrm{hist}_e`$. By V5 and V6, a leaf is either a nullifier or the $\mathrm{cm}$ of a made note. A commitment cannot be a nullifier, since their tags differ, so Lemma 2(a) gives (c). Lemma 1 then gives (a).

For (b), Lemma 1 shows that the pair in each read is a gap of $F_f$. Recorded words are values of calls, so they are not 0, and $q^{+}=0$ only in the last gap. No member of $F_f$ lies strictly inside a gap. ∎

A second spend of a note meets one of two defenses. If it comes soon after the first, the validator still remembers the nullifier. If it comes later, the spender has to prove that nullifier absent. The next lemma shows that nothing falls between the two, so the only escape is to claim a later birth.

**Lemma 6 (window).** Let two spends on a witnessed chain have the same $\mathrm{mk}$, and let the first lie in a block of epoch $y$. Then the second has birth epoch $b'>y$.

*Proof.* The first spend has $`y\in\{e,e+1\}`$, so it records $`\mathrm{nf}_y`$ in $F_y$. Let the second be proved for epoch $e'$. Its block is not earlier, so $y\le e'+1$ by N2. If $y\ge e'$, it shows $`\mathrm{nf}_y`$ dated $y$, and N4 refuses it. So $`y<e'`$, and then $b'\le y$ would contradict Lemma 5(b). ∎

A later birth needs a second copy of the note. A second copy needs a repeated nonce, and by Lemma 4 that needs an input to have been used twice already. So there can be no first double spend.

**Theorem 1 (supply integrity, one spend, one nonce).** On a witnessed chain:

- (a) every version balances, as in Lemma 3(a);
- (b) every spent note was made in an earlier block, with the same value;
- (c) no $\mathrm{cm}$ and no $\mathrm{mk}$ is spent twice;
- (d) no $\psi$ and no $\mathrm{cm}$ is made twice;
- (e) no two versions share $\mathrm{tx}$ or a descriptor;
- (f) the pool balance equals the value of the made notes that are not spent, and it covers any set of credited notes with distinct $\mathrm{cm}$.

No witness of a signature statement is used.

*Proof.* Parts (a) and (b) are Lemmas 3 and 5. We prove by induction on $m$ that in the first $m$ versions on the chain, (i) the spends have distinct $\mathrm{cm}$, and (ii) the made notes have distinct $\psi$, and hence distinct $\mathrm{cm}$.

For (i), suppose that two spends have the same $\mathrm{cm}$, the first in a block of epoch $y$ and the second in version $m$. By Lemma 5(a), the path of each points to a block before its own in which the note is made. The versions in those blocks are among the first $m-1$, where (ii) holds. So both paths point to the same block $i$, which comes before the block of the first spend. The second spend therefore has birth epoch $b'=\lfloor i/E\rfloor\le y$. The two spends have the same $\mathrm{mk}$ by Lemma 2(a), and this contradicts Lemma 6.

For (ii), the pads inside version $m$ differ by N3, and a pad is not a descriptor. If version $m$ shared a nonce with an earlier version, Lemma 4 would give either a $\mathrm{cm}$ spent twice, against (i), or an $\mathrm{id}$ used twice, against N6.

This proves (d), and the same use of Lemma 4 gives (e). For (c), two spends with the same $\mathrm{mk}$ have the same $\psi$, so they spend the same made note and have the same $\mathrm{cm}$.

For (f), the spends map injectively to made notes of equal value, so summing (a) over the chain gives the equality. A credited note is made, with its value, by Lemma 5(c). It is also unspent, because a spend of its $\mathrm{cm}$ would have its $\mathrm{mk}$ and would show $`\mathrm{tg}_0=\mathrm{nf}_e`$. ∎

*Remark.* The pool balance covers the credited notes even without N3, N6, V4 or the induction. By Lemma 6, successive spends of one $\mathrm{cm}$ have rising birth epochs, $b'>y\ge b$. So they open leaves in different blocks, and the spends still map injectively to made notes, if we count each place where a note is made.

Unique nonces are therefore not what keeps the pool solvent. They protect the holder of a note, whose nullifiers nobody else should be able to use up.

**Theorem 2 (no Faerie Gold, burning or preemption).** Take a witnessed chain.

- (a) Two full notes whose $\mathrm{cm}$ are different leaves share no nullifier.
- (b) If the $\mathrm{cm}$ of a full note is a leaf, and an action on the chain shows one of the note's nullifiers, then that action spends this note.
- (c) Let a version $Y$ meet N1 and have witnesses for its value statements at an anchor of the chain. If a version on the chain shows a word of $Y$'s pairs, or makes a note with a $\psi$ that $Y$ makes, then it spends an input of $Y$ or has $Y$'s nonzero $\mathrm{id}$.

*Proof.* (a) Equal nullifiers give the same $\psi$, and so the same made note, by Lemma 5(c) and Theorem 1(d).

(b) By its tag, the word shown is a nullifier of a spend. The spent $\mathrm{cm}$ is a leaf, so (a) applies.

(c) Two equal words have the same tag. If they are nullifiers, then $Y$'s input is a leaf by Lemma 5(a), and (b) applies. If they are commitments or pads, then the two versions make the same $\psi$, and Lemma 4 applies. ∎

### What the device shows is what happens

The device and the prover compute the same descriptors from their own data, and the host that supplies the data may be lying to either. But a descriptor opens in only one way, so whatever the device displayed is what the prover proved.

**Theorem 3 (approval equals effects).** Let $Y$ be a version that meets N1 and is witnessed at some word $\mathrm{an}$, which need not be a true anchor. Let $\mathrm{tx}$ be its digest.

- (a) Take an uncorrupted account. Suppose that a spend in group $j$ shares $\mathrm{pk}$, $\mathrm{cm}$ or a nullifier with a note of the account, or that a run of the account computes $A_j$. Then, unless there is a forgery, the account signed $Y$'s effecting data with $j$ in the range.
- (b) Any run on $\mathrm{tx}$ displays the truth. Within its range it lists exactly $Y$'s actions, each with its kind, $\kappa$, $\psi$ and $v$, and the inputs are notes of the run's account. A group of the range has a fee note exactly if it is the last group.
- (c) If the range of such a run holds the last group, then $Y$'s change has the fee note's $`\kappa_{*}`$ and the value $w-\mathrm{fee}$, with $\mathrm{fee}\le\mathrm{cap}$. For the $\bar{e}$ of any group in a run's range, no accepted chain holds $Y$ at height $(\bar{e}+2)E$ or above. If the range is $[0,c)$, then $Y$ spends and makes nothing but what was displayed.
- (d) Any two runs on $\mathrm{tx}$ either have disjoint ranges, or have the same range and the same $\mathrm{avk}$. D2 holds of the true values.
- (e) Take one or more runs on $\mathrm{tx}$, and the groups that lie in none of their ranges. The net of these groups is at least 0 if $\mathrm{id}\ne 0$ or one of the runs holds the last group. Otherwise it is at least $\mathrm{vb}$.
- (f) Two such versions with the same $\mathrm{tx}$ agree in their effecting data, the $\mathrm{cm}$ that they spend, their outputs and the outputs' pairs, $`(\kappa_{*},w,\mathrm{cap})`$ and every $\bar{e}$. Only $\ell$, $e$, the nullifiers, $\mathrm{fee}$ and $`\mathrm{cm}_{*}`$ can differ.

*Proof.* (a) In each case, Lemma 2 shows that some $`\mathrm{ak}_p`$ under $A_j$ is $`H_{\mathrm{ak}}(\mathrm{avk},\beta)`$ for the account's $\mathrm{avk}$. S1 opens $A_j$ and $\mathrm{rk}$ in the same way, so the witness of $S_j$ names this $\mathrm{avk}$. By S3, if there is no forgery, a run of the account signed $\mathrm{msg}$, which fixes $\mathrm{tx}$, $\mathrm{lo}$ and $\mathrm{hi}$. Now use S2 and Lemma 2(d).

(b), (c) By D1 and V3, the device and the prover open each descriptor of the range in the same way, down to every $`\mathrm{ak}_p`$, $\alpha_p$, $\mathrm{cm}$, $`\alpha_{*}`$ and $\bar{e}$. On both sides, a zero marks an unused place. V5 gives the change, the cap and $e\le\bar{e}$. If an accepted block of epoch $y$ holds $Y$, then N2 gives $y\le e+1$, which bounds the height.

(d) If two ranges share a group, the runs have the same $\gamma$ there, which fixes the range, and the same $`\mathrm{ak}_1`$, which fixes $\mathrm{avk}$. The values are true by (b).

(e) Take one run for each range. By D2, those without the last group have net at most 0. In the first case some run also has net at most $\mathrm{vb}$, and we choose the one that holds the last group if there is one. So the ranges together have net at most $\mathrm{vb}$ in the first case, and at most 0 in the second. All the groups together have net $\mathrm{vb}$ by Lemma 3(a), and we subtract.

(f) Apply parts (d), (c) and (a) of Lemma 2 in turn. ∎

Part (e) is the purpose of D2. If the transparent pool allows $`\mathrm{vb}<0`$ only when $\mathrm{id}\ne 0$, then the groups that no device displayed take, in sum, none of the approved value. The proof does not use V1, V4, V7 or V8.

Together, the three theorems say that an owner's money stays where it is until the owner approves a payment, whatever payers, payees, provers and hosts do.

**Corollary 1 (the owner decides).** Take a witnessed chain without a forgery, and a note of an uncorrupted account whose $\mathrm{cm}$ is a leaf. The note stays credited until a version is mined whose $\mathrm{tx}$ the account's device signed, on a true display that lists the note as an input. That $\mathrm{tx}$ is mined only once. If all the inputs of a version $Y$ as in Theorem 2(c) are such notes, then a word of $Y$'s pairs is shown on the chain only by a version so approved for one of those inputs, or by one that uses $Y$'s nonzero $\mathrm{id}$.

*Proof.* Combine Theorems 2(b), 2(c), 3(a), 3(b) and 1(e). ∎

A host can still do harm by losing the plaintext of a note that it planned. The note is then on the chain, but its owner does not have what is needed to spend it.

The last corollary does the adversary's bookkeeping, in the style of Zerocash's balance game. Count every note that is not known to be an honest account's as the adversary's. Then what the adversary has withdrawn or spent on fees, net of its deposits, plus what it has paid to honest accounts, plus what it still has, is exactly what honest accounts have paid to it.

**Corollary 2 (the adversary's balance).** In the setting of Corollary 1, let every run of an uncorrupted account have the whole range $[0,c)$. Call a version *foreign* if there is no such run on its $\mathrm{tx}$. Fix any list of notes of uncorrupted accounts that includes all inputs of the versions that are not foreign, and call a made note *held* if it is on the list. Let

- $v_1$ be $\sum(\mathrm{vb}+\mathrm{fee})$ over the foreign versions;
- $v_2$ be the value of the held notes that foreign versions make;
- $v_3$ be the value of the unspent notes that are not held;
- $v_4$ be the value of the notes, not held, that the other versions make.

Then $v_1+v_2+v_3=v_4$. Every note counted in $v_4$ was on a device's display. A change note was displayed as its fee note, with $w$ and $\mathrm{cap}$ in place of its value.

*Proof.* By Theorem 3, the foreign versions spend exactly those spent notes that are not held. Sum Theorem 1(a) over the foreign versions, and use Theorem 1(b) to (d) to match each spent note with one made note. ∎

## 6. Pruning and liveness

Section 5 shows that nothing bad is accepted. It remains to show that the validator can forget the past, and that an honest payment gets through.

### What a validator keeps

The rules for the shielded pool are written in terms of the whole chain, but they look only at this epoch and the last. Everything older matters only through the two forests, which can be extended without being stored.

**Theorem 4 (pruning).** Let $H$ be any hash function. Take an accepted chain and a next block, of height $h$ and epoch $y$. Rules N1 to N5, and the next anchor if the block is accepted, can be computed from the block, $h$ and:

- the sets $`F_{y-1}`$ and $F_y$, which before the block hold at most $(2E-1)\nu$ words together;
- the anchors $`\mathrm{an}_{\ell}`$ with $\mathrm{ep}(\ell)\ge y-1$, of which there are at most $2E$;
- $O(d')$ words of the two forests.

*Proof.* N2 admits only these anchors, and they have $`(y-1)E\le\ell<(y+1)E`$. N4 then looks at the dates $y-1$ to $y+1$, and $`F_{y+1}`$ is still empty. The upper layer of a forest only grows at its end, so it can be updated from one word per level. The epoch tree of $`F_{y-1}`$ is first needed at block $yE+L$, which lies in epoch $y$, so the set is still there. ∎

With the parameters of Section 3, the two sets take at most 17.2 GB. At 100 payments per second, with four actions each and 75-second blocks, they peak at 7.9 GB. The archive from which provers read older sets then grows by 0.4 TB a year for those sets alone (Sections 2 and 8 of [the proof of absence over pruned epochs](../sets/pruned-epoch-nonspend.md)).

A validator that wants to undo recent blocks also keeps those blocks and the words of the forests that they replaced. While an undo could reach back into the previous epoch, it keeps $`F_{y-2}`$ and the anchors with $\mathrm{ep}(\ell)=y-2$ too.

### One signature lasts

A signed payment may wait a long time to be mined, while the adversary fills the chain. It can run out of time, or its inputs can be used elsewhere. The subtler danger is that someone without those inputs publishes one of its words first, so that N4 refuses it. Theorem 2 rules that out, which leaves only the conditions that one would expect.

Let $P$ be a plan, and put $e=\mathrm{ep}(\ell)$. We call $(P,\ell,\mathrm{fee})$ *due* on a chain of $h$ blocks if:

- the anchor is recent, with $`\ell\le h<(e+2)E`$;
- the signed limits are met, with $e\le\bar{e}$ and $\mathrm{fee}\le\mathrm{cap}$;
- the inputs are credited and are leaves of blocks below $\ell$, and $\mathrm{id}$ is 0 or unused;
- the age cap is met, with $\sum\max(e-b,0)\le K$ over the birth epochs $b$ of each group's spends.

**Theorem 5 (receive, spend, prove again, change the fee).** Take a witnessed chain of $h$ blocks with $`h+1<2^{d'}`$, a correct signature scheme and complete proofs.

- (a) Let a mined $\mathrm{tx}$ have a run that displays an output, or a fee note, for address $k$ of an account. Then Accept credits that note until a version spends it. The change is credited at the value $w-\mathrm{fee}$.
- (b) The device accepts every plan, and the $S_j$ and their witnesses do not depend on $(\ell,\mathrm{fee})$. If $(P,\ell,\mathrm{fee})$ is due, then Prove returns a version, and this version alone in block $h$ passes N1 to N5.
- (c) The same version passes N1 to N5 at any place in any witnessed chain with the same first $\ell$ blocks, at heights from $\ell$ to below $(e+2)E$, as long as its inputs stay credited and $\mathrm{id}$ is 0 or unused. There are at least $E-L$ such heights.
- (d) Let Accept credit $(k,N)$, and let the note's birth epoch $b$ have $\mathrm{ep}(h)\le b+K$. From $\mathrm{sk}$, the chain and $(k,N)$ alone, one can build a version with $\mathrm{id}=\mathrm{vb}=0$ that spends the note and, alone in block $h$, passes N1 to N5.

*Proof.* (a) By Theorem 3(b) and (c), the note's $\mathrm{cm}$ is a leaf. By Theorem 2(b), only a spend of the note shows one of its nullifiers.

(b) D1 holds by construction, and D2 because $\mathrm{net}=\mathrm{vb}$. V1 to V6 and S1 to S3 also hold by construction, where the running sum returns to the mask because the request balances. Paths exist by Lemma 1(b).

For the reads, recall from the proof of Theorem 1(f) that credited notes are not spent. So by Theorem 2(b) no nullifier of an input is shown, and $`\mathrm{nf}_f\notin F_f`$. Since $`\mathrm{nf}_f\ne 0`$, it lies in a gap. An epoch has at most $`E\nu<2^d`$ gaps, so that gap has a path.

For N3, words with different tags differ. Nullifiers differ by Theorem 2(a) and Lemma 2(b), pads differ because their seeded words do, and commitments differ because their nonces do. Finally, N4 could fail only on a word that was shown earlier. This version did not show it, by N3, and neither did another, by Theorem 2(c).

(c) Only N2 and N4 depend on later blocks, and a prefix of an accepted block is accepted, so the same argument applies at any place. The count follows from $\ell\le(e+1)E+L$.

(d) A credited note is made, so $v\le M$. Plan one spend with $w=v$ and $\bar{e}=\mathrm{ep}(h)$, and take $\ell=h$. Then $`h\le(e+1)E+L<(e+2)E`$, so (b) applies. ∎

With the parameters of Section 3, a version thus lasts at least 3,584 blocks from its anchor, or about three days. After that the host can make another, whenever the plan is due. Whether the transparent pool (N6) and a miner will take it lies outside the model.

Part (d) is what recovery from a seed needs, together with an archive and a memo protocol that finds $(k,N)$ from the seed and the chain. Its condition on age is real: a note more than $K+1$ epochs old is still credited, but cannot be spent until $K$ rises.

## 7. Privacy

Many parties see a payment, and they see different things. The payee is told a note, and a sync service is given some nullifiers. A hired prover gets a witness, and a thief may get the seed years later. We would like one theorem that covers them all.

The idea is to treat hashes as symbols. Take a commitment $`\mathrm{cm}=H_{\mathrm{cm}}(H_{\mathrm{own}}(\mathrm{rcm},\mathrm{pk}),\psi,v)`$. If $H$ is a random oracle, then to someone who can guess neither $\mathrm{rcm}$ nor the inner hash, this is just a random word. They can tell only whether they have seen it before. So a simulator can show them a random word without knowing anything about the note. If the note is disclosed later, the simulator is told how the word was computed, and programs the oracle to agree.

The rest of the ledger is built in the same way. So apart from plain data and refusals, what leaks is which words repeat and which hashes the observer can recompute.

### The model

The hash $H$ is a random oracle, and the adversary is classical. Seeds and fresh words $z$ are independent and uniform. We ask of the signature scheme only that it be perfectly correct and use none of our tags. N6 reads only public data. The $\mathrm{memo}$ is the request's text itself, so notes are delivered out of band.

Proofs are replaced by a *proof box*. Anyone may hand it a statement and a witness. If the witness passes, the box records the statement, and it shows nothing but its records.

The adversary builds all the chains, and any chain that it names must be accepted. It drives the honest accounts $a$ by choosing *moves*.

| Move | What it shows the adversary |
|-|-|
| $\mathsf{Address}(a,k)$ | the address $\mathrm{pk}$ |
| $\mathsf{Open}(N)$ | the note $(\mathrm{pk},v,\psi,\mathrm{rcm})$ |
| $\mathsf{List}(a,k,N,f)$ | $f$ and $`\mathrm{nf}_f`$, as a sync service would see them |
| $\mathsf{Credit}(a,k,N)$ | whether Accept credits the note on a named chain |
| $\mathsf{Plan}(a,\mathrm{req})$ | only whether the request is refused; if not, the payment is planned and signed |
| $\mathsf{Release}(P,\ell,\mathrm{fee})$ | the result of Prove on a named chain: a refusal, or else $`\mathrm{an}_{\ell}`$ and the version, whose statements the box records |
| $\mathsf{Job}(P,j)$ | the instance and witness of $V_j$, less what depends on the chain, $\ell$ and $\mathrm{fee}$ |
| $\mathsf{JobS}(P,j)$ | the instance and witness of $S_j$, and even the word $r$ behind $\mathrm{avk}$ and $\mathrm{sig}$, which a real prover does not get |
| $\mathsf{Corrupt}(a)$ | $\mathrm{sk}$, and so all the account's keys |
| $\mathsf{Steal}(P)$ | a whole plan, of an account that is already corrupted |

A *job* is a Job or a JobS, and a *verdict* is the yes or no of Credit, Plan or Release. The adversary names a payee by an honest address or by a word. It names a note by writing it out, or by its role in a plan, such as "the output to the second payee", and never by its place after the shuffle.

A plan's $z$ is fresh or repeats an earlier fresh one, and is never shown. For an account that is never corrupted, the adversary may even choose $z$.

Honest code keeps no state and the adversary picks every argument, so a clone, a restore or a rollback is just a choice of moves. A replayed or chosen $z$ either repeats a plan or gives independent seeded words.

### The leak and the simulator

The machine $\mathsf{Leak}$ runs the honest code on formal terms. A *node* is a seed, a fresh $z$, or $H_t$ applied to nodes, words and numbers. A $z$ that the adversary chose is a plain word, and then $\mathrm{hk}$ is the secret behind the plan's seeded words. We treat $\mathrm{avk}$ and $\mathrm{sig}$ as functions of the node $r$. As play goes on, a node is

- *open* if it is a hash and all the nodes among its arguments are known;
- *known* if it is open or has been shown, and *secret* otherwise.

A *handle* is a node that has been shown but is not open. In our example, $\mathrm{cm}$ becomes a handle when the payment is released. When the note is disclosed, the inner hash opens, and then so does $\mathrm{cm}$.

The adversary may copy known values into its chains and moves. So Leak looks up the values of known nodes in the simulator's tables, which tells the simulator nothing. It substitutes them into its terms, and identifies terms that become equal. When the honest code tests for equality, Leak compares known nodes by value, and declares a secret node unequal to anything but itself. For each plan it draws a uniform order and mask.

At each move, Leak outputs the type of the move and the numbers, plain words and verdicts that are shown. For each node that is shown, it outputs "new", or the place where it was shown before, or a *recipe*, which computes the node from numbers and from words shown or written in moves. It also outputs a recipe for each handle that opens.

The simulator $\mathsf{Sim}$ sees these outputs and the adversary's queries to $H$ and the box, but not the moves. It gives each new node a uniform word, and evaluates recipes. When a handle opens, it programs $H$ at that point to return the handle's word. It samples other points lazily, runs the box, and records released statements.

**Theorem 6 (simulation from the leak).** Let $Z$ bound the number of nodes. Let $Q$ bound the number of points at which $H$ is answered, plus the number of distinct words that the adversary writes (in queries, witnesses, chains and moves) or that are arguments or values of nodes, with 0 counted among them. Then the adversary distinguishes the real game from Sim with Leak with advantage at most $QZ/2^{256}$.

*Proof.* In the simulated game, draw a uniform value for each node that is not open when it is made. Use this value when the node is shown, or as the lazy sample at its point if it opens without being shown. Derive orders, masks and key pairs from these values. Call $r$, the order words and the word behind a mask *decoded*, and all other nodes *opaque*. No hash takes a decoded node itself as an argument.

Let $\mathsf{Bad}$ be the event that a drawn value equals another drawn value or a fresh answer of $H$, or that the value drawn for an opaque node equals 0 or a plain word that was written, or put in a node, before the opaque node was known.

Every hash node that is not open has a secret opaque argument, which we call its *guard*. Only $`\mathrm{ak}=H_{\mathrm{ak}}(\mathrm{avk},\beta)`$ needs care, since $\mathrm{avk}$ is a function of $r$. But $\beta$ becomes known only when $r$ is, so $\beta$ is a guard.

Sample $H$ lazily in the real game too, so that a node at a new point gets a uniform value. The two games can then part in four ways, and each implies Bad.

1. The adversary queries the point of a node before it opens, or the box does so on a witness of the adversary's. The query then contains the value of the guard. (On an honest witness, the box only repeats the honest code's calls.)
2. Two different nodes have the same point. Where their terms differ, one of them has a secret node, and yet the values agree. (Two different $\mathrm{ak}$ differ in $\beta$.)
3. A test that Leak answers with "unequal" holds on the values.
4. Two order words tie.

This covers the verdicts, which are functions of numbers and of such tests. For Plan and Accept that is immediate. In Prove, V1 to V6 hold by construction if $e\le\bar{e}$ and $\mathrm{fee}\le\mathrm{cap}$. It finds a path exactly if $\mathrm{cm}$ is a leaf, and a read exactly if $`\mathrm{nf}_f\notin F_f\cup\{0\}`$. Paths and reads repeat the validator's calls, and go only to the box, which accepts. The signature too goes only to the box, until $r$ and $\mathrm{msg}$ are known.

Finally, nothing in the simulated game depends on the value of an opaque node while it is secret. So each combination of a word and a node causes Bad with probability at most $2^{-256}$. ∎

For example, $Z=2^{40}$ and $Q=2^{128}$ give $2^{-88}$. Here $Z$ includes one nullifier for each note and each epoch in which it is tested. The proof uses neither unforgeability nor any of the integrity theorems.

### Reading the leak

Theorem 6 says that nothing escapes beyond Leak's output. That would be true of a badly designed ledger too, so we now have to see how little the output is.

**Proposition 1 (reading the leak).** Without Steal, the nodes of accounts and plans are shown and opened only as Appendix B lists. In particular, a descriptor or a pad opens only by a job, a commitment opens only when its $\kappa$ is known, and a nullifier opens only when $\mathrm{ak},\mathrm{nk},\mathrm{rcm}$ and $\psi$ are all known.

Two handles of the same sort are equal exactly if they have the same

- address, for the keys of an address;
- account, for $r$;
- plan, for $\rho$ and $\mathrm{tx}$;
- plan and role, for seeded words, for $\kappa$, and for an $`\mathrm{ak}_p`$ on a seeded $\beta_p$;
- plan and group, for descriptors, $\gamma$, $\mathrm{rk}$, $B$ and $\mathrm{rest}$;
- plan and output, for the words of an output's pair;
- plan and fee, for $`\mathrm{cm}_{*}`$;
- address, $\mathrm{rcm}$, $\psi$ and $f$, for nullifiers $`\mathrm{nf}_f`$ before Corrupt.

Jobs also show $\bar{e}$, owed bits and running sums. The first sum that is shown of a plan is uniform. Later ones differ from it, modulo $2^{64}$, by the net of the groups in between, less $\mathrm{vb}$ if the first group is among them.

*Proof.* Seeded words never open, because $z$ or $\mathrm{hk}$ stays secret. Nor does $\gamma$, because $\zeta$ is not shown. The second column of Appendix B follows from the moves. For the third, a node opens when its arguments are known, which their own rows decide; for $B$ we use that every group has at least one $\theta$. Descriptors, pads and $\mathrm{rcm}$ do not repeat across plans, since each contains a seeded word of its plan. ∎

It follows that someone who has only seen a payment can submit it as it is, but cannot move it to another anchor or fee, even after learning the seed.

**Lemma 7 (only a prover can prove again).** Suppose that Bad does not occur. A $V_j$ that the adversary proves has no handle among $`A_{j-1}`$, $A_j$, its pairs and $`\mathrm{cm}_{*}`$, and in an $S_j$ that it proves, $A_j$ is not a handle. If a plan $P$ has had no job and no Steal, then a version that passes N1 and N5 and has a descriptor of $P$ has the $\mathrm{tx}$, anchor, pairs, $\mathrm{fee}$ and $`\mathrm{cm}_{*}`$ of a release of $P$. This holds also after Corrupt.

*Proof.* In checking a witness, the box gets these words as answers of $H$, so they are not handles. The descriptors of $P$ are not open, so a recorded $V_j$ or $S_j$ on one of them was released, and then $`A_{j-1}`$ is a descriptor of $P$ too. Go around the ring, and take the release that gave the last group's value statement. It has the version's anchor, $e$, $\mathrm{fee}$ and $`\mathrm{cm}_{*}`$, and the pairs of a plan depend only on $e$. The released $S_j$ give it the $\mathrm{tx}$ of $P$. ∎

### Indistinguishability

Now let the adversary propose two histories and try to tell which one is being played. It sends *paired moves*, one for each of two *sides*, both of the same type among Address, Open, List, Credit, Plan and Release. No plan may be repeated. The game runs one side.

A refusal on only one side would give the side away. So the game works out the verdicts of both, although the hashes of one side appear on no chain. To decide whether a chain contains a node that is not open, it looks at which releases the chain holds. Other tests take open nodes by value and the rest as terms, where a shown $\mathrm{pk}$, $\mathrm{rcm}$ or $\psi$ stands for the word that the paired move showed.

**Corollary 3 (ledger indistinguishability).** Let the game stop unless the verdicts of the two sides agree and the following conditions hold.

- Paired plans agree in $n,\mathrm{vb},\mathrm{id},\mathrm{ext}$ and $\mathrm{memo}$.
- Paired releases name paired plans and the same chain, $\ell$ and $\mathrm{fee}$. Every input that is a leaf has $C(e-b)\le K$.
- Paired plans are released at two different epochs only if they have the same number of spends.
- Paired List moves have the same $f$. On neither side is a nullifier shown a second time, in the same version or later, except by the same action.
- Paired Open moves name outputs of paired plans, or their changes at one fee, with the same $v$.
- Each $\mathrm{pk}$ or $\mathrm{rcm}$ that a move shows is either new on both sides or the same word on both. A word that the adversary wrote is not new.

Then the adversary tells the sides apart with advantage at most $2QZ/2^{256}$, where $Q$ counts both sides and $Z$ is the sum of their bounds.

*Proof.* Suppose that Bad does not occur. By Lemma 7, a mined version either has the words of a release, or has no handle among its descriptors, pairs and $`\mathrm{cm}_{*}`$. So the game's verdicts are Leak's. They do not depend on the order of the actions, because no group can exceed the age cap.

By Proposition 1, the two sides give Sim the same numbers, repeats and recipes, except for the places of actions in their bundles. These have the same distribution. A disclosed output takes a uniform place among those still free for it. A release at a second epoch shows the places of the spends, which are a uniform set of free places, of the same size on both sides. So both real games equal a single game until Bad occurs. ∎

The two sides may differ in their accounts, inputs, the ages of those inputs, fee caps, and undisclosed values and payees. If a plan is released in only one epoch, they may also differ in how many of its actions are spends. The adversary may use forks, unmined versions, new proofs and new fees.

The game is a relative of [Tachyon's four privacy notions](../../goals.md#r13). Here we read these as Zerocash's ledger indistinguishability, the privacy of notes ($\mathrm{rcm}$ is hidden and $\psi$ is public), privacy with delivery out of band (against a payer who knows the plaintext), and unlinkability of spends for someone who knows the address and the nullifiers of other epochs. We have not proved a reduction to them. [A separate page](../zero-knowledge/privacy-game.md) plays a variant of Zerocash's game directly, for simplified wallets in ideal models, and lists the restrictions on the adversary that our designs then need.

### Without the random oracle

**Theorem 7**, stated and proved in [the supplement](hash-signature-ledger-games.md), gives indistinguishability in the game of Corollary 3 for a fixed hash function. It assumes that $H$ is preimage resistant, and pseudorandom when keyed by the secrets that the ledger puts into it. Every $z$ must be fresh, and each note must be disclosed right after it is planned or never.

Its reductions, like those of Section 4, run the adversary once and make only classical queries. So they also cover a quantum adversary whose moves are classical, if the assumptions hold against one and proofs are still ideal.

### Who learns what

Proposition 1 and the refusals of Section 3 give the following picture of the main leaks, provided that proofs hide their witnesses.

- **Anyone who sees versions** learns the effecting data, the fee, the pairs in order (and so every nonce), and the anchor with its height $\ell$. The count $n$ leaves out the change, and $n\le C$ means that there is only one account. All versions of a plan are linked, and versions for two epochs show which actions are spends. A word that repeats across plans marks a spend, and two plans that spend one note share a word if their epochs differ by at most 1.
- **Anyone who sees refusals** can learn that an input is spent or is missing from a fork, that a limit ($\mathrm{cap}$, $\bar{e}$ or $K$) has been passed, or that a request has no ground.
- **Someone who knows a note's plaintext** can find the pair that made it or, for a change note, its commitment at every fee. They learn none of its nullifiers.
- **The prover of a value statement** learns the whole group, even if it is wanted only for the outputs or the reads. That means the kinds, the values, the cap if the group is last, the inputs with their keys, births and nullifiers, the fields $\mathrm{id},\mathrm{vb},\bar{e}$ and $\rho$, and the place of the ground. If it proves several groups, it learns the net of those in between.
- **The prover of a signature statement** learns $j$, $c$ and $\mathrm{tx}$, and recognizes an account or an address that it has seen before. The host also has the plan, and can link all of the account's addresses.
- **A sync service** learns the listed nullifiers and their epochs, and so recognizes any action that shows one. It cannot prove absence on the wallet's behalf, since that needs the note's keys. We take the wallet's own reads of the archive to be unseen.

## 8. Tests on a model

The proofs show that the rules are enough. To see whether they are all needed, we wrote [an executable model](../../code/systems/hash-signature-ledger/) of Section 3, with toy sizes and ideal signatures and proofs, in which each of 97 checks and hash inputs can be switched off. None of our [93 scripted attacks](../../code/systems/hash-signature-ledger/attacks.out) wins against the full model, and each wins when one or two of the switches are off. Without V4(b), for example, a payer can leave $\rho$ owed all the way around the ring, and so make two notes with the same nonce. The 93 do not include the plays that the rules allow, which Section 11 describes.

For 91 of the switches, turning off that one alone lets an attack win. Three more are needed for Proposition 1: $\mathrm{nk}$ and $\mathrm{rcm}$ as inputs of $\mathrm{mk}$, and the request as an input of the seeded words. That leaves three for which we found no attack. They are the age cap, which bounds the cost of a proof, and two aids to our proofs, the test $e\le\mathrm{ep}(\ell)$ in N2 and the epoch inside the anchor. Part 5 of [the supplement](hash-signature-ledger-games.md) has the details, and the results of random plays.

## 9. Lean and the tower design

### What Lean checks

[The Lean development](../../lean/systems/hash-signature-ledger/) defines this ledger with words as natural numbers, a fixed $K$ and deterministic signing. An account is identified with its $\mathrm{avk}$, and an accepted proof with its witness. For any hash function, with the list of calls computed from the objects named, it proves Lemmas 1 to 6, Theorems 1 to 5, the remark after Theorem 1, Corollaries 1 and 2, and that each row of the table of breaks in Appendix A suffices. It combines the games of Section 4 with the bound on forgeries, for one named account and a win without a break. It also proves the supplement's Corollary 4, which restates much of integrity in terms of failures that can be seen without a witness.

For privacy, it proves the bound of Corollary 3, and variants of the other results.

- In its Theorem 6, Leak draws $r$ itself, breaks ties in the order by index, and hands Sim a word where ours gives an earlier place or a recipe.
- Proposition 1 and Lemma 7 are proved for some state of Leak that fits what the adversary saw. This assumes that requests with the same $z$ and the same numbers are exact replays.
- Its Theorem 7 keeps to the moves of Corollary 3's game, which has no Corrupt, job or Steal. As in ours, every $z$ is fresh, and each note is disclosed right after it is planned or never. It assumes bounds on the advantages of explicit reductions, and its $Q$ also counts the hashes of the box and of the rule that stops the game.

Adversaries in Lean are deterministic and classical, and neither encodings nor running times are modeled. The bounds assumed for Theorem 7 have no instance.

The hypotheses of Theorems 1 to 5 are proved to hold together at the constants of Section 3, for a 256-bit hash and a clean chain with a deposit and a payment. With an injective function in place of the hash, they hold for a note spent at any age up to the cap. With reads and a compressing hash, the instances are toys. At toy sizes and on one hash, Lean also proves that Theorem 1 fails if any of seven rules is dropped, and that eight plays tell the sides of Corollary 3 apart if the game does not stop them.

### What carries over to the tower design

The tower design adds lifts, mints, threshold accounts, memos, upgrades and its own format of epoch tree. Part 2 of [the supplement](hash-signature-ledger-games.md) takes the differences one at a time, mostly on paper, but does not carry the wallet's defaults through the proofs.

- Theorems 1 to 3 carry over. The exception is the last case of Theorem 3(a), where a run computes $A_j$, because a plan with no spends there uses a key that the host makes. The epoch trees rest on Lemma 3 of [the proof of absence over pruned epochs](../sets/pruned-epoch-nonspend.md), and thresholds on Proposition C(a) of [the privacy and liveness proofs](../zero-knowledge/recursive-privacy-liveness.md).
- Theorem 5 holds, with an age cap of $K-1$, when the tower design's further checks pass.
- Section 7 carries over in part. Corollary 3 gains a term $Q^2/2^{256}$, since validators there hash each instance and two might collide. That term leads once $Q>2Z$, and reaches 1 at $Q=2^{128}$. Anyone may lift a proof, so Lemma 7 no longer fixes the anchor. Corollary 3 covers threshold accounts when no member is malicious and no two plans share seeded words, but only with a simpler derivation of keys than the tower design's. The memo's ciphertexts are not covered, nor is the *history proof*, an inner proof that takes over the reads.

For the tower design, pruning and upgrades are treated only in [its own Lean model](../../lean/shared/recursive-ledger/). Given witnesses and that no nonzero $\mathrm{id}$ recurs, and for binary or 4-ary epoch trees, that model has a counterpart of Theorem 4, most of Theorems 1, 2, 3 and 5, and part of Corollary 1. It does not have Corollary 2, and its privacy results are weaker than those of Section 7. The two Lean models are not formally connected, and Part 4 of the supplement compares their statements.

With real proofs and aggregation, the privacy of the tower design is open (Section 19 of [its specification](tower-specification.md)). Statement 3 of [its end-to-end analysis](tower-design-end-to-end.md) sketches an argument for the game of Corollary 3, under heuristics and further assumptions. That design can also leak in places that our model does not have, among them the mempool, joint payments, servers, mints and the owners of transparent inputs.

## 10. Prior work

Evolving nullifiers ([Bowe and Miers](https://eprint.iacr.org/2025/2031)), pairs, pads, the randomizer $\alpha$ and the fee cap are Tachyon's, and so is the proposal to put a signature inside the proof. Notes, the main games and the outline of the balance proof follow Zerocash ([Ben-Sasson et al.](https://eprint.iacr.org/2014/349)), and Section 4 credits the games for burning and preemption. Value commitments, binding signatures and rerandomized keys, whose jobs the descriptor takes over, come from Zcash's Sapling and Orchard.

Zexe ([Bowe et al.](https://eprint.iacr.org/2018/962)) derives nonces from the serial numbers of spent inputs, opens one commitment under two proofs, and delegates to untrusted provers. Orchard likewise takes a note's nonce from a spent nullifier, as the Zcash protocol specification and [Cinal](https://eprint.iacr.org/2026/872) describe. We use a blinded commitment instead, because our nullifiers change with the epoch. [Lovejoy et al.](https://eprint.iacr.org/2022/163) treat both halves of our induction, for outputs that are public.

[Garman, Green and Miers](https://eprint.iacr.org/2016/061) have the recipient check for repeated nonces, and give Zerocash a definition by simulation. Explicit leakage functions appear in Ouroboros Crypsinous ([Kerber, Kohlweiss, Kiayias and Zikas](https://eprint.iacr.org/2018/1132)) and Kachina ([Kerber, Kiayias and Kohlweiss](https://eprint.iacr.org/2020/543)). Anon-Pass ([Lee et al.](https://eprint.iacr.org/2013/317)) links a credential's uses in consecutive epochs, and [Ruffing and Moreno-Sanchez](https://eprint.iacr.org/2017/238) balance a joint transaction with a secure sum.

Other ways to make a private ledger scale include the mutator sets of [Szepieniec and Værge](https://eprint.iacr.org/2023/1208) and the prunable bins of [Cachin and Wicht](https://eprint.iacr.org/2025/1124). [Choudhuri et al.](https://eprint.iacr.org/2026/015) build private tokens that resist later decryption by a quantum attacker, and [Goldberg et al.](https://eprint.iacr.org/2026/474) build a shielded pool on STARKs.

## 11. Limits

### Real proofs

Our integrity theorems are given witnesses. Supply integrity needs them for all the versions on a chain at once. Spend authority needs them from a prover that can ask for signatures, and [Fiore and Nitulescu](https://eprint.iacr.org/2016/112) show that this does not follow from the usual definition of extraction.

Of the integrity claims, only those whose failure is visible, as in the supplement's Corollary 4, have been carried to real proofs. For [the tower design](tower-design-end-to-end.md) that takes a heuristic at each level, and for [the recursive design](recursive-design-end-to-end.md) it takes an extraction assumption. The circuits must also express $V_j$ and $S_j$, which rests on a mechanical check that the theorems take as a hypothesis and that runs as compiled code (Section 2 of [the tower's machine checks](proof-tower-machine-checks.md)).

For privacy, the difficulty is that $V_j$ and $S_j$ call $H$. [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show, in their Theorems 1 and 2, that relations that query a random oracle do not in general have succinct arguments. So Theorem 6 applies to real proofs only as a heuristic. Theorem 7 has no oracle, but we have not shown in general that its box can be replaced by proofs that are hiding and simulation-extractable without rewinding. Section III.4 of [the privacy and liveness proofs](../zero-knowledge/recursive-privacy-liveness.md) carries Theorem 7 to one proof system, in a modified game and under further assumptions.

The box also hides the length of the witness and the prover's randomness. Real proofs need a single padded shape, and randomness that is bound to the statement and the witness, as [Abdolmaleki et al.](https://eprint.iacr.org/2026/1036) propose for provers that can be reset.

To hide the ages of notes, the padded shape has $K$ reads of $d+d'+2=63$ calls each, or 258,048 calls in every group. The tower design's history proof also has one size for all ages, but its prover's work grows with the reads that are owed. So [its proving time](../sets/pruned-epoch-nonspend.md#what-time-shows), which runs from 14 ms to 0.84 s on one core, shows their number. Padding the work, or releasing at a deadline, narrows that leak.

### The transparent pool

We do not prune the transparent pool's state, and we lean on its promise that no $\mathrm{id}$ recurs. Theorems 1(c) to (e), 2 and 5(a) to (c) and Corollary 1 need this promise, and the proofs of Theorem 5(d) and Corollary 2 use those results. When a plan has $\mathrm{id}\ne 0$, only the transparent pool's check of the input's owner stops a prover from reusing the plan's nonces.

### What the rules allow

An approval that survives new anchors and fees also serves whoever else can prove it. Anyone who holds a plan's witnesses for $V_j$ and proofs of $S_j$ can have it mined on any fork where it is due, at any fee up to $\mathrm{cap}$, until epoch $\bar{e}+1$ ends. The prover of the last group can raise the fee without help, since no other statement mentions it.

The change depends on the fee. So if a fork mines a payment at another fee, approvals that spend its change become useless. And a payer who retries a payment with other notes can pay twice, because both payments are valid ([Chapter 10](../../10-wallets.md)).

### What remains open

The plans of Sections 6 and 7 have one payer, and we leave out the delivery of notes. An encrypted memo has leaks of its own: unless it is padded, it shows the number of outputs (step 6 in Part 2 of [the supplement](hash-signature-ledger-games.md)). It is open whether a memo protocol can be modeled simply by following each Corrupt with an Open of every note paid to or by the account.

Our privacy is computational, and we do not have Theorem 6 for quantum adversaries, or for one who knows both $z$ and $\mathrm{hk}$. We do not model timing, hardware faults, reads from servers, or a wallet's policy on retries and anchors. We also take a device's display to be the data listed in Section 3, and do not ask how much of it a real screen conveys.

## Appendix A. The list of calls

The list $\mathcal{D}$ has calls under the following tags for each object that a claim names.

| Object | Calls |
|-|-|
| the validator | $\mathrm{tx},\mathrm{pub}$ for each version; $\mathrm{nd},\mathrm{gap},\mathrm{hn},\mathrm{an}$ for each prefix of a chain |
| $V_j$ | $\mathrm{an},\mathrm{rk},\mathrm{acts}$; $\mathrm{link}$ and $\mathrm{cell}$ twice each; $\mathrm{rho}$ if the group clears; $\mathrm{fee},\mathrm{cm}$ if it is last |
| a spend in $V_j$ | $\mathrm{nk},\mathrm{pk},\mathrm{own},\mathrm{cm},\mathrm{mk},\mathrm{sp}$; $\mathrm{nf}$ twice; $\mathrm{nd}$, $d+d'$ times |
| a read in $V_j$ | $\mathrm{nf},\mathrm{gap}$; $\mathrm{hn}$, $d+d'$ times |
| an output in $V_j$ | $\mathrm{pad},\mathrm{cm},\mathrm{out}$ |
| $S_j$ | $\mathrm{ak}$, $C$ times; $\mathrm{rk},\mathrm{cell},\mathrm{msg}$ |
| a note | $\mathrm{own},\mathrm{cm}$ |
| a full note | also $\mathrm{nk},\mathrm{pk},\mathrm{mk}$; $\mathrm{nf}$ at the epochs named and at all up to one past the chain's last; $\mathrm{ak}$ if it is a note of an account |
| a run | $\mathrm{tx},\mathrm{msg}$ and the calls of D1 |
| a plan | $\mathrm{co}$ and the calls of its witnesses and its run |

Each theorem needs only some breaks to be absent. Balance within a version, for example, can fail only through a collision in $`H_{\mathrm{cell}}`$ or $`H_{\mathrm{link}}`$. In the table of breaks, "also" adds to the row above.

| Theorem | Collision under one tag | Collision across tags | Preimage of 0 |
|-|-|-|-|
| 1(a) | $\mathrm{cell},\mathrm{link}$ | none | none |
| 1(b) | $\mathrm{an},\mathrm{nd},\mathrm{cm}$ | $(\mathrm{nf},\mathrm{cm})$ | $\mathrm{nd},\mathrm{cm}$ |
| 1(c) to (f) | both rows above, and $\mathrm{own}$, $\mathrm{pk}$, $\mathrm{nk}$, $\mathrm{mk}$, $\mathrm{hn}$, $\mathrm{gap}$, $\mathrm{pad}$, $\mathrm{rho}$, $\mathrm{pub}$, $\mathrm{tx}$ | also $(\mathrm{pad},\mathrm{cell})$, $(\mathrm{cm},\mathrm{pub})$ | also $\mathrm{hn},\mathrm{gap},\mathrm{nf},\mathrm{pad}$ |
| 2 | also $\mathrm{nf}$ | also $(\mathrm{nf},\mathrm{pad})$, $(\mathrm{cm},\mathrm{pad})$ | the same |
| 3 | $\mathrm{own}$, $\mathrm{cm}$, $\mathrm{pk}$, $\mathrm{nk}$, $\mathrm{mk}$, $\mathrm{nf}$, $\mathrm{cell}$, $\mathrm{rk}$, $\mathrm{link}$, $\mathrm{acts}$, $\mathrm{sp}$, $\mathrm{out}$, $\mathrm{fee}$, $\mathrm{ak}$, $\mathrm{rng}$, $\mathrm{tx}$, $\mathrm{msg}$ | $(\mathrm{sp},\mathrm{out})$; to start from a shown word, $(\mathrm{nf},\mathrm{cm})$ and $(\mathrm{nf},\mathrm{pad})$ too | $\mathrm{sp},\mathrm{out},\mathrm{fee}$ |
| 5 | all of the above, and $\mathrm{co}$ | all of the above | all of the above |

## Appendix B. Nodes

This is the table of Proposition 1. A job is on the node's own group $j$ unless we say otherwise. The third column names the arguments that decide when a node opens; once they are known, so are the others. Nodes that are not listed are never shown before they are open.

| Node | Shown by | Opens when these are known |
|-|-|-|
| $\mathrm{sk}$ | Corrupt | never (not a hash) |
| $\mathrm{vr}$ | nothing | $\mathrm{sk}$ |
| $r$ | JobS | $\mathrm{sk}$ |
| $\mathrm{nk}$ | a Job that spends from the address | $\mathrm{vr}$; the recipe shows $k$ |
| $\beta$ of an address | a JobS on a spend from it | $\mathrm{vr}$; the recipe shows $k$ |
| a seeded $\beta_p$ | JobS | never |
| $`\mathrm{ak}_p`$ | Job | $\beta_p$ |
| $\mathrm{pk}$ | Address, Open | $\mathrm{ak},\mathrm{nk}$ |
| $\mathrm{rcm}$ | Open, or a Job that spends the note; $\psi$ is shown with it | never |
| $\kappa$ | the Job that makes the note | $\mathrm{rcm}$ |
| $s$ | Job | never |
| a pad | Release | $s$ |
| $\mathrm{cm}$ | Release | $\kappa$; the recipe shows $v$ |
| $\mathrm{mk}$ | nothing | $\mathrm{ak},\mathrm{nk},\mathrm{rcm},\psi$ |
| $`\mathrm{nf}_f`$ | List, or Release at $`e\in\{f-1,f\}`$ | $\mathrm{mk}$ |
| $\zeta$ | nothing | never |
| $\gamma$ | Job, JobS | never |
| $\mathrm{rk}$ | Job on group $j+1$ | $\gamma$ and all $`\mathrm{ak}_p`$ |
| $\theta$, and $\tau$ if the group clears | Job | never |
| $\rho$ | any Job of the plan | $\tau$ |
| $B$ | Job on group $j+1$ | all $\theta$ |
| $\mathrm{rest}$ | JobS | $B$ |
| $A_j$ | Release | $\mathrm{rk},\mathrm{rest}$ |
| $\mathrm{tx}$ | JobS | all descriptors |
