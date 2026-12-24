# Signing after proving, with recursive proofs that carry debts

In [Tachyon](../../01-tachyon.md), the proposed next protocol for Zcash, a wallet can [sign and prove in either order](../../goals.md#r6). The signature sits beside the proof, under a rerandomized key, so a payment can be proved ahead of time and leave as soon as its owner approves. Our [recursive design](../systems/recursive-design-specification.md) instead checks hash-based signatures inside proofs that anyone can merge. That hides the signer's key, but now the proof must wait for the signature. This page gives rules under which the signer can go last again.

We let a proof state a conditional fact: "this payment is authorized, once the debt $k$ is paid". The debt is a hash that names a one-time public key and a message. The proof shows that the key belongs to a member of the account and that the message describes this payment, and it needs no signature to do so. When the signature arrives, it travels in the clear beside the proof, and validators check it there. Later anyone can *pay* the debt, by proving that the signature verifies, and obtain a proof of the same fact with no condition. So the signature never reaches a block.

Debts can be combined, passed from proof to proof and paid by strangers, and our main result is that none gets lost on the way. Whatever an account's threshold, and even if every wallet's computer is malicious, theft requires a forged signature or a break of the hash function (Theorem 1). The theorem is for classical attackers, correctly enrolled accounts and signing devices without faults. It works in an abstract model of the recursive steps, and assumes that the whole history of a recursive proof can be extracted. Its combinatorial part is proved in Lean.

We get back less than rerandomized keys give. Only one signer can go last, and Section 6 shows two limits: a quorum cannot always send the same signature again, and the proof still has to wait for the transaction's identifier. The measured costs outweigh the gain. In a prototype a sole signer saves at best one proof after approval, about 0.3 s, which the recursive design's delay of 30 s or more before each release should hide anyway. All users bear the cost: 9% more bytes in the mempool, and a first merge that takes 2.4 times as long. Privacy is open. We give a rule for wallets that removes one signal, and list ways in which a wallet's behavior can still show what kind of signer it has.

## 1. A payment, step by step

A wallet has two parts. The *device* holds the keys and asks its user for approval. The *host* is the untrusted computer that drives the device and makes the proofs.

Two signature schemes are in use. Every member of an account has a *hidden signer*, whose signatures are checked inside a proof. Some members also have a *clear signer*, whose signatures are published. Publishing the same key twice would link two payments, so the clear signer uses one-time keys. The device gives its host an *export*, with which the host can derive one-time public keys but cannot sign.

Suppose that Alice is the only member of an account, and has a clear signer.

1. The host lays out the payment as a *plan*, which fixes the transaction's identifier. It derives a one-time key, and hashes it with a salted digest of the message to get the debt $k$.
2. The host proves that the one-time key is Alice's, and counts Alice as having signed, at the price of owing $k$. We call this a *link*. It goes on to prove "the transaction is valid, once $k$ is paid".
3. Before, during or after step 2, the host sends the device a request. Alice approves, and the device's *reply* carries a signature under the one-time key. The key, the salted digest and the signature together make a *row*.
4. The row *rides* beside the proof into the mempool. A validator checks the signature, recomputes $k$ from the row and the transaction, and checks that the proof owes exactly $k$. With the lattice signer of Section 7, the row takes 7,264 bytes beside a proof of 80,912.
5. The first aggregator to merge the transaction pays the debt and discards the row.

Paying is *keyless*: it needs no key, export or opening of a commitment. So a wallet can also hand the job to a helper. A *payer* gets only each one-time key, its signature and the hash that was signed, and returns a proof that the signatures verify. A *finisher* gets the transaction with its rows and its proof, and does the whole job. A proof that is handed over before the transaction is released to the mempool, with debts still unpaid, is *early*.

If only clear signers sent rows, a row would mark them. So every transaction that enters the mempool on its own carries one. A wallet with no real row to send makes a *dummy* under a throwaway key, and takes on its debt. This is why the cost falls on all users.

For the same reason, an account with several clear signers pays all their rows but one before it releases the transaction. We allow just one row to save bytes. With more riding rows, Lemma 2 would hold as stated, and a quorum named in advance could sign before or after the proving. What such a variant hides is open.

## 2. The model

### Hashes, transactions and accounts

Whatever a proof claims is encoded as a 256-bit *word*, built by hashing. Names in sans serif, such as $\mathsf{pair}$, are tagged instances of one fixed hash function that outputs a word. A *call* is a tag with its inputs. A set $C$ of calls is *clean* if distinct calls have distinct outputs and no output is 0. Within a clean set, a word has at most one opening, and the tag of that opening says what kind of thing the word is.

Each reduction below outputs a set $C$, and $`\varepsilon_{\mathrm{col}}`$ is the probability that it is not clean. This term and all others are taken at the combined running time of the attacker, the provers and the extractor.

A transaction is divided into *groups* of spends and outputs. Group $j$ has a word $A_j=\mathsf{cell}(o,z)$, where $o=\mathsf{own}(\alpha,\beta)$ hides the word $\alpha$ of the spending account. The transaction's identifier $\iota$, or sighash, is a hash of all the $A_j$, in order, and the other signed data. The hashes that build it count as calls. One approval covers a *range* of groups, $`lo\le j<hi`$, and the message to be signed is $m=\mathsf{msg}(\iota,lo,hi)$.

Two things must be proved about each group. Its *value item* $\mathsf{val}(x_j)$ says that a statement $x_j$, which contains $A_j$, has a witness for a relation $`R_{\mathrm{val}}`$ that reads no signature. Its *authority item* $\mathsf{auth}(A_j,\iota,j)$ says that the account hidden in $A_j$ approved. The *core* of a transaction is a fixed tree of $\mathsf{pair}$ calls over all its items.

We need little from the ledger. It is the ledger's job to ensure that $A_j$ fixes the notes (the coins) that $x_j$ spends and creates. It also supplies an efficient predicate $\mathrm{spends}(x_j,\alpha,C_0)$, which says that $x_j$ spends a note of account $\alpha$, the note being described by the calls $C_0$. We assume that a group which spends an account's note must name that account:

- **(Own)** If $\mathrm{spends}(x_j,\alpha,C_0)$, then $C_0$ and the calls of any witness for $x_j$ either open $A_j$ to $\alpha$ or are not clean.

An account with $u$ members and threshold $t$, where $u\ge t\ge 1$, is the word $\alpha=\mathsf{pol}(t,rt)$. Here $rt$ is the root of a hash tree of fixed depth, with one leaf for each member and 0 in the remaining positions. A subtree without members may itself be 0. Each member has a key pair $(sk,pk)$ for the hidden signer, a complete signature scheme Sig. There are two kinds of leaf.

- A leaf of *kind H* is $\mathsf{leaf}(pk,0)$. Its member has only the hidden signer.
- A leaf of *kind W* is $\mathsf{leaf}(pk,\mathsf{clr}(ak))$. Its member also has a clear signer, named by the word $ak$.

Anyone who holds both $pk$ and the leaf can tell the kind, and that includes fellow members and whoever proves a hidden signature. We write $`\varepsilon_{\mathrm{sig}}`$ for the probability of forging Sig under the key of any member, with chosen messages and adaptive corruption.

### The clear signer

The clear signer comes with two relations, which different parties will prove at different times. The host proves $L$: this one-time key belongs to that member. Whoever pays proves $R$: this one-time key signed that word.

**Definition 1 (row scheme).** A member has a secret $s$, public data $\pi$ and a key word $ak$. There are three algorithms.

- $\mathrm{Rand}(\pi;\rho)$ either rejects the randomness $\rho$ or gives a one-time key $v$, with digest $\hat{v}=\mathsf{name}(v)$. Together with the opening of $ak$, it gives a witness for the relation $L(ak,\hat{v})$.
- $\mathrm{Reply}(s,b;\rho,\nu,f)$ is a function that either gives a signature $\sigma$ on $f$ or refuses. Here $b$ names the device's firmware, and $\nu$ is further randomness.
- $\mathrm{Ver}(v,f,\sigma)$ accepts honest replies. Whenever it accepts, it yields a witness for the relation $R(\hat{v},f)$.

A *dummy* runs the same code on a fresh secret. We ask for three properties.

- **(B1) Unforgeability.** The attacker gets every member's export (defined below), may call Reply on any input, and may corrupt members adaptively. It wins if it finds witnesses for $L(ak_i,\hat{v})$ and $R(\hat{v},f)$, where member $i$ is uncorrupted and was never called on $f$ with a $\rho$ that gives $\hat{v}$. It wins with probability at most $`\varepsilon_{\mathrm{row}}`$. Since the caller picks $\nu$, the signer's nonces must hash $s$ and all inputs.
- **(B2) Hiding.** Let $\nu$ be uniform, let $\rho$ be uniform among the values that Rand accepts, and let both be hidden. For every member, $b$ and $f$, an attacker who is given all members' secrets has advantage at most $\delta$ in telling $v$, with its reply or refusal, from the same pair made by one fixed dummy program.
- **(B3) Exports open the key word.** $ak=\mathsf{key}(\lambda,h)$, where $\lambda$ is a 512-bit salt and $h$ is a function of $\pi$. An export gives both.

### Drawing a debt

Host and device must arrive at the same debt, although the host may go first. So they derive it from a 512-bit key $\kappa$ that they share, using a fixed function $F$ that no circuit computes. We take $sk$, $s$ and $\kappa$ to be independent. Deriving them from one seed would add terms for the generator.

The *export* is $(\pi,\kappa,pk)$, and the salt of (B3) is $\lambda=F(\kappa,1,\pi)$. To make a *draw*, the host picks 512 fresh bits $\theta$ and computes

```math
\omega=F(\kappa,2,\theta,b,m),\qquad(\rho,\nu,\xi)=F(\omega,a),
```

where $a$ is the least counter for which Rand accepts $\rho$. The values $\omega$ and $\nu$ have 512 bits, and $\xi$ is a word. Rand gives the one-time key $v$, and three hashes give the debt:

```math
\tau=\mathsf{cov}(\xi,m),\qquad f=\mathsf{tx}(\tau,\iota),\qquad k=\mathsf{debt}(f,\hat{v}).
```

The salted digest $\tau$ commits to the message without showing its range, and $f$ is the word that the clear signer signs. A *row* is $(v,\tau,\sigma)$. The call $\mathsf{tx}$ lets validators tie a row to its transaction, but Theorem 1 does not need it.

### Devices

A device is a function of its keys and a request. It refuses any account that it did not enroll, which a message authentication code lets it do without state. It rebuilds $A_j$ on that account for each $j$ in the range, and then rebuilds $\iota$ and $m$. When the user approves, we say that the device *logs* $(\alpha,m)$. It then returns either $\mathrm{Sign}(sk,m)$, or the pair $(\tau,\sigma)$ for the $(\theta,a)$ in the request. It signs nothing else. We write $\mathcal{D}$ for the oracles that run devices, hand out exports and corrupt members.

(B2) covers only one reply under each one-time key, and a stateless device cannot count its replies. Here it matters that $\omega$ hashes the firmware and the message: changing either changes the key. Suppose that $b$ determines the device's code. In outline, whatever hosts do, a second, different reply under one key then needs a fault, or a collision of $F$, of $\mathsf{msg}$, of $\mathsf{name}$, or of Rand on members' keys and hashed randomness.

### Proofs

We model the recursive proof system as proof-carrying data, a notion due to [Chiesa and Tromer](https://conference.iiis.tsinghua.edu.cn/ICS2010/content/papers/25.html), with finitely many *types*. A proof has a type and a *root*, the word that it claims. A *derivation* is the history behind a proof: a finite acyclic graph in which each node has a type, a root and a local witness, and satisfies its type's relation on its children's roots.

Two types are leaves of this graph, and their proofs do not hide their witnesses. A *link leaf* lists pairs $(ak,\hat{v})$, with witnesses for $L$. A *row leaf* lists words $\mathsf{debt}(f,\hat{v})$, with witnesses for $R$. The hashes that they compute count as calls. All other types are *steps*, which Section 3 defines. The model leaves out two features of the recursive design's steps, which also name a ledger state and can work through a list a part at a time.

An input to the prover is *valid* if its children are accepted and its witness satisfies the relation. Valid inputs give accepted proofs. A step type is *hiding* if it is meant to be witness indistinguishable: its proofs, made with fresh randomness, do not show which valid input gave the root. Steps that are not hiding read only proofs that have been released to strangers. Spend authority needs one assumption on proofs.

- **(X) Extraction.** For every efficient machine $M$ with oracles $\mathcal{O}$, there is an efficient extractor $E$ that reads the randomness and the oracle answers of $M$. Except with probability $`\varepsilon_{\mathrm{x}}(\mathcal{O})`$, it outputs a derivation whenever the proof that $M$ outputs is accepted.

(X) is extraction in the presence of oracles, a notion due to [Fiore and Nitulescu](https://eprint.iacr.org/2016/112), here at unbounded depth. It is a heuristic, and we put no number on $`\varepsilon_{\mathrm{x}}`$. Fiore and Nitulescu give counterexamples for some signing oracles. Our circuits also compute the proof system's own hash, and [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show that no succinct argument covers all relations that call a random oracle (their Theorems 1 and 2).

Notice that (X) asks for the whole derivation. Section 4 of [the design with one signer's proof per payment](../signing/signer-proof-payments.md) assumes only extraction along chosen paths, and it is open whether that would suffice for Theorem 1.

## 3. Debts

### What a step may do

A step is a small piece of bookkeeping. It has a set $\mathcal{T}$ of words that are true outright, and a set $\mathcal{N}$ of debts. It also has a larger set $\mathcal{Q}$ of words that will be true once everything in $\mathcal{N}$ is paid. Its root must come from $\mathcal{T}$. So a conditional word $x$ can leave the step only when wrapped up with its debt, as $\mathsf{owe}(x,d)$, which means "$`x`$ holds once $d$ is paid". Several debts are bundled into one word $d$ by $\mathsf{pair}$.

Thresholds are handled by a countdown. The word $\mathsf{ok}(n,l,m,\alpha)$ means "account $\alpha$ needs $n$ more approvals of $m$, from positions $l$ and above". A *seat* of $\alpha=\mathsf{pol}(t,rt)$ is a position $p$ with a path from a word $\mathsf{leaf}(pk,y)$ to $rt$. The path has the tree's fixed depth, its turns spell $p$ in binary, and its hashes count as calls. If $n\ge 1$ and $l\le p$, then *counting* seat $p$ takes $\mathsf{ok}(n,l,m,\alpha)$ to $\mathsf{ok}(n-1,p+1,m,\alpha)$. A step may also raise $l$ at will. Since $l$ never falls, no seat is counted twice.

**Definition 2 (step).** A step keeps sets of words $\mathcal{T}\subseteq\mathcal{Q}$ and $\mathcal{N}$. At first $\mathcal{T}=\mathcal{Q}$ holds 0 and the roots of those children that are steps, and $\mathcal{N}$ is empty. Each type allows some sequences of the moves below, and the step's root is a word of $\mathcal{T}$. The letter $\mathcal{X}$ stands for either $\mathcal{T}$ or $\mathcal{Q}$, whatever joins $\mathcal{T}$ also joins $\mathcal{Q}$, and every hash named is a call of the step.

1. *Pair.* From $x,y\in\mathcal{X}$, add $\mathsf{pair}(x,y)$ to $\mathcal{X}$. Conversely, from $\mathsf{pair}(x,y)\in\mathcal{X}$, add $x$ and $y$.
2. *Value or start.* Add $\mathsf{val}(x)$ to $\mathcal{T}$, given a witness for $x$. Or start a countdown, by adding $\mathsf{ok}(t,0,m,\mathsf{pol}(t,rt))$ to $\mathcal{T}$ with $t\ge 1$.
3. *Sign.* Count seat $p$ in $\mathcal{X}$, given a signature on $m$ under its $pk$.
4. *Link* (once per step). Count seat $p$ in $\mathcal{Q}$, if its leaf has $y=\mathsf{clr}(ak)$ and a link leaf lists $(ak,\hat{v})$. Add $\mathsf{debt}(\mathsf{tx}(\mathsf{cov}(\xi,m),\cdot),\hat{v})$ to $\mathcal{N}$, where the prover chooses $\xi$ and the second input of $\mathsf{tx}$.
5. *Authorize.* From $\mathsf{ok}(0,l,m,\alpha)\in\mathcal{X}$, add $\mathsf{auth}(A,\iota,j)$ to $\mathcal{X}$, given openings of $A$ to $\alpha$ and of $m$ to $(\iota,lo,hi)$ with $`lo\le j<hi`$.
6. *Open.* From $\mathsf{owe}(x,d)\in\mathcal{Q}$, add $x$ to $\mathcal{Q}$ and $d$ to $\mathcal{N}$.
7. *Pay.* Within $\mathcal{N}$, split $\mathsf{pair}(x,y)$ into $x$ and $y$, join two words into their pair, add any word, drop 0, or drop a word that a row leaf lists.
8. *Close.* For $x\in\mathcal{Q}$, add $\mathsf{owe}(x,d)$ to $\mathcal{T}$ if $`\mathcal{N}=\{d\}`$, or add $x$ itself if $\mathcal{N}$ is empty. The step may then reset $\mathcal{Q}$ to $\mathcal{T}$ and $\mathcal{N}$ to $\emptyset$ together.

Here is a payment of one group from a 2-of-3 account. The member in seat 2 has made a hidden signature, and the member in seat 0 will sign in the clear later. We show the moves and leave out the boundaries between the host's steps.

| Who | Move | New word | Holds | Debts $\mathcal{N}$ |
|-|-|-|-|-|
| Host | Start | $\mathsf{ok}(2,0,m,\alpha)$ | outright | none |
| | Link seat 0 | $\mathsf{ok}(1,1,m,\alpha)$ | conditionally | $k$ |
| | Sign for seat 2 | $\mathsf{ok}(0,3,m,\alpha)$ | conditionally | $k$ |
| | Authorize, Value, Pair | the core | conditionally | $k$ |
| | Close | $\mathsf{owe}(\text{core},k)$ | outright | $k$ |
| Aggregator | Open | the core | conditionally | $k$ |
| | Pay, with a row leaf | | | none |
| | Close | the core | outright | none |

Move 7 lets a step take on any debt that it likes, since that can only weaken its claim. This is how a dummy is attached.

The validators' algorithm, *Check*, accepts transactions in two forms. In both, the proof must have a step type, and Check computes identifiers and cores from the transactions themselves.

- A *paid form* is an accepted proof whose root is a $\mathsf{pair}$ tree of cores. Aggregates and blocks are paid forms.
- A *riding form* is one transaction, a row and a proof. Check computes $f=\mathsf{tx}(\tau,\iota)$ and runs $\mathrm{Ver}(v,f,\sigma)$. It then verifies the proof on the root $\mathsf{owe}(\text{core},\mathsf{debt}(f,\hat{v}))$.

Check must not take $\iota$ or the debt from the sender, since a row then passes for another transaction. Forms are malleable. Anyone can pay a transaction's row and close its core again under a dummy.

### A sole signer can go first or last

**Lemma 1 (either order).** Take an account with $t=1$ and an enrolled leaf of kind W, and a transaction whose groups all belong to that account and form one range. Let $b$ be the device's firmware, and let the step types allow the moves used in the proof below. Then the proof of a riding form can be made from the export, the leaf's path, the draw, and the witnesses and openings of the groups. The device makes its reply from the request alone. Check accepts the result unless the device refuses, in which case a new draw, link and approval are needed.

*Proof.* By (B3), the export and the draw give a witness for the link leaf. Moves 2, 4, 5, 1 and 8 then give $\mathsf{owe}(\text{core},k)$, and none of them reads the reply. The request holds the transaction, the openings and $(\theta,a)$. From these the device computes the same $\tau$, $f$ and $v$ as the host did, and Ver accepts its reply. ∎

### No debt gets lost

A malicious prover may use the moves in ways that no wallet would. It may nest one $\mathsf{owe}$ inside another, pair a debt with a statement, or owe a word that is no debt at all. To reason about all of this at once, we say what it means for a word to be true *if the debts in a set $K$ are forgiven*. The word $\mathsf{owe}(x,d)$ then simply asks us to forgive a few more.

**Definition 3 (truth).** Fix a derivation, and a set $C$ that contains its calls and those of Check. Let $P$ be the set of paid debts: the words that the derivation's row leaves list, or that Check computes from a row. Let $\Delta(d)$ be the set of debts bundled in $d$: the outputs of $\mathsf{debt}$ calls among $d$ and its descendants under the $\mathsf{pair}$ calls of $C$.

Given a set $K$, a seat *counts for* $(m,\alpha)$ if some node counts it on $(m,\alpha)$ by move 3, or by move 4 with a debt $k\in K\cup P$. The $K$-*true* words, for all $K$ together, are the least family that contains the following, where every call lies in $C$:

- the word 0;
- a value item that has a witness at some node;
- $\mathsf{pair}(x,y)$, if $x$ and $y$ are $K$-true;
- $\mathsf{ok}(n,l,m,\alpha)$ with $\alpha=\mathsf{pol}(t,rt)$, if $t\ge 1$ and $t-n$ distinct seats below $l$ count for $(m,\alpha)$;
- an authority item, if it has the openings of move 5 and some $\mathsf{ok}(0,l,m,\alpha)$ is $K$-true;
- $\mathsf{owe}(x,d)$, if $x$ is $(K\cup\Delta(d))$-true.

A word is *true* if it is $\emptyset$-true.

**Lemma 2 (debts).** If $C$ is clean, then the root of every step is true, and so is every item of a form that passes Check.

*Proof.* We use two observations.

(i) Forgiving more debts does no harm, and paid debts need no forgiving: if $K\subseteq K'\cup P$, then a $K$-true word is $K'$-true. This follows by induction on the definition. For $\mathsf{owe}$, we use $K\cup\Delta(d)\subseteq K'\cup\Delta(d)\cup P$.

(ii) Suppose that a call of $C$ opens a $K$-true word under some tag. Since $C$ is clean, the word has no other opening, so it satisfies that tag's clause on those inputs.

Now we induct on the derivation. Write $\Delta(\mathcal{N})$ for the union of $\Delta(d)$ over $d\in\mathcal{N}$. Within a step, the invariant is that the words of $\mathcal{T}$ are true and the words of $\mathcal{Q}$ are $\Delta(\mathcal{N})$-true.

- Moves 1, 2, 3 and 5, and raising $l$, keep it by (ii). A newly counted seat is at least $l$, so it differs from those counted before.
- Moves 4 and 6 enlarge $\mathcal{N}$. The old words keep their truth by (i). The new word is $\Delta(\mathcal{N})$-true because $k$ or $\Delta(d)$ has just joined $\Delta(\mathcal{N})$.
- In move 7, $\Delta(\mathsf{pair}(x,y))=\Delta(x)\cup\Delta(y)$, the set $\Delta(0)$ is empty, and a listed word $w$ has $`\Delta(w)=\{w\}\subseteq P`$. So the old $\Delta(\mathcal{N})$ lies in the union of the new one and $P$, and (i) applies.
- Move 8 is the clause for $\mathsf{owe}$, or the invariant itself if $\mathcal{N}$ is empty.

So every step's root is true. A riding form has the root $\mathsf{owe}(\text{core},k)$ with $`\Delta(k)=\{k\}\subseteq P`$, and its core is true by (ii) and (i). In either form, the items follow by (ii). ∎

We would not want a flaw in the clear signer to let anyone create money, and the moves keep the two apart.

**Corollary 1 (value).** If $C$ is clean, then every value item of an accepted form has a witness in the derivation, whatever the link leaves, row leaves and signatures say.

*Proof.* Rerun the proof of Lemma 2, with every $\mathsf{ok}$ and $\mathsf{auth}$ word declared true, and with $\mathsf{owe}(x,d)$ true if $x$ is. No move puts a word from $\mathcal{N}$ or from a leaf into $\mathcal{Q}$. ∎

This means that value items do not depend on what $L$ and $R$ say. They do, however, depend on more code than before, for all users. As well as the new moves, (X) now needs to cover the verifiers of two more leaf types, and Check's direct evaluation of their constraint matrices. See Appendix A of [either order under recursion](either-order-under-recursion.md) for how to keep the code that checks lattice leaves away from value.

## 4. Spend authority

The attacker plays every host, and has corrupted some members. It steals if it spends an account's note while the members who approved, together with the seats that it controls, fall short of the threshold.

**Definition 4 (theft).** The attacker may call $\mathcal{D}$ on any bytes. Devices are functions, so cloning or resetting them adds nothing. An account is *honest* if an uncorrupted member enrolled it. Enrollment rebuilds $rt$ from the leaves, and refuses two leaves with the same $pk$. A seat is *bad* if its word is nonzero and is not the leaf of an uncorrupted member.

The attacker outputs a form, a group $j$ of a transaction $\iota$ in it, an account $\alpha$ and calls $C_0$. It wins if Check accepts, $\alpha$ is honest, $\mathrm{spends}(x_j,\alpha,C_0)$ holds, and there is no range $`lo\le j<hi`$ for which $t$ seats are each either bad or held by a member who logged $(\alpha,\mathsf{msg}(\iota,lo,hi))$.

This definition excuses a wrong enrollment. A leaf that holds Alice's $pk$ beside the attacker's $ak$ is bad, and the attacker can link it at will. So when members set up an account, they must compare whole leaves, and not just keys.

**Theorem 1 (spend authority).** Assume (Own), (X), (B1) and the unforgeability of Sig. Let keys be independent, and let devices behave as in Section 2, so that they suffer no faults. Then for every threshold and every efficient classical attacker,

```math
\Pr[\text{theft}]\le\varepsilon_{\mathrm{x}}(\mathcal{D})+\varepsilon_{\mathrm{col}}+\varepsilon_{\mathrm{sig}}+\varepsilon_{\mathrm{row}}.
```

For accounts whose leaves are all of kind H, the term $`\varepsilon_{\mathrm{row}}`$ is absent.

*Proof.* Extract a derivation by (X). Let $C$ hold $C_0$ and the calls of the derivation, of Check, of the devices, of key generation and of enrollment, and suppose that it is clean.

We first find a member who was counted without having approved. By Lemma 2, both items of group $j$ are true. So $x_j$ has a witness, and by (Own), $A_j$ opens to $\alpha$. The authority item then gives $t$ seats that count for $(m,\alpha)$, where the range of $m$ contains $j$. Paths have fixed depth, so each of these seats is an enrolled, nonzero leaf. Since the attacker wins, one of them is the leaf of an uncorrupted member $i$ who did not log $(\alpha,m)$.

Nor did $i$ log $(\alpha',m)$ for another account. Its device would have rebuilt $A_j$ of this same $\iota$ on $\alpha'$, which forces $\alpha'=\alpha$. So $i$ never approved $m$.

Now consider the move that counted this seat. If it is move 3, the signature is a forgery of Sig.

That leaves move 4, which opens the leaf's second word under $\mathsf{clr}$. No output is 0, so the leaf is of kind W, and we obtain $ak_i$ with a witness for $L(ak_i,\hat{v})$. The seat counts with nothing forgiven, so its debt $k$ lies in $P$, which gives a witness for $R(\hat{v},f)$. The word $f$ opens to only one $\tau$, and $\tau$ to only one message, which is $m$. So $i$ can have been called at $(\hat{v},f)$ only by approving $m$, and it did not. The two witnesses therefore win the game of (B1).

Each of the two reductions generates all other keys itself. ∎

A seat of kind W can be counted by either signer, so it needs both to be unforgeable.

**Faults.** The hypothesis about faults matters because rows are public. In both clear signers of Section 7, a row made under a fault can disclose the secret behind its one-time key. For our lattice signer, the technique is the differential fault attack of [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355), and someone who also knows the draw can then learn the member's secret $s$. In the other clear signer, the signature is a proof made by the device, and its witness contains $s$ itself. That signer can also give $s$ away if two different runs use the same nonces. Section H of [the lattice key shift](stock-verifier-key-shift.md) and Section 9 of [hash-based key blinding](hash-key-blinding.md) discuss faults in related signers.

Any party that has ever held the member's export or the witness of a link knows the opening of $ak$. If it also knows $s$ and $\pi$, it can build witnesses for $L$ and $R$ on any $f$ without any approval. Other faults leak a key or the seed outright, or bypass the approval, and computing twice does not stop them. On an emulator, [one skipped instruction](../../code/shared/shifted-key-device/fault_runs.out) makes our firmware for the one-message key send its seed (run in the message format of either-order signing), and one fault makes [the hidden signer's](../signing/stateless-hash-signer.md) sign without approval (Section 9 there). Appendix B of [either-order signing](either-order-signing.md) goes through faults of this kind.

## 5. Privacy

We would like an observer to be unable to tell whether a payment came from a hidden signer, a clear signer or a quorum. There are two questions here. One is whether the bytes of proofs and rows reveal more than a pattern: which statements are proved, and which rows appear where. We expect that they do not, as long as the draws are kept private. The other is whether the pattern itself gives the signer away. That depends on how wallets behave, and we settle only part of it.

### What the bytes reveal

So that proofs can be simulated, we add a *simulation trapdoor*, by the technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010). Fix a function $G$ with 512-bit output, and a uniform reference string $\eta$. Every hiding step type also accepts any root, with no children, given a 256-bit $\zeta$ with $G(\zeta)=\eta$. Whoever found such a $\zeta$ could forge proofs. But nobody generates one, since $\eta$ is a public constant, in practice a hash output. Indeed, for every $G$, a uniform $\eta$ has a preimage with probability at most $2^{-256}$. Outside that event no node can use the trapdoor, so Lemma 2 and Corollary 1 apply as they stand, and the bound of Theorem 1 gains the term $2^{-256}$.

Call a draw, a dummy's included, *private* if its signer is honest and its request, $\theta$, link leaf and link witness are never shown. Let it be fixed when a draw is made whether it is private, and let the pattern name each private draw and its debt only by an anonymous label. Let hosts prove only valid inputs, with fresh secret randomness, and use a draw's $\omega$ and $\xi$ only for its row and its link. We conjecture that their proofs and the rows of private draws can then be simulated from the pattern, the refusals that are seen and the other draws, given witness indistinguishability for every $\eta$, (B2) with one reply per one-time key, collision resistance, and pseudorandomness of $G$, $F$ and the hashes that make and bundle debts. [The analysis of hiding](../zero-knowledge/proof-cycle-node-hiding.md) treats witness indistinguishability for the recursive design's steps (Theorem 9). A simulator plants $\eta=G(\zeta)$, and an $\eta$ that is a hash output can be recomputed, so such an $\eta$ also needs a heuristic that programs the hash at that one point (Section 8 there).

### Where the row goes

The pattern can be enough to identify a signer. Suppose that a wallet releases two *versions* of one approved payment, the second proved against a newer ledger state. A clear signer's wallet has one real row, and sends it twice. A hidden signer's wallet makes a new dummy each time. Each row looks like any other, yet the repeat shows the kind, and it can show the threshold too (Section 6).

Every wallet could pay its own debts, so that no row rides, but that gives up either order. The rule below keeps either order within one *session*, a run of a host, which is *live* until the host stops or reloads its saved plan. Theorem 1 holds whatever rule wallets follow, since its attacker plays every host.

- **Fresh.** A row rides only once, and only from the session that drew it. Each draw puts a *token* in its session's volatile memory, and the token is never copied or moved. It is cleared when the row, $v$, $k$ or a proof that owes $k$ first goes to anyone but the members and those who prove their links. Without the token, they may leave that circle only for a finisher. (Resends, and strangers' rows taken from the mempool, are exempt.) A riding form must carry a row whose token its sender still holds.

A draw makes one token, in one memory. Until the row is in the mempool, showing it, its key or its debt to anyone but members, link provers and finishers needs the token and clears it. So let hosts follow Fresh with fresh secret randomness, and let the row of a private draw ride from an honest host that holds its token. Then honest parties have shown the row, its key or its debt before only to members, link provers, finishers and readers of replies or plans, unless one of these is malicious and put the row in the mempool.

Under Fresh, all debts but the riding one are paid first. A wallet that lacks the token needs three keyless proofs after the reply: a row leaf, a step that pays, and a step that closes under a fresh dummy. So either order is lost whenever a payment goes through a saved file or a finisher, has its last step delegated, or is made jointly with others by exchanging early proofs.

### What still shows

Fresh removes one signal. Several others remain.

- **Repeats.** Nothing enforces the rule, and a snapshot of memory or a stuck random generator repeats a row. An update to a newer ledger state, or a change of fee, that keeps the old row is marked by it.
- **Missing rows.** A wallet can avoid its dummy by handing a paid form straight to an aggregator or a miner. If hidden signers do so, clear signers stand out.
- **Verdicts.** Kinds of account differ in whether an operation succeeds when a member is replaced after a save, when an old reply arrives after a reload and a new draw, when an export is lost, and when an early proof outlives a fee change or a reorganization of the chain.
- **Early proofs** show the kind of signer and the number of debts to whoever holds them, such as the other party to a joint payment, who also sees the wallet's part, its row and new draws. A finisher that holds one sees the transaction before approval, the threshold, the shape of the debts, an old ledger state and repeats. It can release the payment as soon as it sees the reply, sooner than any hidden signer's proof could be ready. In 8,000 random runs of [a model of hosts that follow Fresh](../../code/keys/deferred-authorization-debts/hosts), with ideal proofs, the releases and the repeats of proofs and rows in the mempool, and whether a payer had seen a riding row, differed between kinds only in runs with an early proof.
- **Helpers.** A payer sees how many rows come, and when, which can show its client's kind. It finds the transaction if a repeat puts one of these rows in the mempool. The prover of a link learns the member's public data and the salt of its key word for good, and so can connect its jobs. The one-time key leads it to the transaction. The prover of the last step sees the witness for authority.
- **Insiders.** Members, and whoever records a request or holds the plan, learn the members' kinds and whether a row rode.
- **Time** shows which route a payment took, and with it the kind of account and any refusals, unless every wallet waits as long as the slowest route. That wait cancels the time that we set out to save.
- **A malicious device** can write bits of its choice into a row, and so into the mempool.

It is an open problem to prove that payments look alike apart from such leaks. A proof would also need an indistinguishability theorem for the ledger beneath. Corollary 3 of [the hash-and-signature ledger](../systems/hash-signature-ledger.md) has no thresholds. Theorem 12(c) of [the recursive pruned ledger](../systems/recursive-pruned-ledger.md) has them, for ideal proofs, public memos and no malicious member. Neither covers early proofs.

## 6. Two limits

### Quorums cannot always repeat a real row

Fresh gives up either order whenever a plan is reloaded. The opposite rule would have every wallet repeat its row, real or dummy, whenever it finishes the same plan. The trouble is a quorum that lets one member's row ride, and then finishes a second copy of the plan without that member and without the first form. It cannot reproduce a row that only the absent member can sign.

**Proposition 1 (repeats).** Take two runs from one saved plan, which holds a draw for an uncorrupted member $i$ who has not yet been called. In the first run, the reply of $i$ rides. The second run never calls $i$, and sees nothing that depends on that reply. Then, except with probability $`\varepsilon_{\mathrm{row}}+\varepsilon_{\mathrm{col}}`$, the two forms owe different debts or the second fails Check. By contrast, a sole member's request, carried twice to the same firmware, gives the same row both times.

*Proof.* Carry out the second run alone. By (B3), the plan and the exports give a witness for $L(ak_i,\hat{v})$. An accepted row on the same $k$ gives a witness for $R(\hat{v},f)$, unless there is a collision. Since $i$ was never called, this wins the game of (B1). The last claim holds because devices are functions. ∎

So suppose that a reloaded copy neither sends a new request nor proves anything after the last approval. Then a sole clear signer always repeats its debt, while a quorum with $`t<u`$ need not, and two different debts rule out a sole clear signer. Under Fresh, the copy does one of those two things. The argument is for stateless devices, with each member signing under keys of their own.

With [the twice-shifted key](either-order-under-recursion.md#releasing-a-payment-more-than-once), every signer's row rides and signing is deterministic. Versions on one identifier then share all their signatures or none, if hosts and signers are honest, nothing faults, the keys and the draw stay secret, and a second signature on a signed message is hard to find.

### The link reads the identifier

When keys are rerandomized, the proof does not need to know the identifier of the transaction. To imitate this, have the root of a riding form read only part of the transaction, and have the row by itself determine $\iota$; the party paying the row carries $\iota$ into the paid core. This is enough for a link. A proof that depends on hidden signatures or paid rows, however, must ride in the same shape, under a dummy, and consequently forgets the approved $\iota$. The dummy's creator could rewrite the rest of the transaction and sign the resulting identifier.

One fix is for the step that attaches a dummy to prove that it can sign the approved $\iota$ and nothing else, while looking like any other key. This requires a mercurial commitment, and [the one we build from hash chains](../commitments/hash-chain-binder.md) would put an extra 3,520 bytes in every row. A leak would remain, since one proof seen with two identifiers shows that the account has a sole signer. The alternative is to let every signer's row ride, ensuring that no authority depends on a proof that has read $\iota$. [The twice-shifted key](either-order-under-recursion.md) takes this route, with two rows for each payment and at most two signers.

## 7. Instances and costs

[Our prototype](../../code/keys/deferred-authorization-debts/prototype) builds debts on the [proof system](../recursion/self-verifying-proof-format.md) of the recursive design, using its 81 kB variant. That system is an interactive oracle proof compiled with BLAKE3. Its recursive verifier defers its claims about the constraint matrices to Check. For the hidden signer we use [our 17 kB SPHINCS+C variant](../signing/stateless-hash-signer.md) instead of that design's 29 kB signer, and for the clear signer a shifted lattice key. The prototype folds the claims of lattice leaves together with the others, so value items also rest on Check's evaluation of the lattice matrices. Some hypotheses of Theorem 1, and (B2), are not proved for this instance, as set out below.

### A shifted lattice key

A shifted key is the closest analog of a rerandomized one. The public data is $\pi=\Gamma s_1+s_2$, for one matrix $\Gamma$ that all users share, and $h$ is its high part. A one-time key $v$ is a rounding of $\pi+\Gamma\rho$, with $\rho$ short. The relation $L$ says that $v$ is such a shift, by an equation on $h$ whose remainder absorbs the low part of $\pi$. The device makes a Fiat–Shamir signature with aborts and then shifts it, once, to match $v$. This is the one-message scheme of [either-order signing](either-order-signing.md), which builds on [the lattice key shift](stock-verifier-key-shift.md).

(B1) relies on Module-LWE and SelfTargetMSIS, the problems underlying ML-DSA, with ML-DSA-87 parameters (BKZ block sizes 863 and 909). The signature games are analyzed in [Theorem (opened slots)](either-order-signing.md#forgery-in-the-one-message-scheme) of the page on either-order signing, and in Theorem S(a) of [the signer with device shifts](../signing/device-shift-signer.md). Beyond their bounds, $`\varepsilon_{\mathrm{row}}`$ includes a collision term for $\mathsf{key}$, for $\mathsf{name}$ and for the signer's digest of $\hat{v}$ and $f$. The reductions are not tight, model SHAKE as a random oracle, assume the matrix is uniform, and do not reduce to ML-DSA itself. Because row leaves evaluate SHAKE inside a circuit, invoking (B1) on extracted witnesses requires the random-oracle heuristic in addition to (X). How the leaves prove ring arithmetic is described in Appendix A of [either order under recursion](either-order-under-recursion.md).

On (B2), Theorem S(b) of [the signer with device shifts](../signing/device-shift-signer.md) gives $\delta=2^{-146.7}$ with true randomness, for up to $2^{100}$ keys. This bound is averaged over the matrix and the keys, so it does not establish (B2) per member, nor for a particular fixed matrix. The signer's masks are hashed from $s$ and $\nu$, as (B1) requires, so $\delta$ also takes that theorem's term for seeds, at most $24\,T\,2^{-256}$ for $T$ quantum queries, honest ones included, to the hashes as random oracles. Section 1.2 of that page estimates the probability of a refusal as about $2^{-40}$.

Each row holds a 2,560-byte key, the 32 bytes of $\tau$ and a 4,672-byte signature, for a total of 7,264 bytes. The export is 6 kB.

### A proof made by the device

Symmetric primitives alone can also yield one-time keys, as in the key blinding of [Balumuri, Eaton and Lamontagne](https://eprint.iacr.org/2024/945) and of [Bellebaum](https://eprint.iacr.org/2025/1193): in our form $\hat{v}$ is a hash commitment to $ak$, and the signature is a proof by the device that this commitment opens to the device's key. Circuits compute the hash that such a proof uses, so (B1) and (B2) are then assumptions about the concrete hash. [One signer's proof per payment](../signing/signer-proof-payments.md) works out this signer under rules of its own, to which Theorem 1 does not apply.

### What the signer gains

The proof counts in the table assume a sole signer under Fresh, and leaves are counted. [The prototype](../../code/keys/deferred-authorization-debts/prototype/flows.out) runs each of these sequences with real proofs. The count $2c+3$ leaves out one starting proof that serves everyone, and the counts for a fee are for one group. Each proof in the prototype refers to a specific ledger state, and a proof prepared in advance therefore needs one keyless step to update it if the ledger has moved on. The device's figures are for signing alone, computed twice as a check against faults, on an emulated Cortex-M4. They come from [the hidden signer's page](../signing/stateless-hash-signer.md) and [our firmware for shifted keys](../../code/shared/shifted-key-device). A member of kind W needs both signers on its device.

| | Hidden signer alone | Lattice row |
|-|-|-|
| The proof of authority waits for | approval | identifier, export, firmware's name |
| Proofs after approval: live session, ledger unmoved | 1 | 0 |
| The same: live session, ledger moved | 1 | 1 |
| The same: otherwise | 1 | 3 |
| All proofs for $c$ groups | $2c$ | $2c+2$ or $2c+3$ |
| Proofs to merge two payments | 2 | 5 |
| Proofs to update someone else's form | 1 | 3 |
| Proofs for a first change of fee | 2 | 5 |
| Bytes riding beside the 81 kB proof | 0 | 7,264 |
| Device cycles, in millions | 223 | 16 |
| Device memory | 4.5 kB | 16 kB |
| Reply | 17 kB | 4.7 kB |

So a sole signer whose lattice row rides needs two more proofs in all, or three if its link is proved apart from the value proof, besides any that follow approval. For one group, the first route takes 1.7 times the hidden signer's proving, and we estimate 2.3 times for the second. The signer saves the one step after approval, [about 0.3 s](../../code/keys/deferred-authorization-debts/prototype/times.out), if the ledger has not moved. The recursive design's wallet [delays each release](../systems/recursive-design-specification.md#wallet-and-policy) by 30 s or more, which should hide that step anyway. Without the token, the signer waits for two more proofs than the hidden signer does. If a proof must refer to the newest ledger state, any block mined during approval costs the step again. Two clear signers in [the model of hosts](../../code/keys/deferred-authorization-debts/hosts) wait for two proofs after the last approval, or four after a reload.

### What everyone pays

Once rows may ride, a wallet with only a hidden signer must carry a dummy and go through the same merges. We ran the prototype with lattice rows in turn with one that has the hidden signer alone, on one core of a Xeon Platinum 8375C, and compared [the median times](../../code/keys/deferred-authorization-debts/prototype/times.out). The payments used hidden signers in both, so these are the costs to a user who gains nothing, and they do not include links.

| | With lattice rows, against the hidden signer alone |
|-|-|
| Bytes in the mempool | 7,312 more, or 9% |
| Bytes in a block | 48 more |
| The wallet's proving | 1.08 times as long |
| One recursive step | 1.1 times |
| Check | 1.6 times |
| Merging two payments into an aggregate | 2.4 times |
| Taking one payment to a block | 2.0 times |
| The same for 8 to 16 payments | 1.6 times |

Both sides merge in pairs here. A step that merges many proofs at once lowers the cost of merging and not that of paying rows, so we expect the ratio to rise again for large blocks.

The prototype's hosts keep no tokens and draw from a seeded generator, so Fresh runs with real rows only in [the model of hosts](../../code/keys/deferred-authorization-debts/hosts), which has one group, no spare members and ideal proofs.

## 8. Lean and related work

### What Lean checks

The [Lean development](../../lean/keys/deferred-authorization-debts) comes in two parts. The first states Definitions 2 to 4 in the form this page gives them, for any hash and any set of calls. Its accounts cover the prototype's as well, where $\mathsf{pol}$ and $\mathsf{clr}$ each hash one extra word (fixed in the form given here) and a leaf of kind H has a call under another tag rather than 0. It treats value witnesses, signatures, $L$ and $R$ as arbitrary predicates, to be read as the witnesses that a derivation holds. Check is reduced to the roots and rows it accepts, and (Own) is represented by its conclusion. This part proves Lemma 2 (`root_true`, `item_true`), Corollary 1 (`value_held`), the proof's side of Lemma 1 (`sole_link`, `sole_rides`), and the case analysis of Theorem 1 (`theft`). The case analysis says that, assuming a derivation, clean calls and (Own), a theft exhibits a hidden signature or a linked row for a message that an uncorrupted member never approved. Extraction, the two reductions (which rely on the independence of keys) and the probabilities are argued on paper, as is Proposition 1. With a symbolic hash, the table of Section 3 runs (`table_runs`) and a thief holding one of three seats, in a depth-4 tree like the prototype's, fails (`thief_fails`) unless it forges a row (`forger_wins`). Each of six weakened moves lets the thief spend (`weak_loses`).

The second part models concrete steps on top of the recursive design's, with their ledger states and lists. It proves analogs of Lemma 2 (`derived_paid`), of Corollary 1 (`vleaves`, and `whole_debts_supply` for a chain), and of the case analysis (`Ev.sound`, and `whole_debts` for a chain). These take whole derivations as given, in which no root is made with the simulation trapdoor, and hold if the listed calls are clean. Those for a chain have further hypotheses on identifiers and devices, which [the folder's README](../../lean/keys/deferred-authorization-debts/README.md) lists, and leave out cached value proofs. A toy instance meets the hypotheses of `Ev.sound` (`inst`), and we give no instance for chains. Accounts have the prototype's format; a seat in any other format counts as bad. With BLAKE3, the model's word for a 2-of-3 account of the prototype's devices equals the word that the prototype makes (`same_word`).

The prototype's relations for the steps that count, link, pay and authorize, and for the leaves' lists, are printed from the Lean text, and a check looks for each step's hash wiring in the circuit files. Take files that pass it, with satisfying assignments tied from parent to child. Let Check's own tests pass, and let the signatures, $L$, $R$ and the statements of history proofs hold on the words that the circuits read. Then `checked_ev` gives a derivation that meets the hypothesis of `whole_debts`, unless proof headers collide or the trapdoor's target has a preimage. The check is written in Lean and runs as compiled code, which we trust. It [passes](../../code/keys/deferred-authorization-debts/prototype/checks.out) on the prototype's circuit files, and [the prototype's README](../../code/keys/deferred-authorization-debts/prototype/README.md) says what it covers and how thefts test it. The verifiers inside the circuits, the deferred claims, the lattice constraints, Check's code, hosts and privacy are outside the model.

Two [finite models](../../code/keys/deferred-authorization-debts) in Python search small cases, one for thefts and the other for repeats under Fresh.

### Related work

Sapling and Orchard link a rerandomized key to a hidden one inside the proof, and publish a signature under it, so that the prover never needs the signing key. They also make dummy spends under fresh keys. [Bowe et al.](https://eprint.iacr.org/2018/962) use the same idea to delegate proving in Zexe (their Section 5), and [Gouvêa and Komlo](https://eprint.iacr.org/2024/436) extend it to quorums with Re-Randomized FROST. Rerandomized keys give more than debts do, since a whole quorum can sign late under a link that does not read the identifier. Earlier, [Ben-Sasson et al.](https://eprint.iacr.org/2014/349) had a hidden secret vouch for a one-time key in Zerocash. [Eaton, Stebila and Stracovsky](https://eprint.iacr.org/2021/963) show how to blind a lattice key.

Conditional receipts in zkVMs are a familiar example of a proof conditioned on an open assumption. In [Bünz, Chiesa, Mishra and Spooner](https://eprint.iacr.org/2020/499), accumulation schemes defer checks through recursion.
