# Paying an invoice once by refunding the repeats

Alice approves a payment to Bob, and the wallet then loses its files. The payment is not on chain, but someone may still hold it and have it mined. If Alice pays again, both payments may go through. A wallet that remembers nothing can prevent this by spending an input of the lost payment, which links the two transactions, or by waiting until the lost payment expires. The link-or-wait theorem of [the page on paying once](paying-once.md) shows that on our ledger a lone signer must do one or the other, if it is still to pay. That theorem counts every payment that is mined as money spent.

This page explores what happens if we count *net of refunds*. Let every attempt be mined, but arrange that Bob can draw the amount only once and Alice can take back the rest. All attempts at one invoice create notes of a single hidden *class*. Bob's nullifiers, the values that mark a note as spent, are the same for the whole class, so drawing on one of its notes uses up Bob's right to all of them. Each note also hides a refund key of the account that made it. That key can spend the note by proving, in zero knowledge, that an earlier note of the class is on chain. The first note has nothing earlier to point to, so it stays behind to cover what Bob draws.

Say that the invoice is for 10 coins, and Alice pays it three times, from two accounts of one seed. All three payments are mined, and Bob draws 10. The second and third notes each point to the first, so Alice recovers 20 and is out 10 plus fees. Alice never had to find out whether an earlier attempt was pending, and Bob had no part in the refunds.

The scheme adds eight hash calls to the 290 of a group's circuit, and no bytes to an output or its memo. With ideal proofs and a classical attacker, and up to a break of the hash or a forgery, we prove two things. The scheme creates no value (Theorem 1). And a payer whose approvals are all on one invoice, from accounts whose signing keys stay safe, is out its amount once plus fees, net of refunds, even when the payer's computer lies and the chain forks (Theorem 3). Collecting the refunds takes the viewing keys of all those accounts and whole blocks, and on a ledger without caches it must happen within the age cap. In exchange, a repeat ties up funds for two hours or more, and the payee has to keep history and wait nearly two hours longer than for a plain payment. We also sketch a three-way choice, between two privacy leaks and stuck money, that any such scheme seems to face. We test the rules on small executable models.

## 1. The setting

We add the scheme, as an option for invoices, to [the recursive design](../systems/recursive-design.md), a shielded ledger modeled on [Tachyon](../../01-tachyon.md) that checks sums and signatures inside hash-based proofs. A wallet there has two parts. The *device* holds the seed and signs what the user approves on its screen. The *host* is the untrusted computer that drives the device and makes the proofs. We need the design's *scanning wallet*, which treats its files as a cache and tries to decrypt every transaction's memo, because its device checks the memo before signing. Without our option we call it the *base wallet*, and its payments *plain*.

A transaction's spends and outputs sit in *slots*, four to a *group*. An output of value $v$ publishes a commitment and a nonce,

```math
\mathsf{cm}=H_{\mathsf{cm}}(k,\psi,v),\qquad \psi=H_{\mathsf{pad}}(\rho,s).
```

Each subscript is a separate domain tag. The value $\rho$ is derived from one of the transaction's inputs, its *source*, and this makes $\psi$ unique. In a plain note, $k$ commits to the owner and $s$ is random, but the proof of an output looks inside neither. The commitment becomes a leaf of the note tree. That tree has one subtree per block, in chain order, so a Merkle path gives both a leaf's position and its block height.

An owner is named by $`\mathsf{pk}=H_{\mathsf{pk}}(\mathsf{ak},H_{\mathsf{nk}}(\mathsf{nk}))`$, where $\mathsf{ak}$ fixes the account that must sign and $\mathsf{nk}$ is a nullifier key. So that validators can forget old nullifiers, they change with the *epoch*, a period of $E=4096$ blocks or 3.6 days. A note has a key $\mathsf{mk}$, which gives a *stream* of nullifiers $`\mathsf{nf}_e=H_{\mathsf{nf}}(\mathsf{mk},e)`$. A spend for epoch $e$ shows $`\mathsf{nf}_e`$ and $`\mathsf{nf}_{e+1}`$, and proves the stream absent from every earlier epoch back to the note's creation.

## 2. The construction

This section gives the rules that carry the idea, and Appendix A has the rest.

### Requests and tries

The payee issues a *request*. It holds an address with key $\mathsf{pk}$, the amount $v$, a text that names the payer and the debt, and a 32-byte identifier $\mathsf{id}=(h_0,h_1,m,n,\mathsf{tag})$. The heights $h_0$ and $h_1$ bound the *window* in which the invoice can be paid, and $h_1$ may be left unlimited. The bit $m$ chooses one of two modes, described below. The number $n$ is random, and $\mathsf{tag}$ is a MAC by which the payee recognizes its own request. Let $\mathsf{win}=(h_0,h_1,m)$ and

```math
a=H_{\mathsf{a}}(\mathsf{id},\mathsf{fp},v,H(\mathsf{text}),\mathsf{hr}),\qquad j=H_{\mathsf{j}}(a,\mathsf{pk}),
```

where $\mathsf{fp}$ and $\mathsf{hr}$ are the base wallet's two hashes of the address. The request's class is $(j,\mathsf{win},v)$, and its *fingerprint* is $`\mathsf{fq}=H_{\mathsf{fq}}(a)`$.

The payee's device shows the fingerprint. The payer keeps a copy away from the host, and approves a payment only if the paying device shows the same one in full. This keeps a lying host from putting two attempts into different classes.

We call a payment on a request a *try*. It is an ordinary output that hides the class in $k$, and a refund key $`\mathsf{pk}_0`$ of the paying account in $s$:

```math
k=H_{\mathsf{kt}}(j,\mathsf{win},z),\qquad s=H_{\mathsf{ref}}(r,\mathsf{pk}_0).
```

The value $z$ depends on the mode. The device derives $r$ and $`\mathsf{pk}_0`$ from the account's keys, $\rho$, the slot and the class, so the host has no say in where a refund goes. It also checks that the memo carries, encrypted to the account, what a restored wallet needs to derive them again.

A try's leaf is *good* if its height lies in $[h_0,h_1]$. Two new kinds of spend can open it.

### Claims

The payee draws $v$ by a *claim*, which proves the following.

- **C1–C3.** A commitment $\mathsf{cm}$ opens, through $k$ and $j$, to the $\mathsf{pk}$ of the spender's keys $\mathsf{ak}$ and $\mathsf{nk}$.
- **C4.** The stream has $`\mathsf{mk}=H_{\mathsf{mc}}(\mathsf{nk},a,j,v,\mathsf{win})`$, which depends on neither $\psi$ nor $z$.
- **C5–C7.** A path leads from $\mathsf{cm}$ to the tree's root, and the leaf is good.
- **C8.** The stream is absent from every epoch $f$ with $`\lfloor h_0/E\rfloor\le f<e`$.

The last rule is why the window needs a start. Suppose that the absence proof began at the leaf, as it does for a plain note. Bob could claim in epoch 5, wait for a repeat to be mined in epoch 7, and claim again through the new leaf, whose proof never looks back that far. Leaves that share a stream must share a starting point.

### Refunds

The account that made a try takes it back by a *refund*, which proves the following.

- **B1–B3.** A commitment $\mathsf{cm}$ opens to a class, with $j$ left unopened. Its $\psi$ opens, through $s$, to the $`\mathsf{pk}_0`$ of the spender's keys $\mathsf{ak}$ and $\mathsf{nk}$.
- **B4.** The stream has $`\mathsf{mk}=H_{\mathsf{md}}(\mathsf{nk},\mathsf{ak},r,\psi)`$, so each try has its own.
- **B5.** A path leads from $\mathsf{cm}$ to the root, and gives position $\mathsf{pos}$ and height $h$.
- **B6.** Either the leaf is not good, or the refund *cites* an earlier leaf.
- **B7–B10.** A cited leaf has the same class, so it is $`H_{\mathsf{cm}}(H_{\mathsf{kt}}(j,\mathsf{win},z'),\psi',v)`$. It has a full-length path to the same root, at a position strictly below $\mathsf{pos}$ and a height of at least $h_0$.
- **B11.** The stream is absent from every epoch $f$ with $`\lfloor h/E\rfloor\le f<e`$.

So a try that misses the window can always be refunded, and a good one can be refunded if a good leaf of its class lies below it. Citing a leaf does not spend it, and publishes nothing.

A citation needs a second Merkle path. Every slot already has the wires for one path, and an output leaves them idle. So a refund borrows them from a *lending slot* in its group, one that spends nothing (rule S6).

### Finding a leaf to cite

To cite a leaf, the payer has to know its $z'$. The two modes differ in who does.

In *open* mode, $m=0$, we set $z=\psi$, and claims, refunds and citations all enforce this. Since $\psi$ is public, one account can find its refunds by scanning the chain from $h_0$. But everyone who holds the request can run the same scan and see all its tries.

In *sealed* mode, $m=1$, we derive $z$ from $\psi$ and the key that encrypts the try's memo entry. The payee and the paying account know that key, and other holders of the request do not. The accounts of one seed find each other's tries by pooling their viewing keys. If two unrelated seeds pay the same request, they are out $2v$ between them until the later one gets a *hint* that opens the earlier leaf, which the payee can send.

## 3. What the rules give

We work in the model of [the recursive ledger](../systems/recursive-pruned-ledger.md), and cite its results and those of [the base ledger](../systems/hash-signature-ledger.md) by their common numbering, with the prefix L: Theorem L1 and Lemma L1 are the base ledger's Theorem 1 and Lemma 1. The attacker is classical. It plays all hosts, provers, miners and other payers, sends requests to devices and may corrupt them. Every accepted proof comes with its witness, which is the design's [extraction assumption](../../07-recursion.md), and the transparent pool (the public coins) is ideal. A chain with these witnesses is *witnessed*.

Statements hold *up to a break*, as [the safety statements](../systems/recursive-safety-statements.md) define it: a collision or a preimage of 0 among the listed hash calls, a listed value of all ones where we claim that a spend exists, or a witness that opens the proofs' simulation trapdoor. Those on spending also assume that there is no *forgery* of a signature or of a device's MAC. A request's $\mathsf{tag}$ is keyed by a viewing key, so it is not such a MAC, and no result of this section uses it. The recursive ledger's bound on forgery stands unchanged, because the device's new values come from viewing keys, which the attacker in that bound is given. Only that bound and extraction need the attacker to be classical.

A *run* is a request that passes a device's checks and that its user approves, and an account is *safe* while fewer of its seats than its threshold are lost. The option changes the model in four places.

- A used slot has one of four kinds: spend, claim, refund or output. The first three are *inputs*. An input has a commitment $\mathsf{cm}$, a value, keys $\mathsf{ak}$ and $\mathsf{nk}$, a stream key $\mathsf{mk}$ and a *start*, which is $\lfloor h_0/E\rfloor$ for a claim and the epoch of the leaf otherwise. It shows the pair of a spend, and absence is proved from its start, whether by reads or from a cache. All rules of a claim read one value of $\mathsf{win}$.
- The value statement checks C1–C8, B1–B11 and S1–S7. The list of calls gains theirs, and those of the requests, readers and runs that a statement names.
- A device also makes the checks D1–D10 and P2 of Appendix A.
- Upgrades obey G1 and G2.

A note $(k,\psi,v)$ on the chain, whether an output, a fee change or a mint, is *in the class* $(j,\mathsf{win},v)$ if $k$ is the value of a listed call $`H_{\mathsf{kt}}(j,\mathsf{win},z)`$, with $z=\psi$ when $m=0$. Without a break a note is in at most one class, and a plain note is in none.

### Supply

Two spenders now have rights over one leaf, so the first question is whether they can create money.

**Theorem 1 (supply integrity).** On a witnessed chain:

- (a) every version balances, and every input opens a leaf of the same value from an earlier block;
- (b) no two inputs have the same $\mathsf{mk}$, no two inputs of one kind open the same $\mathsf{cm}$, and no class is claimed twice;
- (c) no $\psi$ and no $\mathsf{cm}$ is made twice, and no transaction is mined twice;
- (d) the lowest good leaf of a class is not refunded;
- (e) the pool balance covers the sum of the credited plain notes with distinct $\mathsf{cm}$, of $v$ for each unclaimed class that has a good leaf, and of $v$ for each unrefunded leaf of a class other than its lowest good leaf.

*Proof.* We follow the proof of Theorem L1, which Theorem L8 carries to the recursive ledger.

*Openings.* Values fix tags and arguments. So the $\mathsf{cm}$ of a claim fixes $(j,\mathsf{win},z,v)$, and $j$ fixes $a$, $\mathsf{pk}$, $\mathsf{ak}$ and $\mathsf{nk}$. A class therefore fixes the $\mathsf{mk}$ of its claims, and that $\mathsf{mk}$ fixes the class. The $\mathsf{cm}$ of a refund fixes its class and $\psi$. In turn $\psi$ fixes $s$, $r$, $`\mathsf{pk}_0`$, $\mathsf{ak}$ and $\mathsf{nk}$, and so $\mathsf{mk}$, which fixes $\psi$. Inputs of different kinds have different $\mathsf{mk}$, and $\alpha$ fixes the kind by S1. The rest of Lemma L2 is unchanged.

*Balance, sources and birth.* Lemma L3(a) holds by S2 and S4. By S3, a source of a version, which the base ledger calls a ground, is now the kind and $\mathsf{cm}$ of an input, or the hash of a transparent input. Lemmas L3(b) and L4 hold with that reading: two versions that share a $\psi$, a descriptor or a digest open one $\mathsf{cm}$ by inputs of one kind, or use the same transparent input. Lemma L5 holds for every input, with the start in place of the birth epoch, and its part (a) holds for a cited leaf too. (Caches state facts about $\mathsf{mk}$ and an interval of epochs, so Lemma L10 holds with the start in place of the birth epoch too.) This gives (a). The proof of Lemma L6 uses only L5(b) and the validator's rules, so it gives the following. If two inputs have the same $\mathsf{mk}$, and the first lies in a block of epoch $y$, then the second has a start above $y$.

*Claims.* Two claims on one class, or with one $\mathsf{mk}$, have the same $\mathsf{mk}$ and the same $h_0$. The first opens a good leaf in an earlier block, so its own block lies above $h_0$, and $y\ge\lfloor h_0/E\rfloor$. That is the start of the second, a contradiction.

*Induction.* We show for the first $n$ versions on the chain that (i) no two inputs of one kind open one $\mathsf{cm}$, and (ii) the notes made have distinct $\psi$. For claims, (i) was just shown. For spends and refunds, take two inputs of one kind on one $\mathsf{cm}$, the first in a block of epoch $y$ and the second in version $n$. They have the same $\mathsf{mk}$. Both paths point to earlier blocks in which the note is made, and by (ii) for $n-1$ versions this is one block. It lies below the block of the first input, so the second has a start of at most $y$, a contradiction. For (ii), pads within version $n$ differ by the validator's test for repeated words, and pads, descriptors and the nonces of mints have different tags. A $\psi$ shared with an earlier version gives a common source, against (i) or the transparent pool's promise. This proves (c). For the rest of (b), two spends or two refunds with one $\mathsf{mk}$ have one $\psi$, so by (c) they open one $\mathsf{cm}$.

*The lowest good leaf.* A leaf that equals a commitment is a note made on the chain, so by (c) it has one position. The descent in the proof of Lemma L1(a) shows that a full-length path climbs from the leaf at the position that its bits spell, in the block and across blocks. So the positions and heights in B5, C5–C7 and B7–B10 are the true ones. S6 ties the lending slot's wires to the refund's, so the group's witness contains one for B1–B11. Let a refund open a good leaf, at height $h\le h_1$. By B6 it cites a leaf at a lower position, so at a height of at most $h$, and of at least $h_0$. That leaf is good, and it is in the same class by B7 and S7. This gives (d).

*Charging.* Charge each spend and each refund to the leaf that it opens, and each claim to the lowest good leaf of its class, which exists because the claim opens a good leaf of the class. Charge the three kinds of right in (e) in the same way. All charges go to notes of equal value. A spend opens $k$ under the tag of plain notes, so spends and plain notes are charged outside all classes. Among these, charges are distinct by (b), and because a credited note is unspent, as in Theorem L1(f). Claims and unclaimed classes are charged to lowest good leaves, one for each class by (b). Refunds and unrefunded leaves are charged to the other leaves of classes by (d), each once by (b). Summing (a) over the chain, the pool balance is the value of all notes made less the value of all inputs. ∎

### Who can spend

A *class of an account* is one whose $j$ is a listed call $`H_{\mathsf{j}}(a,\mathsf{pk})`$ for an address $\mathsf{pk}$ of the account. A *refund leaf of an account* is a leaf in a class whose $\psi$ opens through $s$ to an address $`\mathsf{pk}_0`$ of the account. For statements that a spend exists we take the hypotheses of Theorem L11: a sound table of upgrades, signers that answer correctly, complete proofs and room for another block. We also ask that the rules in force admit a plan with one input of any kind. A start $b$ is *within reach* on a chain if the epoch of its newest anchor is at most $b+K$, for the age cap $K$, or if the rules in force have caches.

**Theorem 2 (who can spend).** Take a witnessed chain without a forgery. For (c) and (d), let the accounts' scans know the transaction's memo format.

- (a) A nullifier of a class's stream is shown only by a claim on that class, and a nullifier of a leaf's refund stream only by a refund of that leaf.
- (b) A claim on a class of a safe account, or a refund of a refund leaf of a safe account, lies in a transaction on which a member's device ran for that account.
- (c) A run on a mined transaction displays the truth, the kind of each input included. The inputs equal the sum of the plain payments and request lines displayed, the account's own notes, the value sent to the transparent pool and the fee, which is within the cap. The account's scan finds its own notes. A request line shown with the fingerprint of a request makes a leaf in that request's class, with the $z$, $r$ and $`\mathsf{pk}_0`$ of D2, D3 and D10.
- (d) Let the request in (c) be for an address of an account, and let the entry's ciphertext be valid under the address's key and give the same shared secret. Then rule P3 accepts the entry. If the leaf is good, the class is unclaimed and its start is within reach, then honest code computes a claim, from the chain, the account's roster and the seeds of a threshold of its seats, that passes the shielded pool's rules alone in the next block.

*Proof.* (a) By its tag, the word is a nullifier of an input, and it fixes $\mathsf{mk}$. The tag of $\mathsf{mk}$ gives the kind. For a claim, $\mathsf{mk}$ fixes the class. For a refund it fixes $\psi$, and so the leaf by Theorem 1(a) and (c).

(b) By C1–C3 or B1–B3, the slot's $\mathsf{ak}$ is the one inside $\mathsf{pk}$ or $`\mathsf{pk}_0`$. The proof of Theorem L9(a) uses nothing else, and one of the seats that it gives is not lost.

(c) The device recomputes each descriptor, each $\alpha$ with its kind and each $\mathsf{cm}$ (D2, D7), and sees the whole bundle (D8). So Theorem L9(b) holds. Own notes are plain (D6), and the record gives the fee note by D5, so the proof of Theorem L10(a) and (c) stands. The fingerprint fixes $a$, which fixes $\mathsf{id}$, $v$ and $\mathsf{fp}$, and $\mathsf{fp}$ fixes $\mathsf{pk}$. So it fixes $(j,\mathsf{win},v)$. The device computed the leaf's $\mathsf{cm}$ from these, with $z=\psi$ if $m=0$, and the prover opened the same $\mathsf{cm}$.

(d) The fingerprint also fixes the address and the memo format. As in Theorem L10(b), each of the payee's tests repeats an equation by which the device computed the entry, and the payee obtains $\mathsf{id}$, $v$, the text, the slot and $\mu$, and from them $a$, $j$ and $z$. Plan the one claim as in Theorem L11(c). By (a) no nullifier of the stream has been shown, so the reads exist and the validator finds no repeat. A version on the chain that showed a word of the plan's outputs would share its source, and so would be a claim on the class. ∎

So a class with a good leaf whose entry a device checked pays the payee $v$, and pays it once by Theorem 1(b). As for plain payments, the condition on the ciphertext is the correctness of the KEM on randomness that the host influences.

### Paying once, net

Fix a request, with class $(j,\mathsf{win},v)$ and fingerprint $\mathsf{fq}$, and a set $\mathcal{A}$ of accounts that are safe in all blocks. They may be single accounts of one seed, or shared accounts with fewer lost seats than their threshold. A *try of* $\mathcal{A}$ is a leaf of the chain made by a request line that was shown with $\mathsf{fq}$ in a run, on the transaction that is mined, for an account of $\mathcal{A}$. The *reader* holds the chain's blocks and the viewing keys of all accounts of $\mathcal{A}$, knows the request's memo format, and follows R1 and R2.

**Theorem 3 (paying once, net).** Take a witnessed chain without a forgery.

- (a) Every version with an input of an account of $\mathcal{A}$ has a run for that account, so its value goes as Theorem 2(c) says.
- (b) For each try of $\mathcal{A}$ other than the lowest good one, the reader finds a witness for B1–B10 at the newest anchor, whatever else is on the chain.
- (c) The pool covers each such try until it is refunded, and only a transaction with a run for its account refunds it. If it is unrefunded and its start is within reach, then honest code computes a refund, from the reader's data, the account's roster and the seeds of a threshold of its seats, that passes the shielded pool's rules alone in the next block. Refunding one try leaves the others refundable.

So if there are $n$ tries of $\mathcal{A}$, they take $nv$, and at least $(n-1)v$ has come back or, while the starts are within reach, can be taken back.

*Proof.* (a) For spends this is Corollary L5(a), and for claims and refunds Theorem 2(b).

(b) Take a try, with its run for an account of $\mathcal{A}$. By Theorem 2(c) the device saw the true memo, descriptors and order of slots. It found in the memo the entry that it computed under the account's $\mathsf{ovk}$ (D4, D9), and a record that opens under $\mathsf{chg}$ to a word that, by D5, is the $\rho$ of the try's group. The reader tries every entry and record of that format under the same keys. Equal keys give equal masks, so it recovers $\mu$, the slot, $\mathsf{id}$, $\mathsf{pk}$, $\mathsf{hr}$, $v$, the text and $\rho$ with no use of the KEM. From them it computes $j$, $z$, $r$ and $`\mathsf{pk}_0`$ as the device did, and R1's test passes. Other entries add candidates, and remove none. The viewing key gives the $\mathsf{ak}$ and $\mathsf{nk}$ of $`\mathsf{pk}_0`$, and the blocks give the path. That is B1–B5, and B6 if the leaf is not good. If it is good, the lowest good try of $\mathcal{A}$ lies below it, in the same class by Theorem 2(c), and the reader has that try's $\psi'$ and $z'$ in the same way.

(c) Such a try is not the lowest good leaf of the class, so Theorem 1(e) covers it. It is a refund leaf of its account, so Theorem 2(a) and (b) apply. Plan the one refund as in Theorem L11(c), where the output that returns the value is the lending slot. As in Theorem 2(d), the stream has not been shown and the outputs cannot have been preempted. A citation needs only that the cited leaf is in the tree, which stays true after that leaf is claimed or refunded. ∎

The theorem is about any one chain, and says nothing of what hosts know. So hosts may lie, lose their files or be cloned, and the chain may fork to any depth. Now suppose that all the users' approvals for a debt are request lines with this fingerprint (rules U1–U3), given in runs for accounts of $\mathcal{A}$, and that a transparent coin of theirs is approved only in a run for an account of $\mathcal{A}$. Then, net of refunds and under the conditions of part (c), the debt costs the accounts together at most $v$ plus fees. The fees are the approved caps and the displayed transparent fees of the tries that are mined and of the transactions that spend the refunds.

Only the fingerprint ties one try to another, and the members of a shared account must agree on it away from the host. Between tries on that request, safety uses no history, no lock on inputs, no value shared on chain and no wait before paying. Collecting the refunds afterwards takes the keys, whole blocks and the approval of each account, and without caches it must happen within the age cap.

The cap is on the summed ages of a group's inputs. It comes to [about 40 years](../../code/wallets/invoice-once/costs.out) for four inputs of one age, and about 160 for the plans of one input in the proofs. A claim ages from $h_0$, so without caches the cap also bounds an unlimited window. Once $h_0$ is too old, the lowest good leaf of an unclaimed class can be neither claimed nor refunded until an upgrade raises the cap or adds caches. As with Theorem L11, the statements that a spend exists are about the model's steps and not about circuits, and the design's wallets keep a whole payment below $K$ reads even with caches.

The bound is on the accounts together, and the host chooses which of them bears $v$. Some payers also give something up. The base wallet aims to have just one payment mined when the host has kept its files, or when a shared account's members agree on an input. Here they too pay once only net. With $N$ members and threshold $t$, of whom $t-1$ are corrupt, each honest member's approval can complete a different try, so one decision to pay can be mined $N-t+1$ times.

### Several payers

Fix a request and a chain. A try is *checked* if it is a try of some account that is safe in all blocks, and meets the condition on the ciphertext in Theorem 2(d).

**Proposition 4 (several payers).** Let the request be for an address of an account that is safe in all blocks, on a witnessed chain without a forgery, with all starts within reach.

- (a) Let the payee give all payers a hint for the lowest good leaf of the class whose entry P3 accepts. Then what the payee has drawn or can draw, together with what the makers of checked tries have refunded or can refund, is at least the value of the checked tries.
- (b) In open mode, every holder of the request finds the lowest good leaf of the class from the blocks alone, and every other checked try is refundable with no hint.

*Proof.* (a) By Theorem 2(d), P3 accepts every checked try. If it accepts no good leaf of the class, then no checked try is good and all are refundable. Otherwise P3 gives the payee $a$, $j$ and $z$ for the hinted leaf. Either the class is claimed, in a run for the payee by Theorem 2(b), or the plan in the proof of Theorem 2(d) claims it through that leaf. That plan uses only $a$, $j$, $z$, the payee's keys and the fact that the leaf is good, so it serves whoever made the leaf. Every good checked try other than that leaf lies above it and can cite it. The proof of Theorem 3(b) and (c) gives the refunds. (b) Each note on the chain has a public $\psi$, so R2's test of $`\mathsf{cm}=H_{\mathsf{cm}}(H_{\mathsf{kt}}(j,\mathsf{win},\psi),\psi,v)`$ finds all leaves of the class, with $z'=\psi'$. The refunds follow as in (a). ∎

So if the payee gives hints, and while the starts are within reach, what stays stuck in a class is at most the value of its leaves that are not checked tries. This bounds only the sum. In sealed mode a malicious payer can go first with a leaf that nobody else can open. The honest payer above it then has a right to a refund and no witness for it, and has paid the invoice once.

### The invoice gets paid

Call a transaction *lost* if it was approved before the host's first try, and some extension of the chain at that time can still mine it.

**Proposition 5 (the invoice gets paid).** Let an honest host hold the request and the viewing keys of $\mathcal{A}$, on a witnessed chain without a forgery and under the hypotheses of Theorem L11. Count the versions of a transaction as one. Suppose that no block is undone, and that each transaction which the host sends is mined, inside the window, unless another that shares a stream with it is mined. Let at most $q$ transactions be lost. Let one account of $\mathcal{A}$ hold usable notes, claims or refunds that fund a try, none of them dust (rule H3), and whose streams no lost transaction spends. Let the user name that account, or name none while it is unshared and $\mathcal{A}$ holds all of the user's unshared accounts. The host makes tries in turn, as pure plans with this one request line from accounts of $\mathcal{A}$, each after the one before has *lost an input*, by sharing a stream with another transaction that was mined. The users approve these and nothing else, and allow the try whenever the host asks about an earlier payment (rule H2). Then a good leaf is in the class after at most $q+1$ tries.

*Proof.* Those inputs are locked at most by earlier tries, and by Theorem 3(a) their streams stay unspent until a try uses them. So by H1 and H3 the host can plan each try. A try that is not mined has lost an input to another transaction, which has a run by Theorem 3(a), since a stream fixes its keys. The earlier tries have each lost an input and cannot be mined, by Theorem 1(b), so that transaction is a lost one. Each is mined at most once, by Theorem 1(c), and it spoils only the try that is outstanding, because the host has read it before it plans another, and picks only unspent inputs, which H4 tests by their streams. ∎

### Tests on models

The proofs take the rules as written. To test the rules themselves, we wrote [three small models](../../code/wallets/invoice-once/) with ideal hashes, signatures, proofs and KEM, in which most rules can be switched off.

- [An exhaustive search](../../code/wallets/invoice-once/search.py) of a ledger with five blocks and up to four transactions visits 3.2 million states, over both modes. No state breaks Theorem 1, lets value be stolen, or blocks an honest claim or refund.
- [A whole wallet with hostile hosts](../../code/wallets/invoice-once/hostile.py) has devices, memos, users, a payee, a stranger who pays too, and forks. In 30,000 random plays, with 86,295 tries mined and a repeat in 15,612 plays, the totals always met Theorems 2 and 3 and Proposition 4.
- [An honest host](../../code/wallets/invoice-once/honest.py) follows H1–H6 through retries and corrections, with either forks or lost files. Section 6 reports on its 30,000 plays.

Of 82 single changes to the rules, 76 raise an alarm, two of them only in [plays aimed at them](../../code/wallets/invoice-once/aimed.out). Five of the other six are backed by a second rule, and with both removed an alarm is raised: $a$ and $j$ in C4 back each other, as do D8 and the user's check of the account, while U2 backs the request bit of D2. The sixth is S7's clause on refunds. The proof of Theorem 1 uses it to put every refund in a class, but the statements, we argue, hold without it, as the maker of a leaf outside every class could then reclaim its value, with the refund charged to that leaf. A change to a wallet model gets 5,000 plays, and the latest alarm came in play 1,189, so a rarer fault could pass unseen.

The models have one group per transaction, and epochs of two or four blocks. They do not express caches, the age cap, upgrades, the counting of signers, encodings, privacy, the birthday in P1, P4 and P5, or rules S1, S5, D7, D9, P6, H7 and H8.

### Privacy

**Question 6 (privacy).** The payee sees all tries, even those that are never mined. Observers see the number of groups, the memo's format and any inputs that two transactions share. Provers and holders of viewing keys see more, as do holders of an open request. On honest hosts, are retries, payers, claims and refunds otherwise hidden, in the privacy games of the two ledgers? Rules H7 and H8 are written for this: a host lays out every plan in the same way whatever the kinds of its inputs, and chooses expiry and anchor without regard to the window.

## 4. A three-way choice

Open mode shows the tries to whoever holds the request, and sealed mode can leave a second payer's money stuck. Could a better scheme avoid both?

Consider any scheme with the following properties. Validity is checked without keys, and anyone can extend a private copy of the chain. No value is created or taken from its owner. Once a try is mined, the payee can draw $v$. Tries with disjoint inputs can be mined in either order. Two tries from one seed cost it $v$, net. Only the payee and the payers hold secrets that bear on the tries. The payee is *silent*: it sends no hints, and in the runs that we consider it has not yet drawn or done anything else on chain. Call two payers *strangers* if they share no secret, and call value *stuck* if no one party can take it unaided.

**Statement 7 (three-way choice, informal).** Let two strangers pay one request of a silent payee in such a scheme, with no earlier try on chain. Let their wallets be drawn independently from one distribution that anyone can sample. Then at least one of these holds.

1. The payee can test whether two tries come from one seed.
2. Value is stuck.
3. Anyone who holds the request and enough funds can test whether a transaction is the first try on it.

*Proof sketch.* Two tries put in $2v$. When they come from one seed, that seed recovers $v$, so the payee can draw only $v$. If the payee can draw more when they come from strangers, it has the first test. Otherwise the second $v$ is stuck, or a payer, or anyone who holds the request, can take some of it unaided.

In that last case, take a private copy of the chain from before the suspect transaction, with no try on it. A holder of the request makes a try of its own, from a wallet drawn like the strangers'. It mines this try and the suspect on that chain, in random order. If the suspect is not a try, the holder finds nothing to take, because the payee can draw the only $v$ that was put in. If it is a try, then either any holder can take something, or one of the two payers can. The two wallets and their order are exchangeable, so at least half the time that payer is the holder. ∎

We conjecture that, in a formal game, the probabilities of the three cases sum to at least 1, and that probability $p$ for the third gives the tester advantage $p/2$.

Two accounts of one seed share that seed. But if their keys are derived apart by a PRF, and they use no common secret in paying, they cannot be told from strangers whose wallets are drawn independently, so the statement applies to them. If they are to pay once between them, with each finding its refunds alone, the third case is forced. That is open mode. Sealed mode escapes it by pooling keys, and falls under the second until a hint comes. The first case arises if the payer's device derives the identifier itself, from a key of its own and a label for the debt, so that strangers pay into different classes. The payee can then test whether two customers share a key, and a retry with a renewed window or a changed label pays twice. Section 3 does not cover such a scheme, and its safety is open.

**Question 8 (the payee's history).** In our scheme a payee who looks at one output alone cannot tell a first try from a repeat, and a claim depends on the chain's history from $h_0$. Must this be so in every such scheme, and at what cost?

## 5. What it costs

[A script](../../code/wallets/invoice-once/costs.py) computes the figures of this section from the design's specification.

**Every payment.** A slot has to hold the hash calls of its costliest kind. A spend takes 68, of which 57 are its path, with 25 levels within a block and 32 across blocks. A claim or a refund takes 70, and an output that lends its slot takes 66. With 18 calls outside the slots, a group takes 298 calls, against 290 without the option. The count leaves out the constraints that select among the kinds, and the [history proof](../short-proofs/recursive-inner-proofs.md), which shows the group's streams absent from earlier epochs and takes 2,797 more calls to verify. The memo does not grow, because the new values replace old ones (rules D4 and D5). The option needs its own circuit and its own memo format.

**Waiting.** Wallets treat a block as final when it is 100 deep, and claims and refunds become usable 103 to 110 blocks after their leaf (rule H5). That is 92 blocks, or nearly two hours, later than a plain note, and the payee waits this long even on an invoice that is paid just once. A repeat holds $v$ for over two hours, and until an honest host has scanned with all the keys, which nothing bounds. By comparison, a lost plain payment is finally expired 140 to 147 blocks after it was planned, or three hours, during which the payee may go unpaid.

**History.** However recent its leaf, a claim proves absence from every epoch that has closed since $h_0$. The proof reads the *epoch trees*, which are sorted Merkle trees of each closed epoch's published values. At 500 payments per block, the most that the design relays, and four 32-byte values per payment, a payee who keeps these values stores 27 GB per year. Keeping only the paths takes 1.6 kB per epoch, or 162 kB per year, for each outstanding request.

**Open scans.** Looking for a leaf to cite reads five pairs of values per payment, or 320 of its [2,272 bytes](../systems/daily-reads.md). At the same rate, that is 184 MB per day of the window for each request.

## 6. Where it stops

**It protects one request.** A new amount, text, address or number is a new class, and is paid again. So is a debt that was first approved as a plain payment. Here the option can do worse than the base wallet, which starts each payment from its oldest note, so that a retry after lost files tends to collide with the first attempt. Tries draw their inputs at random instead. If the funds split into $f$ sets that each cover the amount, then after lost files a try on a corrected request misses the earlier try's inputs with probability about $1-1/f$, and both can be mined. In [our model](../../code/wallets/invoice-once/honest.py), whose accounts hold a few notes, it missed them in 528 of 865 cases.

**The request must survive.** A retry needs funds for both tries, and the request itself, [1,768 bytes](../../code/wallets/invoice-once/costs.py) with a text of 64. The payee can rebuild the request from its seed, given the fields and the exact text. If those are lost too, a debt with an unlimited window cannot safely be paid until the request's memo format is retired.

**A deadline brings back the wait.** An invoice that quotes a price needs a finite window, or the payer holds a free option for life. After $h_1$ the payee can issue a new request only once it is final that the old one went unpaid. That relies on an honest host at the payee, and on no final block being undone.

**Links move.** Two tries from one account can draw a common input, which links them. A host that kept its files avoids this only while the earlier try is live and funds are not short. After lost files the probability is about $1/f$, and in the model it happened in 892 of 2,207 cases. And a try that is never mined is linked to whatever next spends its inputs, which on a host that kept its files is the account's next payment. We claim no privacy against lying hosts, clones or malicious members of a shared account.

**State moves to the payee,** who needs books and the history since $h_0$. "Paid" means that the request is funded, and does not say by whom. A viewer who starts scanning late, or a payee with lost books and a lying server, can credit a repeat as a new payment, which costs the payer only a fee. A payee's host can also hand one request to many payers, and $v$ is still drawn only once. Returns and cancellations need some other mechanism.

**Plain payments need care beside it.** A host must let tries on one request ignore each other while still keeping plain retries safe, and the theorems do not cover plain payments. The host rules of Appendix A are written for this. In the model's 30,000 plays, the host either keeps its files and sees forks above the final depth, or loses them on a chain without forks, and the user declines whenever the host asks. A host that kept its files never paid a plain debt or a corrected request twice. Hosts that lost them paid 117 debts twice, of the 67,516 plain debts in all plays, and only where the base wallet does: at one of the two attempts, the oldest input was locked or an owed plan's input led. Whether the rules keep the base wallet's guarantees in general is an open problem.

## 7. Alternatives and related work

Simpler remedies need no new circuit. Approvals can expire, and a payment can carry a key to which the payee returns any surplus. Or the user can keep, away from the host, the name that the device shows for one input, and approve only payments that list it. Two such payments are never both mined, by Corollary L5(c). That costs nothing, but it works from one account and links the attempts. What our scheme adds is that a repeat approved through a lying host can be undone later, across accounts, with no help from the payee and no deadline but the age cap.

Overpaying and recovering the excess is also the idea of Boomerang, by [Bagaria, Neu and Tse](https://arxiv.org/abs/1910.01834), which sends redundant partial payments through a network of payment channels. There a payee who overdraws reveals a secret that lets the payer revert the transfer, whereas here overdrawing is invalid. [Eckey, Faust, Hostáková and Roos](https://eprint.iacr.org/2020/555) describe Boomerang and compare it with their own way of splitting payments. They name Spear, by Rahimpour and Khabbazian (AFT 2021), as a faster variant of it. [Kiayias et al.](https://eprint.iacr.org/2026/217) meet our problem in light clients, where a server that holds back a signed transaction leaves the user to wait or risk paying twice.

On payment requests more broadly, [Do et al.](https://eprint.iacr.org/2021/1012) found and repaired a way for a merchant to charge twice through retries in the W3C Web Payment APIs. There a payment identifier lets a handler that has seen it detect duplicates. Our class plays a similar part, with the chain as the memory, but a repeat is refunded and not refused. [McCorry, Shahandashti and Hao](https://eprint.iacr.org/2016/024) give attacks on refunds in Bitcoin's payment protocol, with a repair, and [Qian et al.](https://eprint.iacr.org/2026/2038) analyze Lightning's BOLT 12 from request to receipt.

## Appendix A. The remaining rules

These rules amend three parts of Appendix A of [the design's specification](../systems/recursive-design-specification.md): §7 on the device, "Memo", and "Wallet and policy". Whatever they do not change stands.

We need some terms. A transaction, or *bundle*, commits to each group by a *descriptor* and pays its fee from a *fee note*, whose remainder is the *fee change*. A memo has an *entry* for each payee and a *record* for the payer's change, and $\mathsf{par}$ names its format. An account's incoming, outgoing and change keys are $\mathsf{ik}$, $\mathsf{ovk}$ and $\mathsf{chg}$. An address has an *index*, which is *public* if it can be given out and *inner* if it is for the account's own use. The device shows each output as a *line*, and a *request line* is a try. A *plan* is a payment laid out for approval, and a *row* is a past payment that the wallet lists. A wallet scans from its *birthday*, and *final* means over 100 blocks deep.

### Encoding, ledger and circuit

- **T1–T5** are the definitions of Section 2. In $\mathsf{id}$ the heights take 4 bytes each, $m$ and $n$ together take 8, and $\mathsf{tag}$ takes 16. An unlimited window has $h_1=2^{32}-1$. A request also names $\mathsf{par}$. A leaf belongs to a class only if its opening obeys S7.
- **T6.** A plan is *pure* if it has a request line and pays others in no other way: no plain line to another's address, no transparent payout, no other transparent output that the device does not show as kept by the account, no note minted from transparent funds, no value sent from the shielded pool to the transparent one, and no change that the device cannot show as kept by the account. The device shows whether a plan is pure.
- **G1.** Leaves rank by position. Upgrades keep this rank, both new kinds of spend, $E$ and every domain tag.
- **G2.** A retired memo format is never listed again.
- **S1.** A slot's hidden digest is $`\alpha=H_{\mathsf{kind}}(\theta,\mathsf{cm})`$, with a fresh $\theta$ and one domain tag for each of spend, output, claim and refund.
- **S2.** Claims and refunds count $+v$ in the balance.
- **S3.** $`\rho=H_{\mathsf{rho},\mathsf{kind}}(\tau,g)`$, where $\tau$ is fresh and $g$ is the $\mathsf{cm}$ of an input of that kind or, as before, the hash $u$ of a transparent input.
- **S4.** A cited leaf is no source, publishes nothing, and enters no sum or descriptor.
- **S5.** The circuit checks that $`h_0,h_1<2^{32}`$ and that $m$ is a bit, so $\mathsf{win}$ has one decoding. The hash of C4 reads $v$ and $\mathsf{win}$ from one word, in separate fixed fields, and the design's range check on $v$ gives that word one decoding too.
- **S6.** Every refund has its own lending slot in its group, which spends nothing. That slot computes the refund's $\psi$ from $s$ and checks B7–B10, on wires apart from those of its output. It is tied to the refund by $j$, $s$, $\psi$, $\mathsf{win}$, $v$ and $\mathsf{pos}$.
- **S7.** If $m=0$, then $z=\psi$ in claims and refunds, and $z'=\psi'$ in citations.

Rule C8 holds however absence is proved, whether directly, from a cache or through a service.

### The paying device

- **D1.** A request line has its own page, with $\mathsf{fq}$, $v$, the window and the text. It is never shown as plain, or as kept by the account.
- **D2.** From the request, the device recomputes $\mathsf{hr}$, $\mathsf{fp}$, $a$, $j$, $k$ and $\mathsf{cm}$. A request line must go to a public index with the request bit (P1), and a plain line must not.
- **D3.** The value $r$ and the index of $`\mathsf{pk}_0`$ are $`\mathsf{PRF}_{\mathsf{chg}}(\mathsf{par},\rho,\mathsf{place},j,\mathsf{win},v)`$, where $\rho$ is the descriptor's and $\mathsf{place}$ numbers the slot. The key $`\mathsf{pk}_0`$ is that inner address of the enrolled account, as authenticated by its enrollment tag, and never one under the host's one-time key. The device recomputes $s$ and $\psi$.
- **D4.** The entry carries $\mathsf{id}$ in place of its random value. It opens for the payee to $(\mathsf{id},\mathsf{pk},v,\mathsf{text},\mathsf{place})$, and under $\mathsf{ovk}$ to these and $\mathsf{hr}$.
- **D5.** The record opens under $\mathsf{chg}$ and starts with a $\rho$, which every group with a request line must use. This replaces the fee note's randomness, which becomes $`\mathsf{PRF}_{\mathsf{chg}}(\mathsf{par},\rho)`$. Request lines occur only in a memo format of their own, all of whose payments follow this rule.
- **D6.** Change, payments to self, the fee note and padding outputs are plain notes.
- **D7.** The device recomputes each input's $\mathsf{cm}$ from $(k,\psi,v)$. Both $\alpha$ and the input's displayed name depend on the kind of spend, and the page of inputs shows the refunds.
- **D8.** The device signs only whole bundles, and allows a request line only if the fee note shows as kept by the account.
- **D9.** The mask that lets the sender recover the entry's key $\mu$ also hashes the bundle's last descriptor. The mask on the text hashes the ciphertext's digest with $`H_{\mathsf{y}}(\mathsf{id},\mathsf{pk})`$ if $m=0$, and with $`\xi=H_{\mathsf{x}}(\mu,\psi)`$ if $m=1$.
- **D10.** If $m=1$, then $`z=H_{\mathsf{z}}(\xi)`$. The KEM's randomness then hashes $(\mathsf{ovk},\mathsf{fp},a,\psi,\mathsf{place})$ and not $\mathsf{cm}$, which depends on it. The device recomputes $z$, and provers get $z$ but never $\xi$. A plan therefore fixes its slots first, then $\tau$, and then the values of D3, D10 and D5.

### The paying user

- **U1.** Approve only if $\mathsf{fq}$ is the one held for this debt, as the payee's device showed it, and the text names this payer and debt. The base wallet's checks stay: the pages match the intended payment one to one, and the fee cap, transparent fee, deadline and number of groups (by H7) are at most as meant. A payment with no shielded input must show the account meant, but a pure plan may come from any of the user's unshared accounts if none was named. Members of a shared account agree away from the host on the list of fingerprints for a pure plan, and on an input's name for any other.
- **U2.** Never pay a debt that a request names by a plain or transparent payment. If one was already approved, make no try until it is finally expired and unmined, as seen in whole blocks by an honest host with that account's viewing key.
- **U3.** A request names one debt. A debt has one request, unless an honest payee issues another under P7.

### The payee

- **P1.** For each debt, $n$ is fresh, uniform and secret, and the text names the order. The host derives $n$ by hashing $\mathsf{ik}$, a fresh value, $\mathsf{par}$, $v$, the text, $\mathsf{win}$ and the chain's tip. The MAC is $`\mathsf{tag}=\mathsf{PRF}_{\mathsf{ik}}(\mathsf{par},\mathsf{fp},\mathsf{win},n,v,H(\mathsf{text}))`$. The address's index is the public index of $`\mathsf{PRF}_{\mathsf{ik}}(\mathsf{par},\mathsf{win},n,v,H(\mathsf{text}))`$, with bit 119 set. This *request bit* exists only in public indices of the new memo format, where ordinary addresses clear it. The height $h_0$ is at most one above the last final block, and at most 100 below the birthday.
- **P2.** The payee's device recomputes $\mathsf{tag}$, the index and the address, and shows $\mathsf{fq}$, $\mathsf{win}$, $n$, $v$ and the text. Its user reads the window against a height learned away from the host, and refuses a new request whose $h_0$ breaks P1. The user keeps these fields and $\mathsf{par}$, so that the seed can rebuild the request.
- **P3.** An entry is accepted if it opens and its output's $\mathsf{cm}$ recomputes. The plain, open and sealed readings always all run, and of the last two only the one that matches the $m$ in $\mathsf{id}$ counts. Receipts at inner indices are always plain.
- **P4.** The balance counts a class once, if it has a good leaf and the epoch trees show its stream unspent from $\lfloor h_0/E\rfloor$ on, the epochs before the first entry read included. This test runs only if $\mathsf{tag}$ and the index recompute. Otherwise the leaf is *listed apart*: it is never credited, and is tested or spent only on the user's word. So are classes with $h_0$ more than 100 below the birthday, and plain leaves at a request's index.
- **P5.** A class is credited once, under its $\mathsf{id}$, exactly when $\mathsf{tag}$ and the index recompute, $h_0$ is at most 100 below the birthday, and it has a final good leaf. The credited set is stored with the scan position, and rebuilt from the birthday.
- **P6.** Viewers apply P3 and P5 by class. Disclosing $(\mathsf{id},\mathsf{pk},\mathsf{hr})$, with $\xi$ if $m=1$, proves the request funded exactly when $\mathsf{cm}$ recomputes on a final good leaf and the recomputed $\mathsf{fq}$ is the one held. Proving delivery also takes the base wallet's delivery test.
- **P7.** An old debt gets a new $\mathsf{id}$ only after $h_1$, or the retirement of the request's memo format, is final with no good leaf, listed apart or not. An honest host must have read whole blocks from $h_0$, whatever its birthday.

### Restoring a payer

- **R1.** The wallet reads every transaction whose record opens, even if its inputs are unreadable or its fee change is zero. Entries opened under $\mathsf{ovk}$ give $\mathsf{id}$, $\mathsf{pk}$, $\mathsf{hr}$, $\mathsf{fp}$, $v$, the text and $z$. A leaf is the account's own exactly when D3 recomputes.
- **R2.** An own leaf is refundable if it is not good, or if a lower good leaf of its class is found. The wallet looks among the rows of all accounts that it views, and among hints. A hint is $(\psi',z')$ with the lower part of a path, and is tested on the wallet's own tree. If $m=0$, it also tests every published pair, fee change and minted note from $h_0$ up to its own leaf's height.
- **R3.** A refund counts in the balance, once per leaf, when the leaf is final and its stream is unspent. The refund stream of every own leaf is tested, whether or not it was found refundable, and a spend of it counts as an own input.
- **R4.** A row says "paid" only for a final good leaf of the account's own, in a transaction that spends something of its own. If the transaction does not, the row is marked unapproved.

### The paying host

Theorem 3 holds for any host. Rules H1–H6 serve Proposition 5, and keep plain payments safe beside requests. Rules H7 and H8 serve privacy. In the base wallet a *live* plan, one that can still be sent, locks its inputs. A stored, unpaid plan is *owed* until it is finally expired, unless it is signed and live and the user's order to pay it still stands. To a retry, or to a new payment to the same address, it is always owed, unless H1 exempts it. A plan *meets* another if it spends one of its inputs.

- **H1 (exemption and locks).** For a pure plan, the stored pure plans with the same list of fingerprints are *exempt*: they are not owed to it, and the base rules on retries, waits and stale orders pass over them. No others are exempt. A retry of an exempt plan is built as a first payment, with fresh randomness. Apart from H2 and the base rules on plans that are not exempt, no search for an earlier try on a request, in rows, chain or mempool, refuses or delays an approval. Every live plan locks its inputs, except against a plan to which it is owed, and no lock holds an input that is needed to meet an owed plan. The locks of exempt plans fall when funds are short, and only then.
- **H2 (owed plans).** A plan, pure or not, meets all owed plans of its account, even once its amount is covered, or the user is asked. The user is also asked if a plan has a request line while another account has an owed plan, or if a payment that this one replaced has been mined. This rule comes before the fresh builds and the locks of H1.
- **H3 (picks).** After the inputs that H2 needs, a pure plan takes one funding set drawn at random from a disjoint family. The family is formed greedily from the largest usable inputs of any kind, account by account, and spans the user's unshared accounts if none is named. It leaves out *dust*, which is worth at most four times the least fee of one unit, and the sets that need more groups than another set of the family. The draw hashes the host's key $\mathsf{hk}$, a fresh value, $\mathsf{par}$, each request's $a$, the candidates and the tip. Any other plan with a payee or a transparent payout takes the oldest unlocked input of any kind that H6 allows and that is not dust, even when owed inputs cover the amount.
- **H4 (streams).** A plan's inputs have distinct streams, and it has at most one line per class. Locks, owed plans, meeting and the test for spent inputs compare streams, since two leaves of a class share one.
- **H5 (dates).** A refund of a leaf at height $h$ counts as a note of height $h+92$, and so does a claim, from the lowest good leaf read. These dates decide which inputs are usable and which is oldest, with ties broken by position. So an input becomes usable only once its leaf is final, and is then newer than the notes already in use.
- **H6 (sweeps).** A plan that is not pure, and has a payee or a transparent payout, may spend a refund only if its leaf is not good, or lies above a good leaf among its own account's rows, whichever leaf it cites. Other refunds come to light at times that the chain does not fix. So they, and leaves listed apart, are first paid to the account itself, in a plan that obeys H2.
- **H7 (layout).** A plan has the fewest groups that satisfy both the base rule and S6. One random slot per group is reserved, in every plan. Outputs with entries take the reserved slots of random groups, and the change takes a random other slot. Inputs are dealt evenly over the remaining unreserved slots, whatever their kind, and overflow into unused reserved ones. Refunds take those input slots where S6 holds. The plan's randomness also hashes the kinds of its inputs, and takes $a$ as a try's seed.
- **H8 (time).** A transaction's expiry, last epoch and anchor (the state of the chain that its proof refers to) never depend on the window.
