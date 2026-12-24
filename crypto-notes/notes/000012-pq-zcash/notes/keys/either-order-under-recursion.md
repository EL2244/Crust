# Signing and proving in either order under recursion, with a key shifted twice

In Tachyon, Zcash's proposed next protocol, a wallet can make its proof before or after the user approves the payment. The signature sits beside the proof, under a rerandomized key, and neither reads the other. Our [recursive design](../systems/recursive-design-specification.md) checks sums and signatures inside hash-based proofs that anyone can merge, and so it gives that freedom up: a proof that hides a signature has to wait for it. This page wins the freedom back, with a signing device that holds only a seed, draws no randomness, keeps no count and proves nothing.

We borrow the approach from curves. The wallet's computer gives a lattice public key a random shift and proves that the shifted key belongs to the account. The device signs under the shifted key, and the signature is sent openly. At the parameters of ML-DSA-87, which we use here, a key and its signature fill 7.2 kB, versus 96 bytes in Tachyon. ([List rejection](list-rejection-signature.md) takes 2.9 kB on lattices of our own.) Recursion helps here. The first party to merge the transaction proves the signature valid and then discards it, so no block ever contains it. [A companion page](either-order-signing.md) applies this to a fixed stack of proofs, and the present page to recursion with no bound on depth.

This page adds a second shift, known from work on blinding lattice keys. Thanks to it, a shifted key can sign arbitrarily many messages, so the wallet's proofs need not know the message. An unmerged transaction then carries an extra 14.5 kB with its 81 kB proof, a payment can have no more than two signers, and in a prototype the first merge takes twice as long.

Modeling hashes as ideal and queryable in superposition, and the matrix as uniform, we give paper proofs of three properties. They speak of the *host*, the wallet's computer; of the *plan*, its saved layout of a payment, from which it may *release* several transactions; and of the *link*, its proof that a shifted key belongs to a seat of the account.

- **Spend authority.** Under Module-LWE and SelfTargetMSIS at the parameters of ML-DSA-87, and given the proofs' witnesses, no spend from an honest account passes without a quorum's approval, with malicious members counted as approving.
- **Hiding.** Under Module-LWE, with an honest host, and while the plan, the link's witness and the requests stay secret, shifted keys and signatures conceal their owner, with no limit on the number of messages.
- **All or none.** With Module-SIS added to the assumptions, if the host and the signers are honest and the keys, the plan and the requests stay secret, two releases of one plan on one message have either all of their signatures in common or none.

All three assume fault-free devices whose every build runs this signer, and the first and third assume that a build's name determines its code. The step to a ledger is for classical attackers, correct circuits and validators that compute every public input themselves (Appendix A), and takes two main assumptions. Witnesses can be extracted from recursive proofs of any depth, even beside signing devices. And the three properties survive when SHAKE instantiates the ideal hash and expands the matrix, and the proofs travel beside the shifted keys and their signatures.

## What a free order buys

A wallet has two parts. The *device* holds the seed, shows the payment to the user and, on approval, sends a *reply*. The *host* is an untrusted computer that drives the device and makes the proofs. It lays a payment out as a *plan*, which it saves. What an approval covers is the *sighash*, a digest of the transaction.

We call each proof a *step*, whether or not it verifies others. Each proof refers to a recent state of the ledger, its *anchor*. With further steps anyone can merge transactions into an *aggregate*, *lift* a proof to a newer anchor, or *cut* part of a merge away, leaving a digest. Our *baseline* is the 81 kB variant of the recursive design. Its device makes a hash-based signature, and one step, of about 0.3 s in a prototype, follows approval and hides that signature.

The baseline already has much of what [signing and proving in either order](../../goals.md#r6) is good for. Its device never proves. The *value proof*, which shows that the payment's sums are right, can be made while the user is still looking at the device. And until the payment expires, its fee and its anchor can change without a new signature.

Two flows are missing. A signed payment cannot be assembled and sent without a prover. And a payment cannot be signed again, say with a corrected memo, without being proved again. Those two flows are the prize. The 0.3 s matters less, since the wallet delays each release by 30 s or more to mask timing, and that should hide the step anyway.

## A key shifted twice

We work in the ring of ML-DSA, $`R_q=\mathbb{Z}_q[X]/(X^{256}+1)`$ with $q=8380417$. All keys share one public matrix $A\in R_q^{8\times 7}$, and for a pair of vectors $x=(x_1,x_2)$ we write $f(x)=Ax_1+x_2$. As in ML-DSA-87, a secret key $s$ has coefficients in $[-2,2]$ and its public key is $t=f(s)$. The device gives the host an *export*, once: 6 kB that hold $t$ and a secret for the two to share, but no signing key.

### Why shift twice

Start with a single shift. The *one-message key* of [the companion page](either-order-signing.md) draws a wide vector $r$, with coefficients as large as 4,096, and publishes the top bits of $t+Ar$. The device signs under $s$ much as in ML-DSA, with a response $z$ to a challenge $c$. It then adds $cr$, so that the signature verifies under the shifted key.

The trouble is that $z+cr$ is centered on $cr$. Each signature is a noisy look at $r$, and whoever learned $r$ could undo the shift and recognize the account. Hiding is proved for just one signature under each shifted key. A device that keeps no count enforces that limit by deriving $r$ from the message. So the proof that ties the shifted key to the account has to wait for the message, and signing again means proving again.

The way out is to make $r$ harmless. Before the wide shift we add a narrow one, $a$, drawn like a fresh secret key. The sum $s+a$ is still short, so the device can sign under it directly, and rejection sampling hides it as it would hide any secret key. Now suppose that an observer collects signatures, works out $r$ and undoes the wide shift. They arrive at $t+f(a)$, which under Module-LWE looks like an unrelated key.

[Eaton, Stebila and Stracovsky](https://eprint.iacr.org/2021/963) blind a variant of Dilithium with this same narrow shift, and [Connell et al.](https://eprint.iacr.org/2026/453) rerandomize ML-DSA with it. Our proof of hiding needs no other shift. The wide shift is retained from the one-message key to give both keys the same link equation. It has a second use: the host can try shifts until the rounding falls in range, keeping the same narrow shift throughout.

### The scheme

For each plan the host picks secret randomness, the *draw*. From the export and the draw, and never from the sighash, host and device both derive $a$, distributed as $s$, and $r$, with coefficients in $[-4094,4093]$. They shift twice and round:

```math
t'=t+f(a),\qquad t'+Ar=2^{13}t_1+e.
```

The shifted key is $t_1$, and $e$ is the remainder. We call a shifted key with its signature a *row*.

**The host links.** An account is a threshold and a list of keys, and a position in that list is a *seat*. A *single signer* is an account's only member, and a *quorum* is a set of members that meets the threshold. Write $`t=2^{11}h+t_{lo}`$; a seat holds a salted hash of the top bits $h$. The host's *link* is a proof that, for the $h$ at some seat of the spending account, it knows short $`r^{*}`$ and $`e^{*}`$ with

```math
2^{13}t_1+e^{*}=2^{11}h+Ar^{*}.
```

Both shifts fit into this one equation, with $`r^{*}=r+a_1`$ and $`e^{*}=e-t_{lo}-a_2`$. The link reads neither the sighash nor the signature. The dependence runs the other way: the sighash covers a hash of the shifted keys.

**The device signs** a digest $\mu$, which binds the shifted key and the sighash, by running ML-DSA's loop under $x=s+a$. In each trial it derives a mask $y$ with coefficients in $(-\gamma,\gamma]$, where $\gamma=3\cdot 2^{17}$. It takes the high bits $w_1$ of $Ay$ and the challenge $c=H(\mu,w_1)$, and computes $z=y+cx_1$ and $v=Ay-cx_2$. It tries again unless the coefficients of $z$ are smaller than $\gamma-240$ and those of the low part of $v$ are smaller than $\gamma_2-240$, where $\gamma_2=261888$ as in ML-DSA-87. It then adds the wide shift, $z'=z+cr$. Last, it checks the verifier's bounds below, which the worst case exceeds. If they fail, with a probability that we estimate at $2^{-40}$, it refuses and the host makes a new plan.

**Anyone verifies** that $`\Vert z'\Vert_{\infty}\le 523657`$ and $`\Vert u\Vert_{\infty}\le 392960`$ in

```math
Az'-c\,2^{13}t_1=2\gamma_2w_1+u,\qquad c=H(\mu,w_1).
```

For an honest signature the left side is $v+ce$, so $u$ is the low part of $v$ plus $ce$. Appendix B has the full scheme.

### What signatures reveal

One coordinate shows how rejection works. Let the mask be uniform on $-9,\ldots,10$, add a secret term between $-2$ and $2$, and keep the sum only if it lies between $-7$ and $7$. Whatever the secret term is, each of those 15 sums comes from exactly one of the 20 masks. So the sum is kept three times in four, and it is then uniform.

In the scheme the secret term is $cx$. The challenge has 60 nonzero coefficients, each $\pm 1$, and $`\Vert x\Vert_{\infty}\le 4`$. So $`\Vert cx\Vert_{\infty}\le 240`$, which is why the margin is 240, twice that of ML-DSA-87. With uniform masks, a $z$ that passes its test is uniform on its box. The rest of a trial can be computed without $x$, because $v=Az-ct'$ and the tests read only $z$, $v$, $c$, $r$ and $e$. So the distribution of a trial's outcome depends on the key and its shifts only through $(t',r)$. This is exact, and it holds for any number of messages (Appendix B). Signing takes about 20 trials on average, against about 4 in ML-DSA-87.

Hiding follows. The rows involve $a$ only by way of $t'$, and Module-LWE lets us swap $t'$ for a uniform value, after which nothing remaining depends on the key. Rows under one key are then indistinguishable from rows under any other, even for a party holding all the seeds. The bound is in Theorem (hiding) of Appendix B. Its Module-LWE term grows in proportion to the number of shifted keys, regardless of how many messages each one signs.

The theorem assumes ideal hashes, a uniformly random matrix, and plans whose draw and link witness are kept secret. It is about the rows: hiding the link is the proof system's job. It makes no claim about any particular fixed matrix, and we assume that it remains true with SHAKE and with the proofs beside the rows. Hiding also brings a new dependency. The baseline reveals no signature at all, whereas here the rows are public, so keeping their signer hidden hinges on Module-LWE.

### Forgery

The attacker to worry about is the host, which knows $t$ and both shifts. The link is what ties it down. Suppose that it produces a row on a digest $\mu$ for which the device never ran, together with a witness for the link. Substituting the link's equation into the verifier's removes $t_1$:

```math
f\bigl(z'-cr^{*},\;c(e^{*}+t_{lo})-u\bigr)-ct=2\gamma_2w_1.
```

This is a forgery under the long-term key $t$, with a longer response. Once Module-LWE has replaced $t$ by a uniform value, it is a solution to SelfTargetMSIS, the variant of Module-SIS, involving the hash, on which ML-DSA rests. What matters is its norm. The link keeps $`r^{*}`$ within 4,096, and handling many keys on one matrix adds 2 to that, so the norm is at most

```math
523657+60\cdot 4098=769537.
```

That is exactly the bound stated for ML-DSA-87. The scheme uses all the room there is.

Theorem (forgery) in Appendix B makes this precise. It holds *given witnesses*, meaning that the attacker hands over the witness that a proof would hide. The matrix is uniform, and the hashes are random oracles that the attacker may query in superposition. SelfTargetMSIS is read with the challenge computed in two layers, as ML-DSA computes it: a hash gives a short seed, which is then expanded to $c$. [Note 000007](../../../000007-verified-ml-dsa/README.md#the-hash-assumptions) relates this form to the one with a single oracle. The reduction is to the two lattice problems, and not to the unforgeability of ML-DSA itself.

The losses are those of Theorem (opened slots) in Appendix E of [the companion page](either-order-signing.md). There a device has 256 *slots* for keys, and an attacker who takes its seed opens them all. With $2^{30}$ slots in all, $j$ of them opened, the bound loses a factor of $2^{33.4}$ on Module-LWE and about $5.4(j+2)$ on SelfTargetMSIS. [We compute](../../code/keys/either-order-under-recursion/parameters.py) the second factor as $2^{10.5}$ once one device is opened, and $2^{20.4}$ after a thousand. The bound also has additive terms, and the one for guessing a 256-bit seed reaches 1 at $2^{108.7}$ quantum queries.

The lattice problems are taken at the size of a reduction that runs all honest parties and answers all $Q$ oracle queries. That size is about the attacker's if queries are classical or, as [Kiltz, Lyubashevsky and Schaffner](https://eprint.iacr.org/2017/916) note, if the reduction has a random oracle of its own. In the second case it also needs quantum RAM for the points that it programs. Without such an oracle, it simulates quantum queries exactly by $2Q$-wise independent functions, at about $4Q^2$ multiplications in a large field (K6 of [the toolkit for quantum oracles](../quantum-proofs/quantum-oracle-kit.md#k6-reductions)). Model the advantage against Module-LWE as time divided by $2^{229}$, the [quantum core-SVP cost](../../conventions.md#block-sizes) for ML-DSA-87, and count a multiplication as one step. Then the Module-LWE term reaches 1 at $2^{96.8}$ quantum queries, before the term for seeds. The companion page charges one step for each bit of the field, which moves this to about $2^{90}$.

Theorem (accounts) extends the result from signatures to accounts, adding terms for collisions and for the device's enrollment tags. If the links in a transaction open an honest account and the rows verify under the linked keys, then a threshold of its seats are each malicious or have approved the sighash. For random functions, the term for collisions of 256-bit words [reaches 1](../../code/keys/either-order-signing/bounds.out) at about $2^{128}$ classical or $2^{85}$ quantum queries, and so before the quantum figures above. On a ledger, the witnesses are obtained by extraction under the assumptions of Appendix A, and those assumptions yield no bit count. A separate result covers the baseline's device: an approved payment does what the device's screen showed. This is Theorem 6 in Appendix D of [the recursive design's specification](../systems/recursive-design-specification.md).

### From the mempool to the block

A valid transaction spends from one account and carries two rows. If the account needs only one signature, the host fills the other row with a *dummy*, made by the same code from a throw-away key. Actions come in *groups* of four, and one approval covers a run of groups, its *range*. Here the range is the whole transaction, so two rows serve however many actions it has.

Validators check the rows outside the circuit. The first merger proves that they verify and drops them, and all that they leave on chain is 32 bytes per group.

Two rows cap the threshold at two, and a third row would add 7.2 kB to the transactions of all users. These choices are made once. A seat must have room for the lattice key from genesis, and we expect, without a proof, that the cap cannot be raised later.

The value proof, the link and the approval can happen in any of the six orders, since each of them looks only at the plan and the exports. All six run in [a prototype](../../code/keys/either-order-under-recursion/prototype) with real proofs, for one signer and for two signers of three. They also run through a saved file in [a model of the hosts](../../code/keys/either-order-under-recursion/hosts), which has [our signer](../../code/shared/shifted-keys) and ideal proofs. In the prototype the wallet spends 1.16 times as long proving overall as the baseline does, and a transaction takes 1.5 times as long to check. Mergers see a larger slowdown: 2.0 times the baseline to merge two payments, and 3.4 times to gather 64 into a block.

It falls to validators to compute all of the proof's public inputs from the transaction body, as the proof's verifier cannot detect a mismatch between the two. A validator that took the sighash as the sender supplied it would accept a body with a different memo or different transparent outputs, paired with the proof and rows of an approved payment. The prototype runs this theft, on an unmerged payment and in a block. In the model of the hosts, a validator that takes the link's inputs from the sender accepts a victim's value proof beside a thief's link. Supply integrity, the guarantee that no value is created, can be kept independent of the circuits for ring arithmetic, though doing so calls for two measures in the steps that verify those circuits (Appendix A).

### Releasing a payment more than once

A payment may be released several times on one sighash, with a newer anchor or, in a *fee bump*, a higher fee. We call each release a *version*. Rows are public, so an observer can compare versions. If one row stayed the same while the other changed, that would say something about who had made each.

So signing is deterministic, for dummies too. Each *build* of the firmware is named by the digest of its code. Beside the key, the parameters and the sighash, $\mu$ hashes one value that covers the builds of all the signers. If no code changes, both rows repeat. If any does, $\mu$ changes for both rows, and so do both signatures.

Proposition (all or none), proved in Appendix B, says that if the host and the signers are honest, nothing faults, and the keys and the draw stay secret, then two versions on one sighash have either all of their signatures in common or none. The secrecy is important, because a holder of the plan can sign a dummy again. For the proof to work, finding a second signature on an already signed message has to be hard. If the hashes are ideal, this follows from the bound on forgery combined with Module-SIS, within the norm stated for ML-DSA-87's strong unforgeability, and for SHAKE we assume it. Planning on the host needs fresh randomness but no live session: the host can save its plan, stop, and finish from the file when the reply arrives. In 4,000 random schedules of the model of the hosts, with rollbacks, updates and new memos, no two versions shared just one row.

Relays have to pass on rows that they have seen before. A rule against repeated rows would censor fee bumps.

### Beside Tachyon's flow

Both missing flows are back. After approval the host only assembles, as long as it releases the payment in time. A payment expires, and [the recursive design's rules](../systems/recursive-design-specification.md) leave the host 33 to 40 blocks from planning by default, after which it needs a new plan and a new approval. A user can also choose a *long approval*, which stays valid for days. That choice shows in the transaction, and may cost one step, which needs no key, to lift the proof. Before release, a new memo costs new approvals, and new firmware costs a trip to the device and up to three approvals. Neither costs a wallet proof. The recursive design's own wallet uses less of this freedom, since it makes a new plan for a new memo.

A new plan, memo or build asks the user to approve again, and the device remembers nothing. The user can tell a retry from a second payment only by comparing the names of the inputs, which the screen shows (§7 in Appendix A of that specification).

Several things remain short of Tachyon's flow.

- The proofs wait until the quorum is chosen and one host holds its exports. Approval also waits for the host that plans, and for the names of the signers' builds. If a signer drops out, the host makes a new plan.
- A transaction that is signed again falls out of any aggregate that had merged it.
- Whoever proves the link sees the account's long-term public key, so a hired prover can tell which of its jobs come from one account.

### What observers learn

A hidden signature hides how it was made. Once rows are public and proofs are handed around before approval, observers have more to compare, and most of what they can learn is *custody*: how an account's keys are held, or what its threshold is.

- **Anyone** knows that a transaction spends from one account with at most two signers, and sees its timing.
- **Someone who sees two releases** on the same notes learns from new signatures on one sighash that some signer's code changed. The host's code counts only where there is a dummy, so an update shows custody once the host has lost the rows that it kept. In the model of the hosts, after such a loss and an update of the host, the rows of one signer change and those of two signers repeat. Loading an older file, losing the sealing key or receiving a forged report of a device's build each causes that loss. The same shows when another program finishes the plan. New shifted keys show a new plan, which before the first has expired suggests that a signer dropped out, and so that the account is shared.
- **Insiders** learn more. Whoever assembles the transaction sees the threshold, and whoever records a request sees the build. A request, a link's witness or a plan file ties its shifted keys to the account for good. Members, and whoever else holds the draw, can sign the dummy again and so make further versions. If plan files are protected by a key that comes from the viewing key, all holders of the viewing key can read and write them. A proof handed out before approval can be finished at the moment of approval by a holder who also reads the replies.

We do not know whether an observer's full view can be simulated from its view in the recursive design, given which rows repeat.

### Faults and malicious devices

Determinism has a well-known drawback. A host is free to replay a request, and the device will then carry out the same run again. The differential fault attacks of [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355) target this situation. If a fault alters one polynomial of the mask in the accepted trial and the trial passes anyway, the outcome is a second valid row. That row has a new challenge $\bar{c}$, but six of the seven polynomials of its mask are unchanged. In those six polynomials the two responses differ by $(c-\bar{c})(x_1+r)$, which exposes the matching polynomials of $x_1+r$ whenever $c-\bar{c}$ is invertible. The problem that remains is a Module-LWE instance of rank 1 instead of 7. The host knows both shifts, which means that anything it learns about $x_1+r$ it has also learned about $s_1$. In the model of the hosts, a fault in one coefficient of that mask always led to a second valid row, and gave six polynomials of $s_1$ in 1,164 of 8,000 runs. Computing the signature twice and comparing stopped this single fault.

It does not stop all of them. We injected [one fault a run](../../code/shared/shifted-key-device/fault_runs.out) into our firmware on an emulator. When the firmware computes once, moving one coefficient of $Ay$ in the accepted trial gave a second valid row, and with it all of $s_1$, in 46 of 100 runs. When it computes twice, no skipped instruction and no flipped bit of memory or of a register that we tried gave a second valid row. But one well-placed skip, or one flipped bit of the reply's address or length, sends the seed. A jump to the code that sends the reply gives four of the seven polynomials of $s_1$. Resetting the seed's bits, one in each run, reads it in 256 runs. A skip that lasts through all trials gives $s_1$ from a single valid row.

Someone other than the host who sees both rows learns just as much about $x_1+r$, the secret behind that shifted key. That secret is enough to sign, and as the link takes no sighash as input, the exposure is not limited to one message.

- With the secret behind one row, whoever holds the wallet's proof and the other row can complete a version that the signer declined.
- With the secrets behind both rows, a holder of the wallet's proof can sign any sighash on the same groups, and so change anything that the groups' words do not fix. For an account with one signer, the draw gives the second secret.
- The same two secrets take other notes of the account, once those are linked to the same shifted keys. An honest host does that if it is fed a plan with edited groups, since it proves before anyone approves. So can whoever holds the ring proof inside the link, the account's openings and the nullifier key.
- With the link's witness, the secret behind one row gives $`s_1=(x_1+r)-r^{*}`$. Its holder can shift the key afresh, link it and sign, so the seat is lost for good. Once a threshold of seats is lost, the nullifier key and the notes' openings spend any note of the account.

The model of the hosts runs these thefts with the secrets handed over, apart from the reuse of a ring proof. They are why our theorems assume that no faults occur. Since rows are public, a malicious device can also use one to exfiltrate its seed.

### Duties of the host

Our bound on theft allows any host, but an honest one has state to protect. To *seal* is to encrypt and authenticate.

- **Seal the exports,** at rest and on the way from the device. Someone who can write to a stored export can read it: they clear one bit, see whether the host can still link, and restore the bit. An export opens its seat, and together with a request it gives both shifts.
- **Seal the plans.** Groups, draw, builds, words and rows are sealed together, and new groups get a new draw. Hiding and the repeat rule need the draw to stay secret, and an edited plan leads to the third theft above. Requests carry the draw, so they travel sealed too.
- **Sign as a device does.** A host signs when it makes a dummy or holds a member's key. It computes each signature twice and compares the results. For a member's key it treats a plan file as a request, subject to the same checks and approval as any other, because someone else may have planted it. Funds depend on this rule. If a plan spends no note, a key of the host fills the signer's row, and that row needs the user's approval too. Only the single use of its transparent input keeps such a plan from being mined again under another memo.

The sealing key is new state for a host. Losing it costs a new export from each device, on approval, and the plans in progress, as in a restore. A copy of it opens the exports and the plans. Sealing does not stop a rollback: a plan that was signed and then canceled can still be released from an older file until it expires.

## Costs

In the table, $c$ denotes the number of groups, and step counts include the proofs of links and rows. Each time is a median, as a multiple of the corresponding baseline time, with [both designs run in turn](../../code/keys/either-order-under-recursion/prototype/times.out) on one core of a Xeon Platinum 8375C.

| | Baseline | Twice-shifted key |
| --- | --- | --- |
| Proof in the mempool, bytes | [80,864](../../code/recursion/self-verifying-proof-format/levels.out) | [80,912](../../code/keys/either-order-under-recursion/prototype/flows.out) |
| Rows, bytes | 0 | 14,496 |
| Block proof, bytes | 59,840 | 59,888 |
| Added on chain, bytes per group | 0 | 32 |
| Wallet's steps in all | $2c$ | $2c+1$ |
| Steps after approval | 1 | 0 |
| Steps for a fee bump | 2 | 3 |
| Steps to merge two payments | 2 | 4 |
| Steps to take one into a block | 2 | 4 |
| Time of the wallet's proving | 1 | 1.16 |
| Time to check a transaction | 1 | 1.5 |
| Time to check a block of one payment | 1 | 1.45 |
| Time to merge two payments | 1 | 2.0 |
| Time to take one payment into a block | 1 | 1.95 |
| Time to take 64 payments into a block | 1 | 3.4 |

The times are for payments with one group and one signer. They leave out the draw and the dummy's signature, which the host computes twice. In [our signer](../../code/shared/shifted-keys/times.out) a draw takes 1.4 ms a row and a signature 2.1 ms. An aggregate lists two words for each transaction, so the steps that edit and combine lists handle half as many as in the baseline. The [largest block that we ran](../../code/keys/either-order-under-recursion/prototype/flows.out) has 86 payments, and the largest that we timed has 64. We take a busy block to have 500.

If an anchor has grown too old and the payment has not yet expired, one extra step is needed after approval. It is a linking step that links nothing, and it runs on a ring proof for throw-away keys, made once. The counts $2c$ and $2c+1$ hold up to 16 groups, the most that one step authorizes or links. A fee bump takes two steps if the host keeps the ring proof inside the link. That proof does not hide its witness, so it is sealed with the plan.

### Other signers

The table below compares the key with four other signers for the same design. Its figures are for a payment with one signer and four actions, and each option also carries a proof of 81 kB. Tachyon's wallet proofs wait for nothing but the plan, and its signatures are 64 bytes long.

| Option | The wallet's proofs wait for | In the clear, kB | Most signers | Reply, kB | Device, million cycles |
| --- | --- | --- | --- | --- | --- |
| Baseline | approval | 0 | 16 | 29 | 317 |
| **Twice-shifted key** | export | 14.5 | 2 | 4.7 | 51 |
| [One-message key under a debt](deferred-authorization-debts.md) | export, sighash, firmware | 7.3 | 16 | 4.7 | 25 |
| [One signer's proof per payment](../signing/signer-proof-payments.md) | public key, sighash | 11.6 | 16 | 11.6 | 94 |
| [Hidden ML-DSA-87](../signing/stock-mldsa-proof.md) | approval | 0 | 16 | 7.3 | 66 |

A debt lets the proof assert that the transaction is valid once a named key has signed, and one row sent openly then settles the debt. That halves the extra bytes and raises the limit on signers to 16. The link, however, has to know the message, and the free order is open only to an account with one signer. Signing on the device with a small hash-based proof, which avoids lattices altogether, has the same two limits. There the device proves, and spend authority assumes that its proof is unforgeable with the real hash.

Hidden ML-DSA-87 makes the reply shorter without freeing the order. Its device needs randomness and runs the algorithms of FIPS 204 in our own code, and the circuit caps rejection sampling more tightly than the standard allows. Spend authority then rests on ML-DSA-87 and on the circuits for ring arithmetic. This signer too is chosen at genesis, and its seats hold no twice-shifted key, so a chain has one or the other.

The *many-message key* of [the companion page](either-order-signing.md) also frees the link from the sighash, with one wide shift and a signer whose signatures barely depend on it. Its rows take 16.0 kB for each group, where the twice-shifted key's two rows serve all groups. Its device needs randomness, and two signers must take part in one live session. [Its page](rerandomisable-lattice-signatures.md) proves unforgeability against classical attackers, given witnesses, from Module-LWE and from Module-SIS at parameters of our own (Theorem 9). Its rows hide their key statistically, for true randomness and all but a small fraction of matrices (Theorem 5), while seeded randomness and the proofs hide only from bounded observers. Under recursion the step from forgery to theft is open for this key.

For one group, any option that frees the order sends 7 to 16 kB in the clear and slows merging. All users bear that cost, whether or not they want the free order, as transactions are meant to look the same. The baseline adds no bytes, and its spend authority assumes nothing beyond hashes and extraction.

The cycle counts are means on an emulated Cortex-M4, for whole firmware with the device's checks. [Our firmware for the two shifted keys](../../code/shared/shifted-key-device) computes every trial twice and runs in 16 kB of memory, for payments of up to 12 groups in our tests. Its checks are those of the baseline's device: for the twice-shifted key it rebuilds the baseline's message in place of $\phi$ (Appendix B), without the shifted keys' hash in the sighash. Its two means are for the expected number of trials, from costs fitted to the runs. The 99th percentile for the twice-shifted key is 175 million cycles. The baseline's figure is from [its signer's page](../signing/recursive-hash-signer.md), and the last two are from the pages linked in the table.

## Related work

Zcash's Sapling and Orchard authorize spends in the way that we imitate, with a proof that links a rerandomized key to a hidden one and a signature in the clear. [Bowe et al.](https://eprint.iacr.org/2018/962) use the same pattern in Zexe to delegate proving, and [Gouvêa and Komlo](https://eprint.iacr.org/2024/436) extend it to quorums with rerandomized FROST. With curves the link reads no sighash, and a quorum of any size makes one signature. The twice-shifted key recovers the first of these properties.

The closest work on the signer is by [Connell et al.](https://eprint.iacr.org/2026/453), who build a private group system for Signal from signatures with rerandomizable keys. Their Section 6 shifts an ML-DSA secret by a second one from the same distribution, and doubles the rejection margin. They observe that the shifted key looks uniform under Module-LWE, and that subtracting the shift turns a forgery into one under the original key. That is our narrow shift, and the shape of both our arguments.

The shift itself is older. [Eaton, Stebila and Stracovsky](https://eprint.iacr.org/2021/963) (Section 4 and Appendix A) blind Dilithium-QROM in this way for Tor, with one matrix for the whole network, a margin that covers twice the secret, and unlinkability from Module-LWE. They derive the shift from the public key and an epoch, so it hides the key only from those who do not know that public key. [Alkeilani Alkadri et al.](https://eprint.iacr.org/2020/1149) add a fresh Gaussian secret to the key of a lattice Fiat–Shamir signature, for deterministic wallets, and prove unforgeability for shifts that are drawn honestly. Here the narrow shift is combined with the wide shift and a link proof, with the norms worked out for a host that chooses its own shifts.

## Appendix A. Assumptions and open questions

Everything that we say about theft or supply integrity under recursion assumes *extraction*: from an accepted proof of any depth, an extractor recovers the witnesses beneath it, even though the attacker can also call signing devices. The devices matter, as [Fiore and Nitulescu](https://eprint.iacr.org/2016/112) show that extraction can fail beside some signing oracles. [Chapter 7](../../07-recursion.md) explains why recursive designs assume this.

The proofs are sized for at least 132 bits of soundness per round, with ideal challenges. That figure uses our polynomial-multiplier test, Theorem 1 of [testing Reed–Solomon rows with polynomial multipliers](../short-proofs/reed-solomon-polynomial-multipliers.md), and our [opening tests for folded codes](../short-proofs/folded-tower-openings.md). Published coding theorems alone give a weaker guarantee for the same protocols (Section 6 of that last page). The recursive design's proofs get 31 to 43 bits per round by unique decoding, or 38 to 43 with results that reach the Johnson bound, and the wallet proofs of its bounded-depth variant get about 39. [Chapter 6](../../06-short-proofs.md) has the background.

### Ring arithmetic in the proofs

The link and the proof of a row check equations over $R_q$, while the proof system works over a binary field. A *lane* is the part of a proof that checks this ring arithmetic, on bits that sit in a *region* of bit constraints. Lemma 8, Corollary 2 and Lemma 10 of [the product lane](../signing/product-lane-signature-proof.md) lead from the lane's constraints to integer equations, congruences and ranges. Lemma 9 there puts these together into a ring equation, for a key that is held already transformed. [Our ring proofs](../../code/shared/ring-proofs) vary its constraints. The key is transformed inside the lane and gives the bases, the transform of $c$ gives the 23-bit strings by one more congruence, and the digits of the right side join the equations for the matrix. Each constraint still has one of the forms of Corollary 2. So the proof that a solution gives the ring equation carries over, as long as the exponents keep to the bounds of Lemma 8, which the circuit builder asserts over all values of the bits.

Theorem I in Appendix G of [the standard-parts design](../systems/standard-parts-design.md) proves round-by-round knowledge soundness for a proof with a region and a lane, in any *shape*, or choice of sizes and options, that its Section G.1 allows. It rests on the correlated-agreement bound of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) (Theorem 5.12). Pinned shapes also need Theorem 1 of [the seeded polynomial pin](../short-proofs/seeded-polynomial-pin.md), and wide shapes need Theorem W of [the wide aggregation level](../short-proofs/wide-aggregation-level.md).

We use the theorem with one change of layout. A proof of several links or rows interleaves $2^k$ copies of the constraints for one, so its region starts at block $2^k$ and not at the second block. The theorem allows any fixed matrices, and its proof does not use where the region starts. The region's matrices are those of one copy times the identity on $k$ bits. So a claim on them is a claim on one copy's matrix times a factor $\mathrm{eq}$ on those bits, which the verifier computes, and one matrix serves every $k$.

Theorem I takes four *matrix claims* to be true. These are evaluations of the circuit's fixed matrices, which a recursive verifier passes on instead of computing. Each recursive step *folds* its children's claims into new ones at a single random point, and in the end a validator evaluates the matrices there, outside the circuit. The ring circuits bring matrices of their own, so the fold has to handle several, of different sizes. It pads the smaller ones with zeros, using the fact that in characteristic 2 the factor $1+x_b$ is 1 at $x_b=0$ and 0 at $x_b=1$. Below, a tilde marks a multilinear extension.

**Lemma (fold with several matrices).** Let $`M_0,\ldots,M_{\nu}`$ be tables over a finite field $\mathbb{F}$ of characteristic 2, with $M_i$ indexed by the first $n_i\le L$ bits. Fix $k$ claims, each of the form $\langle u,M_i\rangle=v$. Batch them with distinct powers of one random challenge, all of exponent below $k$, and let $U_i$ be the batched weight vector on $M_i$. Starting from the batch of the claimed values, run $L$ rounds of sumcheck on

```math
G=\sum_i\tilde{U}_i\tilde{M}_i\prod_{b>n_i}(1+x_b),
```

ending at a point $r$. The prover then sends values $y_i$, and the verifier checks that the last claim of the sumcheck equals

```math
\sum_iy_i\,\tilde{U}_i(r)\prod_{b>n_i}(1+r_b).
```

If one of the $k$ claims is false and the check passes, then $`y_i\ne\tilde{M}_i(r)`$ for some $i$, except with error $(k-1)/\vert\mathbb{F}\vert$ in the batching round and $2/\vert\mathbb{F}\vert$ in each round of the sumcheck.

*Proof.* $G$ has degree at most 2 in each variable, and its sum over the cube is the batch of the true values. If a claim is false, the difference between the claimed and the true batch is a nonzero polynomial of degree below $k$ in the challenge. So, outside the stated errors, the sumcheck starts from a false claim and ends with a last claim other than $G(r)$. But with the true values $`y_i=\tilde{M}_i(r)`$, the verifier's expression is $G(r)$. ∎

The special case of two tables is Lemma 2V of [the hash-node design](../systems/hash-node-design.md). These results concern a protocol. That an implementation satisfies their hypotheses is assumed, as stated below.

**Assumption (lane).**

1. Only the proofs of links and rows have ring constraints. Each has one region, fixed by the circuit digest (the hash that fixes the circuits and the verifier). Its constraints have the forms and bounds above, and Theorem I, with the layout above, covers its shape.
2. The implemented verifier runs that protocol, both outside and inside the circuit.
3. A parent step hashes each matrix claim, with everything that defines it, before the fold's first challenge. It folds as in the lemma, in one sumcheck or in the two described below, and carries every value on. Validators evaluate every matrix outside the circuit.
4. For each such proof in a derivation, the assumed extractor outputs values that satisfy all its constraints.

### Keeping the ring code away from the supply

Call the proofs of links and rows *ring proofs*, and all others *ordinary*. The last check of the fold is a single equation, so a cheating prover can move a false claim into any $y_i$ of nonzero weight. A false claim about the circuits that guard value can thus be moved onto a matrix of the ring proofs, where only the code that evaluates those matrices can catch it. A forged ring proof can also have any public input, and a step that passed this word on unopened could be made to assert that a value proof exists. Two measures close these routes.

- *Split the fold.* Batch the *main claims*, those that ordinary children leave on the ordinary circuits' matrices, to one value. Batch all other claims to a second value, including every claim of a ring proof. Run a sumcheck for each on the same challenges, and make both last checks.
- *Type the outputs.* A step that verifies a ring proof opens its public input in its own constraints, and uses the contents only in link facts and row facts (Appendix B), which are hashed under tags of their own.

[The page on lattice signers](../systems/recursive-lattice-authority.md) sets out the split fold, with its costs and a test on a model. Lemma (split fold) there shows that the first sumcheck alone makes the main claims true, outside a small set of bad challenges, provided that the folded value on the ordinary circuits' matrices is true.

**Proposition (split and typed).** Let ring proofs verify no other proof, and be accepted only in slots of their own. Let every ordinary step bind its output and folded values in its header, run the verifier on each ordinary child, and have typed outputs. Let it hash its main claims and any pads before the fold's first challenge, and run the first sumcheck with its last check. Let facts about value arise only in value proofs, which are ordinary. Let validators accept only ordinary proofs, and evaluate their claims on the ordinary circuits' matrices correctly. Take an accepted proof, and let extraction work step by step: for each ordinary step whose own claims and first folded value are true, it gives a witness that satisfies the step's circuit, whatever the second folded value is. Suppose that no fold has a bad challenge, that no witness holds the [simulation trapdoor](../../08-zero-knowledge.md), and that the hash calls have no collision and no output 0. Then every fact about value that the validator accepts has a witness, whatever the ring proofs, their verifier, the second sumcheck and the evaluation of their matrices accept.

*Proof.* The root's own claims and first folded value are true, since the validator evaluates them. If this holds for a step, then its extracted witness satisfies its circuit, and by part (a) of Lemma (split fold) its main claims are true. These are the claims and first folded values of its ordinary children. So every ordinary step's constraints hold, with the public inputs of ring proofs as free words. By typing, a free word reaches a step's output only inside a link fact or a row fact. A word opens under one tag only, so neither is a fact about value, or a list that holds one. A fact about value at the root can therefore be followed down through the steps that pass it on, as in Section 3 of [the supplement on relations](../recursion/self-verifying-proof-relations.md), and ends at a value proof. ∎

The prototype has both measures. Against a validator that does not evaluate the ring matrices, [five planted ways of minting](../../code/keys/either-order-under-recursion/prototype/attacks.out) all succeed with neither measure, three with the split fold alone, two with typed outputs alone, and none with both. Typing alone stops three only because this cheating prover gives up at a step whose own constraints fail. Spend authority still rests on the ring code: a forged link steals from that validator in all four cases.

### From accounts to the ledger

Call it *theft* if a block spends a note of an honest account, although fewer than a threshold of its seats are malicious or approved the sighash. Beside extraction and Assumption (lane), we assume the following.

- The account game of Appendix B cannot be won when SHAKE and the ledger's hash replace the oracles and the matrix is expanded from a public seed, for fresh device seeds. The proof of a row computes SHAKE in a circuit, so this is a use of the random-oracle heuristic beside extraction itself.
- The constraints of the ring circuits and of the steps above them express the relations of Appendix B.
- Validators compute every public input from the transaction's body.
- A consensus branch has one parameter set.
- A build's name determines its code, each trial takes a fixed time, and nothing faults. (The prototype's devices use a constant as the name.)

Extraction then yields the link relation for every group of an accepted transaction, as well as the row relation. The value proof opens the word of a spending group to the account that owns the note, and, absent a collision, the link opens it to the same account. Hence any theft by a classical attacker needs a failure to extract (which includes a bad challenge in a fold), a collision, a preimage of 0, a preimage for the simulation trapdoor, or a win of the account game.

An open question is whether the recursive design's theorems on the safety of accepted blocks and on the device's screen (Theorems 5(c) and 6 of [its specification](../systems/recursive-design-specification.md)) extend to these circuits, together with its wallet's guarantees against loss and paying twice.

## Appendix B. The twice-shifted key

### What the proofs assert

Two things that are made independently have to be joined: the link, which knows the account but not the sighash, and the rows, which sign the sighash but do not show the account. They meet at a hash of the shifted keys.

The recursive design encodes what a proof asserts in 256-bit hashes, which we call *words*. Let $kd_n$ be the hash of the shifted key of row $n$, together with the identifier $pid$ of the parameter set, and let $kw$ be the hash of $kd_0$ and $kd_1$. The sighash $m$ covers one extra word per group, which is $kw$ for group 0 and zero for the others. Beside its facts about value, the wallet's proof asserts one *link fact* per group. That fact hashes the group's word $`\mathsf{A}_j`$, its number $j$, the word of the group before it and the extra word, and no sighash.

That the rows verify is the *row fact*. It is a hash of $kw$ and $\phi$, where $\phi$ is the word by which the recursive design asserts authority over group 0, and which contains the sighash. An unmerged transaction carries the rows themselves, and validators check that their keys hash to its $kw$. Aggregates and blocks carry the row fact, proved.

### The link

A seat holds the salted hash of $h$ beside a second word, as in the two-word leaf of [the recursive design's specification](../systems/recursive-design-specification.md) (Appendix A there). The link asks for $`r^{*}`$ with coefficients in $[-4096,4095]$ and $`e^{*}`$ with coefficients in $[-5120,5119]$, such that

```math
2^{13}t_1+e^{*}=2^{11}h+Ar^{*}.
```

An honest host has $`r^{*}=r+a_1`$ and $`e^{*}=e-t_{lo}-a_2`$. These are in range because $r$ and $e$ are kept within $[-4094,4093]$, while $`\Vert a\Vert_{\infty}\le 2`$ and $`\Vert t_{lo}\Vert_{\infty}\le 1024`$.

For each group $j$, the circuit opens $`\mathsf{A}_j`$ to a single account, the same for all four actions of the group, with threshold $\mathsf{t}$ equal to 1 or 2, and to a single range with $`lo\le j<hi`$. Every group is then a head or a follower.

- A *head* has $j=lo=0$. It links $\mathsf{t}$ or more of the two shifted keys to seats of the account, in increasing order so that no seat counts twice, and its extra word is $kw$.
- A *follower* has $`lo<j`$. It opens the word of the group before it to the same account and range, and its extra word is zero.

This is the *link relation*. The *row relation*, on $kw$ and $\phi$, opens $kw$ to two shifted keys and has a signature under each on its digest $\mu$, defined below.

Two rows can cover an entire transaction only because no group other than the first can be a head. The test $j=0$ enforces this, and so do the zeros that validators require for the later groups. Each alone would suffice. If both were missing, a host could make group 1 the head of a range on a victim's account, linked to keys for which no row is required. The prototype runs this theft, which passes only with both checks removed. An account with a threshold above two could never spend, so enrollment must refuse it.

### Drawing and signing

The draw consists of two fresh values $\theta$ and $\theta'$ of 512 bits, which the host fixes in one call with the signers' seats, an addition to the recursive design's wallet. So another quorum means a new plan. For row $n$, an oracle $F$ hashes $\theta$, the seats, $pid$, the secret in the export and $n$ to 64 bytes $sr$. A seed for $a$ comes from $sr$ alone. The shift $r$ and a 64-byte *salt* for the masks come from $sr$ and a counter, and we use the first *try* that puts the coefficients of $e$ in $[-4094,4093]$ and those of $t_1$ in $[1,1022]$. A dummy's seed comes from $\theta'$, and it is drawn and signed by the same code.

Row $n$ signs a digest $\mu$ of $kd_n$, $pid$, the number $n$, the word $\phi$, and a word $bw$ that covers the signers' builds (the repeat rule, below) and travels with the rows. Write $\mathrm{Hi}$ and $\mathrm{Lo}$ for the high and low parts, as in ML-DSA. The challenge has two layers: a digest $\tilde{c}=H(\mu,w_1)$, which SampleInBall expands to $c=\mathrm{ch}(\tilde{c})$. A digest is *capped* if the expansion ends within 136 bytes, the one block that the circuit reads. The device signs $\mu$ under $x=s+a$ as follows.

1. Derive a seed from a secret of the key, the build, the salt and $\mu$, as in Section G of [key shift under a standard verifier](stock-verifier-key-shift.md). Expand it to the next mask $y$, reading 18 bits and a digit in base 3 for each coefficient. The digits are drawn by rejection, so a uniform stream gives an exactly uniform mask.
2. Put $w_1=\mathrm{Hi}(Ay)$, $\tilde{c}=H(\mu,w_1)$, $z=y+cx_1$ and $v=Ay-cx_2$.
3. Start a new trial unless $\tilde{c}$ is capped, $`\Vert z\Vert_{\infty}<\gamma-240`$ and $`\Vert\mathrm{Lo}(v)\Vert_{\infty}<\gamma_2-240`$, tested in this order.
4. Wipe the secret values, and put $z'=z+cr$ and $u=\mathrm{Lo}(v)+ce$.
5. As a *final test*, check the verifier's bounds. If they fail, show a refusal on the screen, and the user starts a new plan.

In addition to the bounds on the two norms, verifiers check that $\tilde{c}$ is capped, that the coefficients of $u$ exceed $-392960$ and that those of $w_1$ are below 16. Outside the circuit, they also range-check $t_1$ and insist on a canonical encoding of $\tilde{c}$, $z'$ and at most 120 hints, from which they recover $w_1$ as in ML-DSA.

In our signer a try is numbered in two bytes. It draws $r$ by rejection from 264 numbers of 13 bits for each polynomial, so $r$ is exactly uniform unless the numbers run out, which has probability $2^{-42.6}$ and fails the try. The device refuses after 9,362 trials, which keeps the two-byte counters of the masks distinct. We estimate the probability of reaching that limit at below $2^{-700}$.

On average, a shifted key needs 20 tries and a signature about 20 trials, the 99th percentile being 89. Our estimate for the probability that the final test fails is $2^{-40}$. These figures, along with the two probabilities above and the norms and terms below, come from [a short script](../../code/keys/either-order-under-recursion). Over 50,000 runs of [our signer](../../code/shared/shifted-keys) the means were 20.07 tries and 19.70 trials, with no refusal.

### The distribution of signatures

As in the example with one coordinate, rejection hides $x$ because every response that could be accepted comes from exactly one mask, whatever $x$ is.

**Lemma (distribution).** Fix $A$, the oracles, $\mu$, a key and its shifts, and let the mask be uniform. Call a pair $(\tilde{c},z)$ *good* if $\tilde{c}$ is capped and, with $c=\mathrm{ch}(\tilde{c})$ and $v=Az-ct'$,

```math
\Vert z\Vert_{\infty}<\gamma-240,\qquad\Vert\mathrm{Lo}(v)\Vert_{\infty}<\gamma_2-240,\qquad\tilde{c}=H(\mu,\mathrm{Hi}(v)).
```

A trial accepts each good pair with probability $(2\gamma)^{-7\cdot 256}$, and accepts no other pair. So the distribution of its result, which is a retry, a refusal or a signature, depends on the key and its shifts only through $(t',r)$.

*Proof.* Take a pair $(\tilde{c},z)$, with $\tilde{c}$ capped, that meets the two inequalities. Since $`\Vert cx\Vert_{\infty}\le 240`$, the vector $y=z-cx_1$ lies in the range of the masks, and it is the only mask that gives $z$ under $c$. As $t'=f(x)$, we have $Ay-cx_2=Az-ct'=v$. The low part of $v$ is more than 240 from the ends of its range, so adding $cx_2$ leaves the high part alone, and $\mathrm{Hi}(Ay)=\mathrm{Hi}(v)$. (This is Lemma 9(a) of [key shift under a standard verifier](stock-verifier-key-shift.md).) Hence $y$ leads to the digest $\tilde{c}$ exactly when the pair is good. What follows acceptance reads only $z$, $v$, $c$, $r$ and $e$, and $e$ is determined by $(t',r)$. ∎

When the masks are independent, the lemma extends to arbitrarily many trials and messages under one shifted key. The value $t'$ usually determines $x$, so what counts is that the description is explicit: the theorems below use it to simulate trials efficiently from $t'$.

### Forgery

We use the *signer game* of Appendix E of [the companion page](either-order-signing.md). Its attacker may query the oracles in superposition. By classical calls it gets every export, runs single trials of any key on a build and a $\mu$ of its choice, and opens some of the devices. It wins with an unopened key, a shifted key, a witness for the link between them, and a valid signature under the shifted key, on a $\mu$ for which the unopened key ran no trial. A reply can be computed from its trials, the export and the request, so the game covers whole signing requests, cloned devices and resets.

**Theorem (forgery, given witnesses).** Take the signer game with the link above and the bound 523,657 on $z'$. In place of a salt, let a trial take a draw and a try, derive the narrow shift $a$ and the salt from them and the export, and run steps 1 to 3, reporting the outcomes that the companion page lists. Suppose that keys and the seeds of masks are derived as stated there, and that every build runs this trial. Let $`\varepsilon_{\mathrm{salt}}`$ be the probability that two trials of one key have the same salt from different pairs of $sr$ and try. Then, for any number of messages per key, the game is won with probability at most $`\varepsilon_{sg}+\varepsilon_{\mathrm{salt}}`$. Here $`\varepsilon_{sg}`$ is the bound of Theorem (opened slots), with the same norm $\zeta=769537$ and the same $`\bar{\chi}<2^{-6143}`$.

*Proof.* Stop the game at such a collision, so that a salt determines $a$. We follow the proof of Theorem (opened slots), and let the pair of the build and $a$ play the part of the build. (On that page the letter $a$ is a counter.) Distinct trials then still derive their masks from distinct inputs. Three things remain to be checked.

First, trials can be simulated without $s$. Fix the digest $\tilde{c}$, which the simulator can test for the cap. By the count in the lemma, each coefficient of $z$ fails its test with probability $481/(2\gamma)$, whatever the key, and a $z$ that passes is uniform on its box. So a simulator that is given $t$, $a$ and $\tilde{c}$ fails each coefficient at that rate. If none fails, it draws $z$ from the box and tests $v=Az-c(t+f(a))$, whose high part is $w_1$ if the test passes. This is condition G1 of [key shift under a standard verifier](stock-verifier-key-shift.md), with error $\delta=0$. The reduction can derive $a$, which does not depend on $s$. The wide shift and the final test read only $(z,v,c,r,e)$, and these follow from the trial, the export and the request.

Second, $w_1$ is hard to predict. Lemma 12 of the same page bounds by $\bar{\chi}$ the probability, averaged over $A$, that two masks give the same $w_1$, and it holds for masks of width $`2\gamma<q`$.

Third, a win gives a short solution. The vector $`x^{*}=(z'-cr^{*},\,c(e^{*}+t_{lo})-u)`$ satisfies $`f(x^{*})-ct=2\gamma_2w_1`$. Its two halves have norms at most $523657+60\cdot 4096=\zeta-120$ and $392960+60\cdot 6144$. Passing from many keys to one adds 120 to each, which gives $\zeta$ and 761,720. ∎

In the bound, $`\varepsilon_{\mathrm{salt}}`$ accounts for a collision between 512-bit values of $F$.

### From signatures to accounts

Accounts, groups, enrollment and its tags are those of the section with the same title in Appendix E of [the companion page](either-order-signing.md), whose item $\varphi_0$ is our $\phi$. When signing, a device first checks the tag and that $`0<hi`$, and rebuilds $`\mathsf{A}_l`$ for $`0\le l<hi`$ from the range $(0,hi)$ and all commitments to its account $\alpha$. Next it rebuilds $m$ and $\phi$ and takes an approval. From that moment the key has *logged* $(\alpha,m,hi)$. It runs no trial before this point, and its trials use the $\mu$ it computes from the request.

The *account game* lets the attacker make any calls on any bytes, grant the approvals itself and open devices. At the end the attacker outputs a transaction's body, a witness of the link relation for every group, and a witness of the row relation on the body's $kw$ and $\phi$. The attacker wins if some group's link opens an honest account $\alpha$ and a range ending at $hi$ while fewer than $\mathsf{t}$ seats are malicious or hold a key that logged $(\alpha,m,hi)$.

**Theorem (accounts).** The account game is won with probability at most $`\varepsilon_{cr}+\varepsilon_{tag}+\varepsilon_{sg}+\varepsilon_{\mathrm{salt}}`$, where $`\varepsilon_{cr}`$ and $`\varepsilon_{tag}`$ are the terms for collisions and tags in the theorem of this name on the companion page, with the hashes of this appendix counted among those that must not collide.

*Proof.* Exclude collisions and forged tags. A group $j>0$ is not a head, so its link opens $`\mathsf{A}_{j-1}`$ to its own account and range, and the link of group $j-1$ opens that word in the same way. Hence all groups have one account $\alpha$ and one range, whose end $hi$ exceeds the number of the last group. Group 0 is not a follower, since $`lo<0`$ is impossible. So it is a head, $lo=0$, and its link opens $\alpha$ to the enrolled threshold and root.

As on the companion page, the paths of the linked rows end at $\mathsf{t}$ or more distinct listed seats. In a win, one of them holds an unopened key $i$ that did not log $(\alpha,m,hi)$, and its seat opens to $h_i$. The link and the row relation open the same $kw$, so the link's witness and a signature are on the same $t_1$.

Suppose that key $i$ ran a trial on that row's $\mu$. Its request then had the same $\phi$, and so the same $`\mathsf{A}_0`$ and $m$. The device rebuilt $`\mathsf{A}_0`$ from its own account and range, which must be $\alpha$ and $(0,hi)$, and logged them. This is a contradiction, so the row wins the signer game. The wrapper that runs the account game inside the signer game is that of the companion page. ∎

The proof also shows that every group lies in the range. So a device that logged rebuilt all the groups of the transaction, and none can be added out of its sight. This rests on the link's test $`j<hi`$. A device should also check that its range ends at the last group: in the model of the hosts either check stops a hidden group, and without both it passes.

[Lean](../../lean/keys/either-order-under-recursion) proves the case analysis, for any hash: without collisions or an output of zero, and with either the test $j=0$ on heads or the zero extra words of the later groups, a win gives an unopened key linked to a shifted key that signed a digest on which the key ran no trial (`accounts`, `one_range`). The signer game, the tags and all other results on this page are argued on paper.

### Hiding

In the *hiding game* the challenger holds a bit $\beta$, and the attacker may query all oracles in superposition. For each plan the attacker names two lists, each of two keys with their seats. It names keys by their seeds and labels, which it chooses freely. The challenger picks a fresh $\theta$, runs the draw on list $\beta$, and shows $t'$, $r$ and the number of the try for each row. The attacker may then run single trials under any of these shifted keys, naming $\mu$, an index and two builds, of which the challenger uses the one numbered $\beta$. Under one shifted key, a $\mu$ always comes with the same two builds. A trial reports its outcome as in Theorem (forgery).

The shifted key, the replies and the refusals depend only on what the attacker sees in this game. A dummy is simply another key that the attacker is free to pick. The game opens no draw, but a plan whose draw may leak is covered if its keys, seats and builds are the same under both values of $\beta$: the attacker runs it alone from the seeds, and its queries count in $Q$.

**Theorem (hiding).** Let $A$ be uniform, let every build run the trial above, and let keys, shifts and masks be derived as above. Let there be $q_c$ shifted keys and $R$ trials, let $q_r$ count the shifted keys and the pairs of a shifted key and a $\mu$ together, and let $Q$ bound the oracle queries, honest ones included, with $R,q_r\le Q\le 2^{500}$. Then the probabilities that the attacker outputs 1 under the two values of $\beta$ differ by at most

```math
2q_c\,\varepsilon_{LWE}+19\,RQ\,\bar{\chi}^{1/4}+24\,Q\sqrt{q_r}\,2^{-256},
```

where $`\varepsilon_{LWE}`$ is the advantage against ML-DSA-87's Module-LWE instance.

*Proof.* Fix $\beta$. We move to a game that does not read it, in three stages. Numbered lemmas are those of [key shift under a standard verifier](stock-verifier-key-shift.md).

*True randomness.* Apply the hop in the proof of Lemma 13 five times: to the $\theta$, to the $sr$, to the salts and the seeds of the $a$ together, which enter different oracles, and to the two further values on the way to the masks. Each layer has at most $q_r$ secret strings of 512 bits for each oracle, so a hop costs $`2Q\sqrt{q_r}\,2^{-256}`$. Charging for a sixth covers equal strings. Now the $a$, the $r$ of all tries and the masks of distinct trials are uniform and independent. Which trials are distinct does not depend on $\beta$, by the rule on builds.

*Simulation.* Read $x=s+a$ as the key and $t'$ as its public key. Every named seed gives $`\Vert s\Vert_{\infty}\le 2`$, so conditions G1 and G2 hold as in the proof of Theorem (forgery), with $\delta=0$ and 16 ways to fail. Lemma 1, applied to an event and to its complement, replaces the trials by simulated ones at a cost of $(\frac{3}{2}+2\sqrt{16})RQ\bar{\chi}^{1/4}$. Now $a$ enters only through $t'=t+f(a)$, since it does not depend on the try.

*Keys.* For each shifted key in turn, replace $f(a)$ by a uniform value. A distinguisher that is given $A$ and one sample runs the rest of the game itself, so this costs $`q_c\,\varepsilon_{LWE}`$. Each $t'$ is now uniform whatever $t$ is, and the tries and trials read only $t'$, the $r$ and the attacker's inputs. Add the costs for the two values of $\beta$. ∎

When $Q=2^{128}$, the second term is smaller than $2^{-1275}$ and the third is $`2^{-123.4}\sqrt{q_r}`$. The first term refers to a distinguisher that answers all $Q$ queries, and looks up each query to $H$ among up to $R$ programmed points. To simulate this many quantum queries exactly, $2Q$-wise independent functions would take about $2^{258}$ multiplications, more than the core-SVP cost of the instance, and the term would be vacuous. The distinguisher's time is about $Q$ if the queries are classical, or if it has a random oracle of its own and quantum RAM for the lookups. With $`\varepsilon_{LWE}`$ modeled as $Q/2^{229}$, the term is then $q_c2^{-100}$.

By the same argument, the word $bw$ hides the builds. A hop over the $\theta'$ makes the words under it uniform, and independent of the dummy's seed, and raises the constant 24 to 28. A further hop, over the at most $q_r^2$ pairs of words that can enter $bw$, hides which row's word changed, at a cost of $`4Qq_r2^{-256}`$. After it only the pattern in which $bw$ repeats remains. The rule on builds holds unless a row's word, $bw$ or $\mu$ repeats on different inputs, which adds a term of order $q_r^22^{-256}$, since the words and $bw$ are fresh and uniform.

### The repeat rule

A payment's rows should repeat as a group or change as a group. To that end, we make each signature depend on the code of all the signers. For each row, $F$ derives a word from $\theta'$, the seats, the row's index, the build of that row's signer and $\phi$, and $bw$ is their hash. A device computes its own word for itself and turns down the request if that word differs from the one the request contains. The host signs only in the name of its own code, and before it sends any request, so that no update of its code falls between the name and the row. It keeps the builds, the words and the rows for one sighash in a single sealed cache, and a new list of builds starts a new cache.

Theorem (accounts) treats a host that holds a member's key as a device, and such a host must accordingly take on the full role of a device, including the device's checks and the user's approval. The model of the hosts has no such host.

A device that is asked to sign under the wrong build refuses before it shows the payment, and names its own build. The host may resend a request at will, and this is the only report of a refusal on which it acts. With two signers, and if whoever carries the messages is honest, a new build then costs a trip to the device and up to three approvals, but no proof.

We begin with a bound on the probability of a second signature.

**Lemma (second signature).** Take the setting of Theorem (forgery), but let the attacker reach trials only through whole requests, in which the device computes $t_1$ and $\mu$. It wins with an unopened key $i$, a draw and a try that give $t_1$ for key $i$, a digest $\mu$ computed on that $t_1$, and a signature on $(t_1,\mu)$ that the verifier outside the circuit accepts and that is not a reply of $i$ on $(t_1,\mu)$. It wins with probability at most $`\varepsilon_{sg}+\varepsilon_{\mathrm{salt}}+\varepsilon_{SIS}`$, plus the probability of a collision of $kd$ or $\mu$. Here $`\varepsilon_{SIS}`$ is the advantage against Module-SIS for $[A\mid I]$ at norm $2\cdot 523657=1047314$, within the 1,048,336 stated for ML-DSA-87's strong unforgeability.

*Proof.* Let a *composite* trial run a trial, the wide shift and the final test, and report a failure of that test as one more outcome, with no reply. The salt determines $a$ and $r$, and the added test reads only $(t',r,\tilde{c},z)$, so G1 still holds. With 17 ways to fail, the constant $\frac{3}{2}+2\sqrt{17}$ stays below the 10 in $`\varepsilon_{sg}`$.

Let $(\mu,w_1)$ be the point of the winning signature $`(z^{*},u^{*})`$. Suppose first that no composite trial of key $i$ succeeded there. The proof of Theorem (opened slots) uses the condition on $\mu$ only to know that the first key with a success at the winning point is not $i$. That still holds, and the draw gives a witness of the link, so the bound on forgery applies.

Otherwise $i$ gave a reply $(z',u)$ at this point. Barring collisions it is under the same $t_1$, and it has the same challenge, so

```math
A(z'-z^{*})=u-u^{*}.
```

If $`z^{*}=z'`$ then $`u^{*}=u`$, the hints agree by Lemma 9(d), and the canonical bytes are those of the reply. So $`z^{*}\ne z'`$, and the difference solves Module-SIS. We read this event in the real game, with the challenge matrix as $A$. ∎

Lemma (second row) in Appendix E of [the companion page](either-order-signing.md) is the same result for the one-message key.

**Proposition (all or none).** Let a build's name determine its code, and let nothing fault. Take a plan whose keys are unopened, and whose requests come only from an honest host, with the plan's draw and first try. Count its dummy as a key with a uniform, unseen seed. Then, except with the probability in the lemma and that of a collision of $kw$, $bw$, a row's word or $H$, any two versions on one sighash that validators accept, with this plan's $kw$, share both signatures or neither.

*Proof.* The two versions have the same shifted keys, and $\phi$ and $bw$ are common to the rows of a version. If these differ between the versions, then each $\mu$ differs, and so does each digest $\tilde{c}$, which is part of the signature. If they agree, then so does each $\mu$. By the lemma, each signature is a reply on its $(t_1,\mu)$. Two such replies come from requests with the same draw, try and words, and so from the same build. A reply is a function of these. ∎

Requests to the same keys under other draws do no harm. Barring the same collisions, a reply on the same $\mu$ has the same $bw$, the same word and so the same $\theta'$, which the host draws afresh with $\theta$ and which others would have to guess. As a member's device learns $\theta'$ from the request, the proposition fails against members.

Provided that $\theta'$ is unseen, deriving the dummy's seed from it adds one hop of Lemma 13. For $n_p$ plans it costs $2Q\sqrt{n_p}\,2^{-256}+n_p^22^{-513}$, which also pays for a guess or a repeat of $\theta'$. A bound for all plans at once, some of which may leak, instead lets $\theta'$ play the seed of a device with one slot. Each dummy then adds a slot, with a seed of 256 bits, and counts as opened if its $\theta'$ leaks. With $2^{40}$ dummies the loss on Module-LWE is $2^{43.4}$, and the term for seeds reaches 1 at $2^{103.7}$ quantum queries.

It is tempting to name a build by the rules that it implements, so that an update would cost no approvals. But funds then depend on the name. Two programs can each be a correct signer and still differ in some detail. Let one map its stream to the mask $y$ and the other to $1-y$. Under one name they read the same stream, and two responses from the same trial add up to $`1+(c+\bar{c})(x_1+r)`$. In the model of the hosts this gave all of $s_1$ for 661 of 8,000 messages.
