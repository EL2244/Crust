# Signing and proving in either order, with a device that shifts its key

In [Tachyon](../../01-tachyon.md), the proposed next protocol for Zcash, a payment's signature sits beside its proof, and neither reads the other. A wallet can prove while the user is still studying the screen of their signing device, and the payment leaves as soon as they approve. This [freedom to sign and prove in either order](../../goals.md#r6) comes from rerandomizing keys: each signature is made under a fresh key that observers cannot trace to the account. Can lattices do the same?

To a large extent they can. A lattice key $t=As_1+s_2$ can be *shifted* to $t+Ar$ and rounded, and if the random shift $r$ is wide enough, the result says almost nothing about $t$. A signature under the shifted key travels in the clear. A separate *link proof* shows that the key came from the account that is spending. The link needs $t$ and $r$, but neither the signing key nor the signature. So the *host*, the untrusted computer that runs the wallet, can make it without waiting for the *device*, which holds the seed and takes the user's approval. The device proves nothing.

The difficulty is that a lattice signature tends to leak its shift. We explore two answers.

- The **one-message scheme** stays close to ML-DSA-87, and lets each shifted key sign only once. Its device keeps only a seed and counts no uses. The shift depends on the message and the device's firmware, so both must be known when the link is made, and changing either costs a new link.
- The **many-message scheme** has signatures that hide the shift, so a payment can be signed again, say with a later expiry, under the same link. It needs parameters of our own and fresh randomness on the device.

In [our implementation](../../code/keys/either-order-signing/) of the one-message scheme, authorizing four actions (spends or outputs) adds 51 kB to what a wallet uploads, against 72 kB with a hash-based signature hidden in a proof, and 0.4 kB in Tachyon. The device signs in about 17 million cycles, against 223 million or more for the hash-based signature. The block proof, the final proof that goes into a block, absorbs links and signatures, so none of them stays on chain.

We reduce forgery to lattice problems in the random-oracle model, against quantum attackers for the first scheme and classical attackers for the second. These theorems hold *given witnesses*: the attacker hands over the witness of each proof that it shows. Lean proves a classical form of both reductions, from the account down to the lattice problems, and the quantum bound is argued on paper. For the second scheme, Lean's step from accounts covers only the free link, one of the two forms defined below. For the first scheme we also sketch how to recover the witnesses from a block proof, a step where a quantum bound would give out near $2^{65}$ queries or sooner. Neither scheme has all of Tachyon's freedom, and we compare them case by case below.

## The setting

We work in the [tower design](../systems/tower-specification.md), which stacks four fixed levels of hash-based proof. A transaction's actions come in *groups* of four, also called cells. A wallet proves two statements about each group, one on value and one on authorization.

By default the tower design uses a [stateless hash-based signature](../signing/stateless-hash-signer.md), which we call the *hash signer*. Showing its key would identify the account, so the signature is hidden inside the authorization proof, and that proof has to wait for it. A stateless hash-based device could sign last without being linked, and without proving, if it handed out keys in advance. But that limits its number of uses; [the page on unlinkable signing rates](unlinkable-signing-rates.md) gives bounds for several classes of such schemes.

Here we replace the authorization proof by a link proof and two *rows*. A row is a shifted key with its signature, in the clear. Every group has two, so that an account can require two signers, and a row that is not needed is filled with a *dummy* under a throwaway key.

To let the host shift its key, a device *exports* the public key and a secret salt, once, with the user's approval. The export takes the place of Tachyon's $ak$. For each payment the host lays out a *plan* and picks fresh randomness, the *draw*. The user's approval covers the *sighash*, the digest of the transaction (txid in the tower design), and the device sends its signature in a *reply*.

![A payment starts with the host's plan. The value proof, the link proof and the device's signature then run in any order or at once. A finishing step with no proof releases the payment to the mempool, an aggregator proves link and signatures together, and the block keeps no signature.](figures/either-order-signing-1.svg)

*One payment, once the host holds the exports. The starred items belong to the many-message scheme and are explained below.*

## The signatures

Both schemes work in ML-DSA's ring $`R_q=\mathbb{Z}_q[X]/(X^{256}+1)`$, with $q=8380417$. All keys share one public matrix $A$, and we write $f(x)=Ax_1+x_2$. What is signed is a digest $\mu$, which binds the parameters, the shifted key and a message that names one group. Both signers use rejection sampling, and we call each attempt a *trial*.

### One message per key

Take $A\in R_q^{8\times 7}$ and $t=f(s)$, as in ML-DSA-87. In essence, an ML-DSA signature is a short $z$ such that the high bits $w_1$ of $Az-ct$, hashed with $\mu$, give the challenge $c$. Such a signature can be moved to a shifted key after it has been made, because

```math
A(z+cr)-c\,(t+Ar)=Az-ct.
```

The high bits do not change, so neither does the challenge.

The scheme takes the coefficients of $r$ uniform on $[-4096,4095]$, where those of $s$ are at most 2 in size. It rounds the shifted key, writing $t+Ar=2^{13}t_1+e$, and publishes $t_1$. The device signs under $s$ as in ML-DSA, with masks half as wide to leave room, and then adds $cr$ once. From here on $z$ is that sum. With ML-DSA-87's $\gamma_2$, and $c$ ternary of weight 60, the verifier requires $`\Vert z\Vert_{\infty}\le 507783`$ and $`\Vert u\Vert_{\infty}\le 392960`$, where

```math
Az-c\,2^{13}t_1=2\gamma_2w_1+u,\qquad c=H(\mu,w_1).
```

**Why only one message.** Rejection sampling hides $s$, but $cr$ is added afterward, and nothing hides it completely. Picture a single coefficient, with $c=1$, a response between $-10$ and $10$, and a shift between $-4$ and $4$. If their sum is 13, the shift is at least 3. Further signatures under the same shift narrow it more, and the shifted key hides $t$ only while enough of $r$ remains unknown.

After one signature, enough does. By Theorem S(b) of [the analysis of this signer](../signing/device-shift-signer.md), a row made with true randomness is within statistical distance $2^{-146.7}$ of a dummy. That is a mean over the matrix and over up to $2^{100}$ keys, all of which the observer may know. Expanding the randomness from seeds adds $2^{-124.4}$ times the square root of the number of rows, at $2^{127}$ queries. For $2^{64}$ rows the two terms [come to](../../code/keys/either-order-signing/bounds.py) $2^{-82.7}$ and $2^{-92.4}$.

These bounds are for an honest host that sends one request for each shifted key, with a fresh draw of 64 bytes. The observer must not see the draw, the request sent to the device or the inputs of the link's prover. It names each message before it sees the key, since the shift depends on the message. For two signatures under one shift we have no bound, and after a few we expect that an observer with unlimited computation can link the key; see Section H of [the page on shifting ML-DSA keys](stock-verifier-key-shift.md).

**Signing once without counting.** A device that keeps only a seed cannot remember which shifts it has used. So it derives $r$ by hashing the message itself, along with the draw, its salt and its *build digest*, a hash that names its firmware. Signing is deterministic. The same request then gets the same reply, and a different message gets a different key. The build digest is there because two builds of the firmware might answer one request differently. Lemma (one reply per key) in Appendix E shows that, barring collisions, two distinct replies almost never share a shifted key, provided that the build digest fixes the code and nothing faults.

The host knows all these inputs, so it can compute $r$ and make the link before the device has seen the payment. The price is that the link depends on the message and on the firmware.

**Forgery.** The identity above also runs backward. Given a forged row and the witness of its link, subtract $c$ times the witness. What remains satisfies the equation for the unshifted key, and solves SelfTargetMSIS, the problem on which ML-DSA's unforgeability rests. Its norm is at most 99% of the bound stated for ML-DSA-87, and its challenge is derived in two steps as in ML-DSA: a hash, and then the expansion of that hash into $c$. [Note 000007](../../../000007-verified-ml-dsa/README.md#the-hash-assumptions) reduces this form to the usual one with a single oracle. Nothing is rewound, and the reduction holds in the quantum random-oracle model. It leads to ML-DSA-87's underlying problems, and not to forgery of ML-DSA itself.

Theorem (opened slots) in Appendix E gives the losses, which [we compute](../../code/keys/either-order-signing/bounds.py) here. Each device has 256 *key slots*, one for each account that it may serve, and an attacker who takes its seed *opens* them all. With $2^{30}$ slots in all, of which $j$ are opened, the bound loses a factor of $2^{33.4}$ on Module-LWE and about $5.4(j+2)$ on SelfTargetMSIS. Its term for guessing a seed reaches 1 at $2^{108.7}$ quantum queries. The term for collisions of 256-bit digests, which enters with accounts, does so sooner, at about $2^{85}$. These figures take the reduction's time to be about linear in the queries (Appendix E). Like the hiding bound, this bound is a mean over matrices and says nothing of one fixed matrix.

### Many messages per key

To sign many messages under one shifted key, the device must hide the shift as well as it hides $s$. This is the scheme of [the page on rerandomizable lattice signatures](rerandomisable-lattice-signatures.md), and the theorem numbers in this section are that page's. Appendix E restates the signer.

Now $A\in R_q^{6\times 10}$, and $t=f(s)+b_0$ for a public offset $b_0$. An honest shift $r$ has coefficients in $[-192,191]$, and is redrawn until two tests on norms pass. Write $`t+Ar=512\,t_1+e`$. The shifted key is

```math
rk=512\,t_1-b_0=f(x),\qquad x=(s_1+r,\,s_2-e).
```

So $rk$ is an ordinary lattice key, and the device knows its secret $x$. But $x$ is far longer than $s$, and ordinary rejection sampling would need masks wide enough to hide $cx$.

The way out is to ask less of the challenge. It fixes only the *parities* of a multiplier $z_0$, which the signer is otherwise free to choose. With $\gamma=(q-1)/256$, the verifier checks that $z_0$, $z_1$ and $\rho$ are short and that

```math
Az_1+\rho-z_0\,rk=\gamma\,w_1,\qquad z_0\equiv H(\mu,w_1)\pmod 2.
```

Adding $X^i(1,x)$ to $(z_0,z_1,\rho)$ leaves the first equation untouched, and flips the parity of coefficient $i$ of $z_0$. So the signer draws a mask, computes its $w_1$ and hashes that. It then moves the mask along each of these 256 directions in turn, to a point where that coefficient has the right parity.

**Hiding.** One exact rejection test at the end leaves a Gaussian restricted to those parities. With true randomness, each trial is within $2^{-167.9}$ of a distribution that depends on $rk$ but not on an honest signer's $x$, whatever the matrix and hash (Theorem 1). Likewise $rk$ is within $2^{-140}$ of a distribution that does not depend on the key (Theorem 4). That figure is a mean over $2^{30}$ honest keys. It holds for all but a fraction $2^{-128}$ of matrices, though we have no test for the exceptions.

In all, $2^{64}$ shifted keys and as many signatures give a linking advantage of at most about $2^{-75}$, as long as that randomness stays secret (Theorem 5). In the mean over matrices, which is the form of the one-message figure, this becomes about $2^{-94.9}$, set by the signatures. Expanding the randomness from seeds adds $2^{-90}$ at $2^{128}$ queries, with the hashes as random oracles and a fresh draw of 64 bytes for each try at a shift (Theorem 5′). The bound does not cover a device that is reset, what the messages themselves say, or the link proofs.

Theorem 5′ also has each device keep one build, which it needs only when a request repeats with the same randomness from the device. If the device draws 32 uniform bytes each time, a repeat among $2^{64}$ signatures has probability at most $2^{-129}$ in each world. So the bound covers a change of firmware at a further $2^{-128}$, provided that all builds run the same signer, with the same tests and limit on trials.

**Forgery.** The reduction simulates signatures from the same distribution, and makes $t$ uniform by Module-LWE, on an instance that is hard if ML-DSA-87's is. It subtracts $z_0$ times the link's witness from a forgery, and then *forks*: it rewinds the forger and answers $H$ differently. The two forgeries give a Module-SIS solution with a Euclidean bound of about $0.2776q$ (Theorems 9 and 10). This holds for classical attackers and rows in the clear, in the mean over matrices, for a single parameter set and under the protocol duties of Appendix E. The bound has further terms for hash collisions and for the PRF that expands seeds. The fork loses a square root, and opened key slots cost a further loss.

The forger chooses the link's witness, and $z_0$ multiplies it. So the link caps the norm of its witness exactly, and the chain must accept no other kind of link. The Module-SIS instance is our own, with block size 909 by the [core-SVP estimate](../../code/shared/lattice_size.py), the same as for ML-DSA-87. The cap does not help against a second signature on a message already signed. That instance has block size 869, against 868 for the strong unforgeability of ML-DSA-87. The parameters are the shortest in a grid search that reach both targets and keep the hiding bound (Section 7 there).

Fresh randomness and constant-time signing are essential. If our signer repeats its randomness and suffers one fault, the two signatures can give $x$ to anyone, and $s$ to the host, which knows the shift. In [a test](../../code/shared/shifted-keys/means.out) they did so in 72% of 5,000 runs, and in none with fresh randomness. This is the pattern that [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355) found in deterministic lattice signatures. On an emulator, single faults break our firmware for both schemes (Appendix B), as they do [the hash signer's](../signing/stateless-hash-signer.md).

## Link, absorption, release

**The link.** An account commits to a tree of keys (§15 of [the tower design](../systems/tower-specification.md)), and each position in its list of keys is a *seat*. A seat holds a salted hash of the top bits $h$ of a key $t$. The link proves that a signer's $t_1$ is a shift of such an $h$, by an $r$ in range, and that the group's actions all name this account. In the one-message scheme it also opens the signed message, the *item*, which is a hash of the group, the sighash, the group's index and the previous group. One approval covers a *range* of consecutive groups. The signers' rows go in the first group, and only those must be under the account's keys. Later groups can carry dummies, and each of their links shows that its group continues the range.

The tower design's proofs work over a binary field, where arithmetic modulo $q$ is awkward. We do it in the exponent. If $g$ generates the field's nonzero elements, $b$ is a bit and $\tau$ is a public integer, then $`g^{\tau b}=1+b\,(g^{\tau}+1)`$, which is affine in $b$. An integer equation $\sum\tau_ib_i=0$ therefore says that a product of such factors is 1, as long as the sum is too small to wrap around the order of $g$. [Bloemen et al.](https://eprint.iacr.org/2026/2141) use this idea, inspired by [Binius64](https://www.binius.xyz/blueprint/), to prove statements over arbitrary rings. We call the part of a proof that checks ring arithmetic a *lane*.

The link must also hide its witness, and its term in the privacy bound would be much larger than those of the rows. Theorem C.5 of [the page on the tower's block proof](../short-proofs/short-tower-block.md) gives a bound for the tower design's wallet proofs, with a random function as the hash. If no prover repeats its randomness, [it comes to](../../code/keys/either-order-signing/bounds.py) about $2^{-43}$ for $2^{40}$ proofs, $2^{64}$ quantum queries and $2^{107}$ classical ones. Repeats, as in a cloned wallet, add the probability of a hash collision, which at those counts is of order $2^{-21}$ by the bound of [Hamoudi, Liu and Sinha](https://eprint.iacr.org/2024/360). We have not proved that the theorem extends to the link.

**Absorption.** A row takes 7 to 8 kB, where Tachyon's key and signature take 96 bytes. But rows are public, so anyone can prove that they verify. An *aggregator*, who proves many payments together, checks a group's link and its signatures inside its own proof, on the same keys and message, and then drops them. Nothing of them stays in the block. Merging payments needs their rows, and validators keep the rows for as long as a reorganization of the chain could undo the block.

**Release, with one message per key.** A link that reads the sighash is kept from the mempool until the user has approved. The host releases it together with the rows, once each reply verifies under the shifted key that the draw determines. Even someone who holds the draw and the export cannot pass this test for an unopened key, on a $\mu$ that the device never tried to sign. The draw and the export give the link's witness, so such a row would win the signer game of Appendix E. Lemma (second row) there covers a second row on a $\mu$ that the device did sign.

Spend authority, the guarantee that only approved spends pass, does not rest on this test, since Theorem (accounts) in Appendix E lets the attacker make every link. The host has one more duty: exports, inputs for the link's prover, replies and plans must be encrypted in transit and at rest.

**Release, with many messages per key.** Here the shift no longer depends on the sighash, though each shifted key serves only one plan. There are two ways to use this. A *free* link reads no part of the sighash, and travels in the open. A *bound* link reads all of it except the expiry and the consensus branch, which names the network upgrade in force.

The host encrypts a bound link, and puts what opens it in a *kit*, a locked package held by a *carrier* who will finish the payment. Each reply contains a *tag*, and the tags together unlock the kit. With a bound link the kit also holds a release secret, the *token*. One of the group's hashes covers the token, along with the balance, the outputs to the transparent pool and the next group. The aggregator's proof requires the token as well as the signatures. Kit and token are [built and tested](../../code/keys/either-order-signing/hosts/hosts.out), and Appendix A lists what remains to be proved of them.

## The property, beside Tachyon

Order matters most when something changes after the work has begun. The first two lines of this table say what proving waits for and what is left after approval. The rest say what has to be done again after each change. Tachyon's entries in lines 4 to 7 and 9 are inferred from its documentation. An *anchor* is the state of the chain that a proof refers to, and an *epoch* is a fixed span of blocks.

|  | Case | Tachyon | One-message | Many-message, bound link | Many-message, free link |
| --- | --- | --- | --- | --- | --- |
| 1 | Proving waits for | actions, fee note, anchor, proving key | for the link, also exports, sighash, signers and firmware | also exports, transparent outputs and later groups; for the link, signers and most of the sighash | also exports; for the link, signers |
| 2 | After approval | anyone assembles | the host verifies the rows and assembles | a carrier opens and checks the link, and signs the dummies; two signers need one live session | the same, with the link already open |
| 3 | New fee, anchor or epoch | a proof | a value proof | a value proof | a value proof |
| 4 | New expiry, transparent outputs or memo | approval, no proof | approvals, and a link per group | approvals and a kit; also a link for a memo, and a plan for outputs | approvals and a kit, no proof |
| 5 | The same, once aggregated | stays in its aggregate | falls out | falls out | falls out, but its wallet proofs stand |
| 6 | Other signers of a quorum | rounds of FROST threshold signing | approvals and a link | approvals and a link | approvals and a link |
| 7 | New firmware or device | approval | approval, and a link if the build differs | approval | approval |
| 8 | New host | an export of 64 bytes | 6.0 kB and an approval per key | 4.5 kB and an approval per key | the same |
| 9 | Reorganization after aggregation | the signatures stay | the kept rows, or else approvals and a link | the kept rows, or else approvals, a link and a kit | the same |

Once the sighash, the signers and their firmware are fixed, the one-message scheme gives either order. A [model of hosts and devices](../../code/keys/either-order-signing/hosts/hosts.out), with the real signers and ideal proofs, runs all six orders of value proof, link and approval for both schemes. It also reproduces the entries for a new fee, expiry, memo or build, and in the one-message scheme for other signers. With a bound link, the expiry, the branch and the firmware can also change without a new proof. Only a free link keeps the wallet's proofs entirely off the sighash. Its freedom to change the memo gains nothing here, since both of the tower design's payment protocols derive the memo from the plan: [the default one](../systems/recursive-design-specification.md) and [the two-action wallet](../wallets/forgetful-wallet-payments.md), with its short memos.

Lines 5 and 9 are the price of absorption. Tachyon's signatures stay outside the aggregate's proof, and ours go inside it.

Proving ahead also lets the anchor age while the user decides. In both schemes a slow approval costs either a new value proof or a delay that observers can see.

## Quorums and barriers

An account lists up to sixteen keys and requires one or two of them. Each signer fills a row of its own. Once the host holds the exports, that takes one approval from each, with no rounds between them. But the link must know who will sign (line 6). Could one link serve every quorum?

Take two of three members. Give each pair of members a shared seed, and require a row under each of the three keys. Any two members hold all three seeds between them, while one member alone lacks the seed of the other pair. The link now names the same three keys whoever signs. For $k$ of $n$, the same idea gives a seed to each set of $n-k+1$ members, and takes $\binom{n}{k-1}$ rows. The tower design has no such accounts, and their enrollment and security are open. In Lean's model of the free link, rows under all these keys imply a quorum of approving or malicious members, given witnesses and barring collisions and forgeries (`authS`, `clause_met`). The number of rows cannot be improved while each comes from one device, which Lean proves as `clause_count`.

**Proposition (rows for quorums).** Suppose that one link fixes the rows for every quorum of a $k$-of-$`n`$ account, and that each row is answered by one device alone. If every $k$ members can answer all the rows and no $k-1$ members can, then there are at least $\binom{n}{k-1}$ rows.

*Proof.* Each set $S$ of $k-1$ members must miss some row, which none of them can answer. Adding any other member to $S$ makes a quorum, so every member outside $S$ can answer that row. The row is therefore answered by exactly the complement of $S$, and different sets $S$ miss different rows. ∎

The same count is the first claim of Proposition 12 of [the page on threshold walk signatures](../signing/threshold-walk-signatures.md), and [Boneh et al.](https://eprint.iacr.org/2026/2142) state it for threshold PRFs.

The other route is for the members to compute one row together, as in FROST. A second barrier, sketched in Appendix E, considers replies that are linear in the secret and the nonces, from devices that can be reset. In its model, at most one of the members who answer a challenge can be a device that keeps only a seed. The others must remember their nonces between rounds, as FROST's signers do.

## Costs

![Four bar charts compare Tachyon, the hash signer and the two lattice schemes. The lattice schemes upload 51 and 53 kB of authorization against the hash signer's 72, leave about the same 100 bytes of block proof per group, need a fraction of its device cycles, and move nearly all the host's work to before approval.](figures/either-order-signing-2.svg)

Our figures are measured, with devices on an emulated Cortex-M4, and Appendix B has the details. With the hash signer, the host proves for about 0.1 s after approval. With the one-message scheme it spends about half that on the link beforehand, and under a millisecond verifying the rows afterward.

Uploads remain large. With its value proof, a group takes 124 kB, against 145 kB with the hash signer. [We estimate](../../code/shared/tachyon-sizes/) the upload of a Tachyon payment with four actions (two inputs and three new notes) at about 7.2 kB.

On chain, the lattice signatures cost almost nothing extra. The block proof for 1,024 groups takes 101 to 102 kB, as it does with the hash signer. Tachyon keeps a 17.7 kB proof for every 1,800 or so payments, and 32 bytes per transaction, which makes 51 kB for 1,024 four-action payments. It also keeps their 393 kB of keys and signatures. Counting those, [Tachyon keeps less](../../code/shared/tachyon-sizes/crossings.py) below 187 such payments per block, or 347 with two actions each.

## Trade-offs

**Smaller parameters.** At ML-DSA-65's block sizes, a many-message row would take an estimated 7.3 kB in place of 8.0 (Section 7 of [its page](rerandomisable-lattice-signatures.md)). For the closely related one-message scheme on [the page on shifting ML-DSA keys](stock-verifier-key-shift.md), ML-DSA-65's parameters weaken the linking bound to $2^{-85}$ per attempt, at $2^{30}$ keys (Section H there).

**Computational hiding.** Both shifts here hide the key statistically. The twice-shifted key of [the companion page](either-order-under-recursion.md), which carries our question to unbounded recursion, rests its hiding on Module-LWE instead. It signs many messages at ML-DSA-87's sizes.

**Who finishes.** A one-message host could hand the link, the keys and the dummy rows to someone else, who collects the replies. That finisher would hold the open link before approval, which the many-message scheme's kit is meant to avoid.

**Where signatures are absorbed.** With links and signatures absorbed, the block proof that also covers value is at most 1.5 kB larger than with the hash signer. But this puts lattice arithmetic inside the proof that guards supply integrity, the guarantee that no value is created (Appendix A). A separate proof for links and signatures keeps the two apart, but takes 163 kB for 1,024 groups and does not hide the rows.

**Two rows or three.** A threshold of three would add a row of 7.2 or 8.0 kB to every group, and lengthen the link. Our proof for absorbing one-message rows covers only two.

## Related work

The pattern of a rerandomized key, a signature in the clear and a proof of the key's origin is that of spend authorization in Zcash's Sapling and Orchard. [Fleischhacker et al.](https://eprint.iacr.org/2015/395) define signatures with rerandomizable keys, and use the same pattern for sanitizable signatures. [Alkeilani Alkadri et al.](https://eprint.iacr.org/2020/1149) shift lattice keys to build deterministic wallets, and [Eaton, Stebila and Stracovsky](https://eprint.iacr.org/2021/963) blind Dilithium keys for anonymity networks. Both use narrow shifts, where ours are wide enough to hide the key statistically. [Eaton, Lepoint and Wood](https://eprint.iacr.org/2023/380) analyze the security of signatures with key blinding, and [Hu](https://eprint.iacr.org/2023/062) derives wallet keys by delegating lattice trapdoors. The many-message signer's walk along the vectors $X^i(1,x)$ is close to the iterative rejection sampling of [Gärtner](https://eprint.iacr.org/2024/2052).

## Appendix A. From signatures to blocks

An unforgeable signature is only the first step toward a ledger on which nobody can steal. This appendix follows the remaining steps. The named results are in Appendix E.

In the tower design, a *batch* is a proof over many wallet proofs, and the *top* is the block proof over the batches, masked for zero knowledge. A *seal* is a simpler block proof, which takes links and rows directly and does not hide them. A *circuit file* holds a verifier's fixed data, and is named by its hash, the *circuit digest*.

### The one-message scheme

**Accounts.** Theorem (accounts) takes the step from signatures to accounts, given witnesses. Suppose that a spend from an honestly enrolled account is accepted without the approvals of a quorum, with malicious members counted as approving. Then the attacker has broken a hash, forged the tag by which a device recognizes its accounts, or forged a signature in the sense of Theorem (opened slots). Lean proves this step for a model of devices and links, and joins it to a classical form of that theorem (Appendix D).

**The lanes.** By Lemma (lane rows), the link's lane states the ring equation exactly, in both schemes. By Theorem (link lane), each round of its protocol lets a false claim through with probability at most $2^{-132}$, and the 103 rounds of [our link](../../code/keys/either-order-signing/link/rounds.out), many of them below that bound, sum to less than $2^{-125.5}$. That a circuit file really states the link is Assumption (built link). A file without the link's constraints passes the tests on loading, and only the circuit digest [refuses it](../../code/keys/either-order-signing/link/tests.out).

Theorem (signature lane) gives the same error per round for the aggregator's check of the signatures. It needs a property (H) of the protocol that the lane extends, which is proved when the batch is full and its size is a power of two. The lane proves the signature relation of Appendix E, which is all that the forgery theorem needs, and omits a few tests that the verifier makes outside the circuit. Under a top, the lane's own verifier must be written as a circuit, a step that we only sketch. There are then [629 rounds](../../code/keys/either-order-signing/lane/bounds.out) for 128 batch slots and 755 for 1,024, whose errors sum to at most $2^{-122.4}$.

These errors are for ideal challenges. The target of 132 bits per round also rests on our theorems about Reed–Solomon codes, the [polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md) and the [opening tests for folded codes](../short-proofs/folded-tower-openings.md). Published bounds give a weaker guarantee for the same protocols: 37 to 39 bits for wallet proofs, and [108 for the top](../systems/tower-design-end-to-end.md).

**Recovering the witnesses.** A block shows only its block proof, so the witnesses have to be extracted one level at a time. Each step treats one level's hash as an oracle, even where a circuit above it computes that hash. This is the random-oracle heuristic. [The analysis of the tower](../recursion/short-proof-tower.md) grants it for the tower's own circuit files, and we assume it for those with the link and the lanes as well. Lemma (seal join) sketches how two or three such steps turn a theft under a seal into a forgery or a collision, under assumptions (J1)–(J6) and given the value proof's witness. Lemma (tower join) takes one more step to cover a top, value proof included, and also assumes (U1)–(U6). With (U8) as well, the second sketch simulates an honest block prover's top from public data, though the mempool and the batches still show rows.

Neither sketch gives a bound in bits. For the tower's own files, the analysis of the tower turns a round error of $2^{-132}$ into 64.9 bits of quantum queries at one level, beside $2^{80}$ classical calls. For supply integrity at depth 3 with a history proof, with the reductions' time charged and quantum RAM granted, it estimates 55.9 to 62.3 bits. The link and the lanes have the same round error, so a quantum bound by this route would give out near $2^{65}$ queries or sooner, long before the $2^{85}$ and $2^{108.7}$ of the bounds given witnesses.

The tower design admits a circuit file only after [a series of mechanical checks](../short-proofs/short-tower-block.md). Those checks are written for its own two wallet proofs. Files with the signature lane do not come under them, and have only the narrower check below.

**Supply integrity.** Could the added lane let a false value proof through? For this narrower question there is [a mechanical check](../../lean/recursion/graded-proof-towers), `okM`, which our circuit files for both schemes [pass](../../code/keys/either-order-signing/lane/check.out) when it runs as compiled code. For any file that passes it, Lean proves that witnesses can be extracted from tops, from batches with the signature lane and from value proofs, and that the batch stays sound for value proofs round by round, with the same round error as without the lane (`safeI`). Appendix D of [the page on the graded tower](../short-proofs/graded-tower-seal.md) has the bounds.

The theorem `OneFin` treats each level alone, with an ideal hash. `OneY` and `EndM` add up the three errors for one classical attacker, under a further knowledge hypothesis at each level. With the tower design's other terms for supply integrity, [we compute](../../code/keys/either-order-signing/bounds.py) that the sum reaches 1 at $2^{127.0}$ classical calls, but no theorem composes these steps with the ledger. A composition would use the heuristic once per level, and so would cover only our own circuit files. It would also assume that each file's program and the lane compute no oracle as code, that the tower design's checks of the value circuit pass, that each consensus branch has one circuit digest, and that blocks carry only tops. The check does not look at what the lane verifies, so it says nothing about spend authority, hiding or completeness, nor about the code of our verifier.

### The many-message scheme

For this scheme the proofs cover signatures in the clear, the two lanes and, given witnesses, accounts with a free link. [Its page](rerandomisable-lattice-signatures.md) has three results beyond those above. Theorem 11 there concerns a classical attacker who holds every seed but not the host's randomness. Even that attacker can make no further signature under an honest shifted key, assuming true randomness, Module-SIS at our parameters and a simulator for the link. Theorem 11′ bounds a second signature by the host itself. Theorem 12 gives a reduction to a Module-LWE instance of our own for one term of a quantum forgery bound, when no seed is opened and under a further assumption stated there.

### Open problems

1. **Privacy of whole payments.** Can an observer's view be simulated from what the tower design already leaks, together with the list in Appendix C? Beyond the hiding of rows and links, this needs privacy bounds for the tower design itself, which are open for quorums, for actions with no note behind them and for signing a payment again.
2. **Accounts with a bound link.** In the many-message scheme with its token, was every accepted group approved by a quorum, on this sighash and range? Lean's theorem for the free link (Appendix D) does not answer this, because a bound link reads part of the sighash and its group's hashes cover the token.
3. **Absorbing many-message rows.** Does the aggregator's proof yield a link, valid signatures and a token for each group, on the same keys? The signature lane is sound for these rows too (Appendix E), and what is missing is the step from a block proof to witnesses.
4. **The kit.** Does it open only to someone who has, for each signer, either the reply or the export? It needs two authentication codes against malleability, and it gives no protection against someone who sees both the kit and all its tags.
5. **The host's duties.** A many-message host must at least encrypt bound links before they leave, and must not trust its saved files. Which duties suffice?

## Appendix B. Numbers

These figures are measured, unless we say that they are computed or estimated. A group has two rows and four actions. Host times are for one core of a Xeon 8375C, and the provers use AVX-512 and GFNI. Devices run on [a Cortex-M4 emulator](../../code/shared/cortex-emulator/) with no wait states, and their cycles cover signing alone, without the checks of the plan.

### Wallet and device

|  | One-message | Many-message | Hash signer |
| --- | --- | --- | --- |
| [One row](../../code/shared/shifted-keys/means.out) | 7,232 bytes | 7,992 bytes | hidden |
| Authorization upload: [proof](../../code/keys/either-order-signing/link/files.out) + two rows | 36.7 + 14.5 kB | 37.1 + 16.0 kB | 72.0 kB |
| [Making that proof](../../code/keys/either-order-signing/link/times.out) | 46 ms | 52 ms | 96–99 ms |
| [Host's work after approval](../../code/keys/either-order-signing/hosts/times.out) | 0.2–0.4 ms | 2.6–4.4 ms | 96–99 ms |
| Bytes that change on signing again | 51.2 kB | 10.6 kB, for expiry or branch | 72.0 kB |
| Device cycles | 17 million | 35–52 million | 223–334 million |
| [Reply; export](../../code/shared/shifted-keys/README.md#format) | 4.7 kB; 6.0 kB | 5.4 kB; 4.5 kB | 17 kB; none |

The value proof adds 73.3 kB, so a one-message group [uploads](../../code/keys/either-order-signing/ledger/ledger.out) 124,476 bytes besides the transaction's body. Proving times are the fastest of 41 runs. Computing a link's witness takes 6 or 8 ms more, and in portable code the one-message link takes about 130 ms to prove. The carrier's time includes 2.1 ms to verify the link. The hash signer's proof is that of [the tower design's implementation](../../code/systems/tower-specification/times.out). Relays send a whole transaction again, however few of its bytes change.

In Tachyon, a key with its signature takes 96 bytes for each action, so 0.4 kB for four, and signing again changes 0.3 kB. Its device sends 64 bytes per signature and exports 64 bytes.

Device cycles depend on how much work is repeated to catch faults. For the lattice signers they are means at the expected number of trials, from costs fitted to the runs. The [one-message firmware](../../code/shared/shifted-key-device/measure.out) computes everything twice, in 16.7 million cycles, or 50 million at the 99th percentile. It needs 16 kB of RAM and 83 kB of flash, of which the matrix, at 1,024 bytes for each of 56 polynomials, takes 57. The [many-message firmware](../../code/keys/rerandomisable-lattice-signatures/device/measure.out) takes 35 million cycles if it repeats only the setup and the accepted trial, and 52 million with every trial run twice. It needs 33 kB of RAM and 100 kB of flash. The [hash signer](../../code/signing/stateless-hash-signer/device.out) takes 223 million cycles with two passes and 334 million with three, in 4.5 kB of RAM and 23 kB of flash.

### Blocks

|  | One-message | Many-message | Hash signer |
| --- | --- | --- | --- |
| Top for 128 groups | 95.5 kB | 95.8 kB | 95.4 kB |
| Top for 1,024 groups | 101.6 kB | 101.5 kB | 101.5 kB |
| Top for 4,096 groups | 126.7 kB | 127.5 kB | 126.0 kB |
| Proving a batch, per group | 5.3 ms | 5.6 ms | 5.0 ms |
| Proving the top for 1,024 groups | 1.8 s | 1.9 s | 1.7 s |
| Verifying it | 5.2 ms | 6.6 ms | 3.9 ms |

These are [medians of five runs](../../code/keys/either-order-signing/lane/times.out), and sizes vary by up to 1 kB between runs. The blocks of 4,096 groups repeat groups. [A separate seal](../../code/keys/either-order-signing/seal/seal.out) for the links and signatures of 1,024 groups takes 163 kB in the one-message scheme and 162 kB in the many-message scheme.

### Faults

Our theorems assume a device that computes correctly. Repeating work is a usual defense against fault attacks like those of [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355). It is only a partial defense: it misses a fault that lasts through both runs or that strikes the stored seed, and a fault in the code around the computation.

We injected one fault per run on the emulator. In the [one-message firmware](../../code/shared/shifted-key-device/fault_runs.out), when it computes everything twice, no single skipped instruction or flipped bit that we tried gave a second valid row. Four attacks did succeed. One skip in the loop that sends the reply, or one flipped bit of the address or length that it sends, makes it send the seed. A jump to that code gives away four of the seven polynomials of $s_1$. A skip that lasts through all trials gives away $s_1$ in one valid row. And 256 faults that each reset a bit read out the seed. The [many-message firmware](../../code/keys/rerandomisable-lattice-signatures/device/fault_runs.out) falls to the same four attacks. If it repeats only the accepted trial, a fault also shows whether a trial passed, which depends on the key. These tests do not cover every fault, real hardware or power analysis.

Shifting is no protection against the host or the link's prover, who know the shift. A row made under a fault can give them the device's own secret (Section 4 of [the page on deferred authorization](deferred-authorization-debts.md)). In the many-message scheme, anyone who learns the secret of a shifted key can sign its row again, and so can make at least the changes that need no new proof. Those are the expiry and the branch, and with a free link also the transparent outputs and the memo.

### Whole payments

One-message payments run on [the tower design's ledger](../../code/keys/either-order-signing/ledger/), with real proofs at every level. One block mines 72 payments, made in all six orders, under one proof of 95.7 kB, and another mines 1,024 payments under one of 101.6 kB. Many-message links and rows for 1,024 groups are [proved under one top](../../code/keys/either-order-signing/lane/lane.out) as well. The flows of those payments, with carriers, kits and both kinds of link, run in [a model](../../code/keys/either-order-signing/hosts/) with the real signer and ideal proofs. In the ledger program and in the model, the host and the devices share one process, and exports and plans pass unencrypted; the model encrypts only its kits and bound links. The build digest is a value handed to the signer, a constant in the ledger program, whereas Lemma (one reply per key) needs a digest that fixes the code.

## Appendix C. What leaks beyond the tower design

These are the leaks that we know of, on top of the tower design's own. They apply to both schemes unless we say otherwise, and whether the list is complete is the first open problem of Appendix A. It does not cover a payee's own range in a joint payment, or a bound link once it has been absorbed.

- **Anyone** knows that an account requires at most 2 of at most 16 keys, and that one group spends from one account.
- **The mempool** sees whether a transaction still has its rows, and how far its anchor has aged.
  - In the one-message scheme, a request that is saved and sent twice repeats its rows. New rows on the same sighash then reveal a new quorum or build. The same leak occurs if the host's random generator is stuck, so that its draws repeat. Two approvals on one sighash show their ranges.
  - In the many-message scheme, copies signed again on one plan can be linked. A remade link proof is visible, and a new link reveals an account with several keys. A second approval shows its range, and any ranges beside it that have no spends. A carrier that deviates can reveal the threshold and the first group, and a copy of its memory reveals the threshold.
- **The chain** shows which copy of a transaction was mined, if the block proof is unmasked. A malicious block prover can write rows into a masked one.
- **The prover of the top** sees the batches, with their rows.
- **The link's prover** sees the account: its key, its threshold, and the signers' seats, paths, salts, top bits, shifts and upgrade words (Appendix E). It also sees the range, the openings of two groups, the kinds of action, and as much of the sighash as the link reads. The prover of value sees no more than in the tower design.
- **Whoever records a request** to a device learns the account, its threshold and number of keys, the seat and, in the one-message scheme, the build. Requests can be linked to each other. For a shared account the recorder also gains the viewing key, permanently.
- **A member** of an account sees its list of keys and, in the one-message scheme, its own rank among the signers.
- **Whoever finishes** a one-message payment is normally the host, which holds the salts of a quorum. Another finisher would hold the unapproved transaction and its link, and would learn the threshold and the first group from the rows still missing. A many-message carrier learns the threshold, the range and which of that link's rows are dummies. A kit and one reply together show whether there is a single signer.
- **Whoever holds a saved plan** has its draws and seats. In the one-message scheme it also has the builds, any kept rows and the unapproved link. In the many-message scheme, with the exports and the viewing key, it has the seed of the token.
- **A malicious device** can leak bits through its signature, until that is absorbed under a masked proof.

## Appendix D. Lean

The [Lean proofs](../../lean/keys/either-order-signing) work in a model of devices, links and rows, given witnesses. Appendix E names the theorem beside each result that Lean proves in whole or in part. This appendix describes the model and the theorems that compose those results.

**Spend authority.** Barring collisions and preimages of zero, an accepted group on an enrolled account was approved by a quorum, or one of its transaction's rows is a forgery. This is proved for the one-message scheme (`auth`) and for the many-message scheme with a free link (`authS`), on the hypotheses that the sighash determines the groups and that numbers and keys are encoded injectively. A quorum is counted in seats, and seats with malicious or opened keys count toward it. The theorems `ledger` and `authority` carry the first result into a ledger, which is that of the [recursive design](../systems/recursive-design-specification.md) and not the tower's.

**Bounds on theft.** The theorems `auth_one_bound` and `auth_many_bound` bound the probability of theft in the classical random-oracle model, in the mean over the matrix, with one key for each seed and independent seeds. Theft here is the acceptance of a group whose link opens its actions to an enrolled account and a range, although no quorum approved that account and range on this sighash. No hash call of the model computes the sighash, so its collisions are not in the bounds, which show that the accepted groups are the approved ones only if the sighash determines the groups. The many-message bound is for the free link, with each group filed under one more hash, of the link's word and the signed message.

The attacker is a decision tree with a bounded number of queries. The lattice terms are the success probabilities of explicit reductions, which run the attacker once, or twice for the fork, and attack the first row of its output that opens an unopened key on a message on which the key never ran trials. Lean counts their queries and not their time. The problems are SelfTargetMSIS or Module-SIS, with a factor $\mathrm{e}(j+2)$ for $j$ opened seeds, and Module-LWE, with a factor $2\mathrm{e}N$ for $N$ keys. The fork puts its Module-SIS term under a square root, multiplied there by about 17 times the number of queries and trials. The hashes of accounts, groups and messages are arbitrary functions, and the probability that the attacker's run contains a collision among them, or a preimage of zero, stays as a term. That reading of the term needs injective encodings of numbers and keys, and groups with at least one action and one row (`Run.col`, `FreeLink.RunEither.col`).

Lean's free link and [our code](../../code/keys/either-order-signing/hosts/) hash different things. In Lean the rows sign the item $`\varphi_l`$ of Appendix E, whereas the link opens a separate hash over the group, its index and the previous group. The code's link opens $`\varphi_l`$ with zero in place of the sighash; there the rows sign a hash of that word and the sighash. Because Lean leaves the hashes arbitrary, they can be read as these two, and a collision among them is then a collision of the code's hash (`FreeLink.built_format`). In Lean's link the seed of a shift is an arbitrary function of the host's draw $\theta$, the parameters, the key, the group and the row. If it is $\theta$ itself, the attacker names any seed, including the one that the code derives.

The one-message bound is for the signer of Appendix E, with its masks, its tests and an exact simulator. It holds for any map from hashes to challenges with $`\Vert c\Vert_1\le 60`$, SampleInBall among them (`sib_eq`, `sib_l1`).

The many-message bound holds for any signer whose trials can be simulated up to a factor $\gamma$ each, and its main terms carry $\gamma^R$ for $R$ trials. That is the factor $\kappa$ in Theorem 9 of [the scheme's page](rerandomisable-lattice-signatures.md). The theorem `auth_many_signer` instantiates it with our keys, shifts and tests and with the integer tables of that page's Appendix B. Its test on a shift is the one in that page's algorithm $\mathsf{Rand}$ (`okOf_iff`). Its simulator reads no key, and draws each coefficient from a table of 256-bit weights. The factor is then at most $1+2^{-62}$ for $2^{94}$ requests of at most 512 trials, and the mean probability of the likeliest $w_1$ is at most $2^{-5344}$. The signer in this theorem draws its mask exactly from the tables' weights and omits the test on the mask's norm, and its last test may be any that passes within $33\cdot 2^{-173}$ below the exact rate. A key with $`\Vert t_{lo}\Vert>872`$ counts as opened, which for a uniform key has probability at most $2^{-256}$ (`tlo_tail`).

**The lanes.** Lean proves both lanes sound round by round, taking the committed bits as fixed (`lane_ok`, `sealML`, `sealMT`). The first is for a link lane that runs alone, and the other two assume property (H) of the base and the bounds on the lane's integer sums (Appendix E). It bounds each round's error before grinding, and the grinding that brings it to $2^{-132}$ is on paper. Two more results concern the links. If a one-message link circuit passes a mechanical check and its lane enforces the ring equation, then it states the link on the witness read off its bits (`ord_lane`). The integer equations of the many-message link give the relation that the forgery bound uses (`linkKey`).

## Appendix E. Equations and proofs

### The two link equations

A seat commits only to the top bits $h$ of a key. So the link is stated on $h$, and the low bits of the key move into the remainder of the rounding.

**One message.** Take the coefficients of $t$ in $[0,q)$, and write $`t=2^{11}h+t_{lo}`$ with $h=\lfloor(t+1023)/2^{11}\rfloor$, so that $`t_{lo}\in[-1023,1024]`$. The *link equation* is

```math
2^{13}t_1+e'=2^{11}h+Ar,\qquad r\in[-4096,4095],\quad e'\in[-5120,5119],
```

where a range applies to every coefficient. Its witness is $(r,e')$, and an honest host takes $`e'=e-t_{lo}`$. The rest of the link, (L1)–(L3) below, ties $h$ to the account.

**Many messages.** Here $`t=64h+t_{lo}`$ with $`t_{lo}\in[-32,31]`$, and the link proves

```math
512\,t_1+e'=64h+Ar,\qquad\Vert(r,e')\Vert^2\le 77356995.
```

The second condition, on the Euclidean norm, is the *cap*. The link also confines eight polynomials of $r$ to $[-192,192]$, and the other two, along with $e'$, to $[-287,287]$. An honest $r$ is drawn from $[-192,191]$, inside both ranges.

### The many-message signer

We restate the signer from Sections 3, 4 and 6 of [the scheme's page](rerandomisable-lattice-signatures.md), which has the full proofs. The secret $s$ is uniform on $[-2,2]$, and a value splits into high and low parts as $`\gamma\,\mathrm{Hi}+\mathrm{Lo}`$.

**Verifying.** A signature consists of $z_0$, $z_1$ and rounding hints. The verifier recomputes $\mu$, insists on the canonical encoding, and recovers $w_1$ and $\rho$. Besides the right parities, it requires $z_0$ in $[-8,7]$, fixed ranges for $z_1$ and $\rho$, and a norm $\Vert(z_1,\rho)\Vert$ of at most about 890,991. A further integer test ensures that $z_0$ has spectral norm at most 72.28, so that multiplying by $z_0$ stretches no vector by more than that.

**Signing.** Put $`F(y)=f(y_1,y_2)-y_0\,rk`$ and $v_i=X^i(1,x)$, so that $F(v_i)=0$. The target is a discrete Gaussian $D$, with standard deviation about 1.7 on $z_0$ and 12,446 elsewhere. A trial draws a mask $y$ from a distribution $\pi$ with $D\le\nu_0\pi$ on its support, and computes $`w_1=\mathrm{Hi}\,F(y)`$ and $c=H(\mu,w_1)$.

Then, for each $i$, it moves along $v_i$ to a random point whose coefficient $`y_{0,i}`$ has the parity $c_i$, or fails. Let $h_i$ be the probability of the point reached. Let $K_i$ be the probability of the point left, under a *reverse* distribution on that line which is evaluated but never sampled. The trial keeps its end point $z$ with probability

```math
\frac{D(z)\prod_iK_i}{W_0\,\pi(y)\prod_ih_i},\qquad W_0=\nu_0\left(\frac{(1+\eta)(1+\varepsilon)}{2}\right)^{256},
```

where $\eta$ and $\varepsilon$ are small tolerances. The signer puts $`\rho=z_2-\mathrm{Lo}\,F(z)`$, and starts again unless the signature passes the verifier's tests and fits its encoding. A signature takes [about four trials](../../code/shared/shifted-keys/means.out).

**Why this hides $x$.** A path from $y$ to $z$ is proposed with probability $\pi(y)\prod h_i$, and the test divides by exactly that. So the path is proposed and kept with probability $D(z)\prod K_i/W_0$, as if we had drawn $z$ from $D$ and walked backward. Each reverse distribution sums to one. Summing over all paths that end at $z$ therefore leaves $D(z)/W_0$, apart from two small losses, and the secret directions $v_i$ no longer appear.

This works only if the ratio is at most 1. On each line, $K_i$ is at most $1+\eta$ times the Gaussian, while $h_i$, which uses only points of one parity, is at least $2/(1+\varepsilon)$ times it. So $\prod K_i/h_i$ telescopes to at most $W_0D(y)/(\nu_0D(z))$, which is enough.

In all, $z$ is kept with probability at most $D(z)/W_0$ if $z_0$ is in range and $`z_0\equiv H(\mu,\mathrm{Hi}\,F(z))\pmod 2`$, and otherwise never. That bound depends only on $A$, $H$, $\mu$ and $rk$. The true probabilities fall short of it by at most $2^{-167.9}$ in total, because some masks lie outside the support of $\pi$ and the test is rounded.

**From a forgery to Module-SIS.** Take a single key, with its signatures simulated and $t$ made uniform. Adding $`t_{lo}`$ to the remainder in the forger's link gives $`r^{*}`$ and $`e^{*}`$ with $`512\,t_1+e^{*}=t+Ar^{*}`$. The verifier's equation then becomes

```math
[\,b_0-t\mid A\mid I\,]\,a=\gamma w_1,\qquad a=(z_0,\;z_1-z_0r^{*},\;\rho+z_0e^{*}).
```

Except with probability $2^{-256}$ per key, $`\Vert t_{lo}\Vert\le 872`$, and then $\Vert a\Vert\le 1595771\approx 0.1904q$. If both branches of a fork succeed, they give two such vectors for one $w_1$. With probability at least $1/17$ these lie within 1.458 times that bound of each other. If the two answers of $H$ differ, so do their parities, and their difference is a short nonzero vector in the kernel.

**Protocol duties.** For unforgeable messages to protect funds, the surrounding protocol must do three things. The message must name the one group that is spent, and the device must recompute it. Link and signature must be checked on the same $t_1$. And the link must tie that key to the group's owner. For hiding, the name of the group must also be unlinkable to someone who knows the seeds.

### The second barrier (sketch)

This barrier generalizes a hazard of deterministic nonces in joint Schnorr signing, described by [Maxwell, Poelstra, Seurin and Wuille](https://eprint.iacr.org/2018/068). A member who keeps only a seed derives its nonce $y$ from that seed and from the messages so far. Suppose that it later replies $y+cs$, for its share $s$, and that a partner picks a nonce in between. The partner runs the session twice, changing only its own nonce. The challenge $c$ changes and $y$ does not, so the two replies give $s$.

Our model makes these assumptions:

- Nonces are derived with one random oracle, and devices can be reset freely.
- Replies are linear in the secret and the nonces, and the nonces' coefficients are fixed before the challenge.
- No private value is drawn after the challenge, and only a few nonces are static.
- A guess at the key can be tested, and only the quorum takes part in a session.

Suppose that two members who keep only seeds answer one challenge with their shares. Take one whose last private nonce is drawn no earlier than the other's, and let it collude with the rest of the quorum against the other. They reset the victim's device and rerun the session with new values for that draw. The victim's private nonces depend only on messages sent before it, so they stay the same while the challenge changes. Its replies are then linear equations, which they solve for the key. So in this model, a secure protocol lets at most one such member answer each challenge.

[Nick, Ruffing, Seurin and Wuille](https://eprint.iacr.org/2020/1057) avoid the hazard outside the model: each signer proves that it derived its nonce correctly, using the code of the function that derives it. [Garillot, Kondi, Mohassel and Nikolaenko](https://eprint.iacr.org/2021/1055) do so for nonces derived with standard block ciphers. Arctic, by [Komlo and Goldberg](https://eprint.iacr.org/2024/466), leaves the model in another way: it needs an honest majority among the signers.

### Forgery in the one-message scheme

The signer is signer D of [the page that analyzes its output](../signing/device-shift-signer.md), with one parameter set and a uniform matrix. We build on [the page on shifting ML-DSA keys](stock-verifier-key-shift.md), at its set 87. In this section, conditions G1 and G2 and all numbered lemmas are that page's.

Put $Z=507783$ and $U=392960$. As in ML-DSA, the challenge is made in two layers: a digest $\tilde{c}=H(\mu,w_1)$ is expanded by SampleInBall into $c=\mathrm{ch}(\tilde{c})$. A witness of the *signature relation* on $(t_1,\mu)$ consists of $w_1$, with coefficients in $[0,15]$, and $z,u$ such that

```math
Az-c\,2^{13}t_1=2\gamma_2w_1+u,\qquad\Vert z\Vert_{\infty}\le Z,\qquad\Vert u\Vert_{\infty}\le U.
```

Every row that the verifier accepts outside the circuit gives such a witness (`ver_R` in Lean). That verifier also limits the number of hints and tests $t_1\in[1,1022]$, which the relation does not.

**Key slots.** Devices hold independent uniform seeds. Each device has 256 key slots, and there are $N$ in all. Account labels fill a device's slots in order of first use, and a filled slot is a *key*.

A chain of $k$ secrets, each of 256 bits, leads to a key. For $k=3$, random oracles derive an account seed from the device seed and the label, and a signer seed from the account seed. For $k=1$, the signer seeds are independent and uniform. Each secret is read only as a fixed field of the queries to its own oracle or domain, and the answers are its *children*.

The signer seed gives $\rho'$, $K_0$ and the salt $\kappa_0$, of 64 bytes each, and the export is $(t,\kappa_0)$. The secret $s$ comes from $\rho'$. The masks come from $K_0$, by way of two values $K\Vert rnd$ and $\rho''$, as in Section G of that page, with the build digest as the signer's version.

**Requests.** A request names a draw $\theta$, a row number $n$ and a two-byte counter $a$, with which the host tries shifts until $t_1$ is in range. It also fixes a message $\varphi$. All these have fixed lengths. With an oracle $F$ and the digest $pid$ of the parameters, the device computes 64 bytes

```math
sr=F(\theta,pid,\kappa_0,\mathrm{build},\varphi,n).
```

From $(sr,a)$, in two further domains of $F$, it derives the shift $r$ and a salt for the masks. It then computes $t_1$, the digest $kd$ of $t_1$, and $`\mu=H_{\mu}(kd,pid,n,\varphi)`$.

A trial queries $H$ at one *point* $(\mu,w_1)$. It succeeds, or fails in one of at most 16 ways. First comes a test that reads $\tilde{c}$ alone. After that the trial stops at the first failing polynomial, taking the 7 of $z$ before the 8 of the low part. Every build runs this trial, and its digest fixes its code.

**The signer game.** The attacker has quantum access to all oracles. By classical calls it can

- fill slots and get all exports;
- get any child of a device seed, except the account seed of any label, filled or not;
- get any child of a key's account seed, except a signer seed;
- run single trials of any key, choosing the build, the salt of the masks, $\mu$ and an index below the signer's limit $L$ on trials;
- open devices, and with them all their slots, up to $j$ slots in all.

It wins with an unopened key $i$, a shifted key $t_1$, a witness of the link equation for $t_1$ and the key's top bits $h_i$, and a witness of the signature relation on $(t_1,\mu)$, for a $\mu$ on which key $i$ ran no trial. A reply can be computed from the trials, the export and the request, so the game covers ordinary signing, and devices that are cloned or reset.

Let $Q$ bound the oracle queries, honest ones included, and $R_0$ the trials. Let $q_t$ bound the slots and the distinct tuples (key, build, salt of the masks, $\mu$) together. Write $`\varepsilon_{LWE}`$ for the advantage against ML-DSA-87's Module-LWE instance. Write $`\varepsilon_{ST}(\zeta)`$ for the probability of solving SelfTargetMSIS: given a uniform $t^{\circ}$, find a point and an $x$ with $f(x)-ct^{\circ}=2\gamma_2w_1$ and $`\Vert x\Vert_{\infty}\le\zeta`$. We take $\zeta=769537$, the bound stated for ML-DSA-87. Both refer to reductions that run all honest parties and simulate the oracles. We consider their time after the proof. Finally, $\bar{\chi}$ bounds the probability that two masks give the same $w_1$, in the mean over matrices (G2).

**Theorem (opened slots).** Let $N\le q_t\le Q$, $R_0\le Q$ and $Q\ge 100$. With $\mathrm{e}=2.718\ldots$, the signer game is won with probability at most

```math
\varepsilon_{sg}=2\mathrm{e}(j+2)\,(\varepsilon_{ST}(\zeta)+\varepsilon_0)+4\mathrm{e}N\varepsilon_{LWE}+44k^2Q^2N2^{-256},
```

where $\varepsilon_0=10R_0Q\bar{\chi}^{1/4}+R_0^2\bar{\chi}^{1/2}+73Q^2q_t2^{-512}$.

The reduction must plant its instance in the key that will be forged, and yet hand over the seed of any device that is opened. Guessing that key would lose a factor $N$ on SelfTargetMSIS. So it plants the instance in a random fraction of the slots, small enough to miss all the opened ones with constant probability. This adapts Theorem 2 of [the page on shifting ML-DSA keys](stock-verifier-key-shift.md), which plants it in a random half, as in the multi-user argument of [Kiltz, Masny and Pan](https://eprint.iacr.org/2016/191). With no key to open, [note 000001](../../../000001-threshold-ml-dsa/proofs/many-keys.md) plants one instance in all keys on a shared matrix.

*Proof.* **Extraction.** From a win, put $`x=(z-cr,\;c(e'+t_{lo})-u)`$. With $t_i$ the public key of slot $i$,

```math
f(x)-ct_i=Az-u-c\,(2^{11}h_i+Ar-e')=2\gamma_2w_1.
```

Since $c$ has weight 60, $`\Vert x_1\Vert_{\infty}\le Z+60\cdot 4096`$ and $`\Vert x_2\Vert_{\infty}\le U+60\cdot 6144`$.

**Marks.** Mark each slot independently with probability $p'=1/(j+2)$. The game does not read the marks. In a win, let $J$ be the first key with a successful trial at the winning point, if there is one; it is not $i$. Let $W'$ be the event of a win in which $i$ is marked, while $J$ and all opened slots are unmarked. Then

```math
\Pr[W']\ge p'(1-p')^{j+1}\Pr[\mathrm{win}]\ge(p'/\mathrm{e})\Pr[\mathrm{win}].
```

From here on, stop the game if a device with a marked slot is opened.

**True randomness.** Fix the marks, and let $M$ be their number, whose mean is $p'N$. The proof of Lemma 13 has a hop, by the one-way-to-hiding lemma, that replaces the children of secret uniform strings by fresh uniform strings, drawn in order of first use. Apply it $k$ times, down the chains of the marked slots, with at most $M$ strings each time. Apply it three more times, to their $\rho'$ and $K_0$, to $K\Vert rnd$ and to $\rho''$. Queries on unmarked strings count in $Q$. If $P$ and $P'$ are the probabilities of $W'$ before and after, then

```math
\sqrt{P}\le\sqrt{P'}+2Q\left(k\sqrt{M2^{-256}}+3\sqrt{q_t2^{-512}}\right),
```

and so $P\le 2P'+16Q^2(k^2M2^{-256}+9q_t2^{-512})$. Two strings of one layer are equal with probability at most $kM^22^{-257}+4q_t^22^{-513}$ in all. Adding twice this raises the constants 16 and 144 to 16.01 and 145. Now the marked keys are independent, and so are the masks of their distinct trials.

**Simulation.** By G2, the probability that some new trial of a marked key meets the point of an earlier trial is at most $R_0^2\bar{\chi}^{1/2}$. Otherwise $W'$ implies the event $W''$ of a win with $i$ marked, at a point where no marked key had a successful trial. Condition G1, that a trial can be simulated from the public key, holds with no error by Lemma 11, as the simulator can run the test on $\tilde{c}$ itself. So Lemma 1 simulates the trials of marked keys, programming $H$ only where they succeed, at a cost of $(\frac{3}{2}+2\sqrt{16})R_0Q\bar{\chi}^{1/4}$. It applies because $W''$ is computed from the public keys, the marks, the list of points and the oracles.

**Keys.** Draw one uniform $t^{\circ}$. For each slot $i$ in turn, if it is marked, replace $t_i$ by a uniform value, which is distributed as $t^{\circ}$ plus a fresh uniform value. Then replace that by $t^{\circ}+f(a_i)$, with $a_i$ drawn like $s$. A slot is marked with probability $p'$, and the distinguisher can draw the other marks and keys itself, so this costs $`2p'N\varepsilon_{LWE}`$.

Under $W''$ the winning point was never programmed, and $f(x-ca_i)-ct^{\circ}=2\gamma_2w_1$. The term $ca_i$ adds at most 120 to each bound on $x$, giving 753,663 and 761,720. Both are below $\zeta$, so this solves SelfTargetMSIS. Collect the terms, multiply by $\mathrm{e}/p'$, and use $`16.01\,\mathrm{e}<44`$. ∎

The proof is on paper. Lean has its classical counterpart inside `auth_one_bound`, for independent signer seeds ($k=1$) and with terms linear in the number of queries. It proves the extraction with these norms (`OneMessageSigner.g3`), exact simulation of trials (`trialS_simS`) and the bound on $\bar{\chi}$ (`g2`).

The factors are $2\mathrm{e}=5.44$ and, at $N=2^{30}$, $4\mathrm{e}N=2^{33.4}$. Lemma 12 gives $`\bar{\chi}<2^{-6143}`$, so $`\varepsilon_0<2^{-157}`$ even at $Q=2^{127}$ and $q_t=2^{94}$. With this $N$ and $k=3$, the last term, for guessing a seed, is $2^{-89.4}$ at $Q=2^{64}$. It reaches 1 at $2^{108.7}$ queries, where Grover's search for one of $2^{30}$ seeds takes about $2^{113}$.

The reductions' time is about linear in $Q$ if each has a random oracle of its own, as in Section A of [the page on shifting ML-DSA keys](stock-verifier-key-shift.md), and quantum RAM for the at most $R_0$ points that it programs. Without such an oracle, an exact simulation of quantum queries uses $2Q$-wise independent functions, which adds a term quadratic in $Q$, as [Kiltz, Lyubashevsky and Schaffner](https://eprint.iacr.org/2017/916) explain. For the Module-LWE distinguisher that is about $4Q^2$ multiplications (K6 of [the oracle lemmas](../quantum-proofs/quantum-oracle-kit.md)) in a field as wide as the 8,704 bits of an input to $H$. Charge one operation per bit, and model $`\varepsilon_{LWE}`$ as running time divided by $2^{229}$, the quantum core-SVP cost. The Module-LWE term then [reaches 1](../../code/keys/either-order-signing/bounds.py) near $Q=2^{90}$. A pseudorandom function would take less time and add its advantage. Against classical queries, lazy sampling keeps the time about linear.

Grover's search for a fixed challenge makes $`\varepsilon_{ST}`$ at least of order $Q^22^{-257}$ (Section H of the page on shifting ML-DSA keys). So the first term reaches 1 by about $2^{123.3}$ queries if one device is opened, and by $2^{112.3}$ as $j$ nears $N$.

The two upper derivations can instead be treated as pseudorandom functions, with advantage $`\varepsilon_{prf}`$ for one seed. Replacing them first takes $2p'N$ hops in the mean, so the bound holds with $k=1$ and a further term $`2\mathrm{e}N\varepsilon_{prf}`$.

The next lemma is what lets the device sign once per shifted key without counting.

**Lemma (one reply per key).** Give the attacker all seeds. Suppose that the build digest fixes the code, and that nothing faults. Except with probability $2^{-7600}$ over $F$ and $A$, any two approved runs of devices with the same $t_1$ have the same signer seed, build, $\theta$, $a$, $n$, $\varphi$ and reply, or they give a collision of $sr$ or of $\kappa_0$.

*Proof.* Fix two signer seeds and two pairs $(sr,a)\ne(sr',a')$. The shifts $r,r'$ are uniform, and independent of each other and of the keys. So the shifted keys agree with probability at most $p_r(A)$, the largest probability of any one $t_1$, over all $t$. As in Lemma 12,

```math
\mathbb{E}\,p_r^2\le\Pr\left[\Vert A(r-r')\Vert_{\infty}<2^{13}\right]\le\left(2^{-91}+(2^{14}/q)^8\right)^{256}<2^{-18400}.
```

A union bound over all $2^{512}\cdot 2^{1056}$ choices of seeds and pairs gives $2^{1568-9200}$. Outside this event, the two runs have the same $(sr,a)$. Barring collisions, they have the same input to $sr$, and hence the same signer seed. The reply is a function of these. ∎

Lean proves the bound on $\mathbb{E}\,p_r^2$ (`massR_sq`) and the last step (`one`). The union bound that joins them is on paper.

The signer game leaves one case open: a second row on a digest that the key has already signed. Let the attacker now reach unopened keys only by requests. A request runs trials up to the first that succeeds, shifts its response once, and replies if the verifier's tests on $z$, $u$ and the number of hints pass. Write $`\varepsilon_{SIS}`$ for the probability of finding a nonzero $x$ with $f(x)=0$ and $`\Vert x\Vert_{\infty}\le 1048336`$, the bound stated for the strong unforgeability of ML-DSA-87.

**Lemma (second row).** Consider a row that the verifier accepts at some $`\mu=H_{\mu}(kd,pid,n,\varphi)`$, under a $t_1$ that an unopened key $i$ computed in a request, and whose bytes are those of no reply of key $i$ on $\mu$. The attacker makes such a row with probability at most $`\varepsilon_{sg}+\varepsilon_{SIS}`$, plus the probability of a collision of $kd$ or of $`H_{\mu}`$.

*Proof.* The request's shift gives a witness of the link equation. Suppose first that key $i$ had no successful trial at the row's point $(\mu,w_1)$. The proof of Theorem (opened slots) uses the condition on $\mu$ only to know this, so it bounds the case by $`\varepsilon_{sg}`$.

Otherwise some request to key $i$ had a successful trial at this point, with mask $y$, shift $r$ and rounding error $e$. Barring collisions it had the same $t_1$, and it has the same $c$. Its shifted response $z^{\circ}=y+cs_1+cr$ and the remainder $u^{\circ}=\mathrm{Lo}(Ay-cs_2)+ce$ satisfy the equation of the signature relation, by Lemma 9(a), with $`\Vert z^{\circ}\Vert_{\infty}\le Z`$ and $`\Vert u^{\circ}\Vert_{\infty}\le\gamma_2-121+60\cdot 4096=507527`$. If $z\ne z^{\circ}$, then $(z-z^{\circ},u^{\circ}-u)$ is a nonzero solution of $f(x)=0$, with norm at most $2Z=1015566$. A reduction that holds every seed and is given only $A$ reads it off.

If $z=z^{\circ}$, then $u=u^{\circ}$. Lemma 9(d) fixes the row's hints, and by Lemma 9(e) they are the ones that the device computed. So the device's tests passed, and it replied with the same bytes, since the encoding is canonical. ∎

### From signatures to accounts

We now let the attacker make every link, and show, given witnesses, that it still needs a quorum's approval, with malicious members counted as approving. Only the first group of a range has to be signed by the account's keys. Each later group points back to the one before it, and the proof follows those pointers.

Hashes $H_x$ are domain-separated, with inputs of fixed length and 32-byte values, which we call *words*. A dot stands for an input that the link leaves free.

**Accounts.** A key enters an account through its *seat word* $`H_{\mathrm{place}}(H_{\mathrm{lk}}(\kappa,h),uw)`$. The salt $\kappa$ is computed from the export. The *upgrade word* $uw$ is reserved for a later change of signature scheme. It comes from another child of the account seed, and is free in the link. An account is $`\alpha=H_{policy}(\mathsf{t},rt,\cdot)`$, where $\mathsf{t}$ is its threshold and $rt$ is the root of a tree of depth 4 over seat words. An empty subtree is 0.

**Groups.** As in Sections 5, 7, 10 and 15 of [the tower design](../systems/tower-specification.md), each action has a commitment $`o_{\nu}=H_{ak}(\alpha,\cdot)`$ to its account. Group $l$, in the range $(lo,hi)$ with $lo\ge 0$, has the word and the item

```math
\mathsf{A}_l=H_{cell}(H_{rk}(H_{range}(\cdot,lo,hi),o_1,\ldots,o_4),\cdot),\qquad\varphi_l=H_S(\mathsf{A}_l,m,l,\mathsf{A}_{l-1}).
```

Here $`\mathsf{A}_{-1}`$ is the last group's word, and $m$ is the sighash, which every validator computes from the transaction's body. The *link relation*, on $\varphi_l$ and the shifted keys of rows $n=1,2$, has three parts.

- (L1) $\varphi_l$ and $`\mathsf{A}_l`$ open as above, with $`lo\le l<hi`$. All four commitments are to one $\alpha$, which opens to $(\mathsf{t},rt)$ with $\mathsf{t}\le 2$.
- (L2) Each row has an $h$, a witness of the link equation, and a seat word on $h$ with a path of four levels from seat $p_n$ to a root $rt_n$.
- (L3) If $l=lo$, then $rt_n=rt$ for $n\le\max(1,\mathsf{t})$, and the seats of these rows strictly increase. If $l>lo$, then $`\mathsf{A}_{l-1}`$ opens to the same $(lo,hi)$, with its first commitment to $\alpha$.

**The device.** To *enroll*, a device takes an approval, and builds $\alpha$ from a threshold $1\le\mathsf{t}\le 2$ and a list of distinct nonzero words that includes its own seat word. Since it cannot remember the account, it returns an *enrollment tag* on $\alpha$ and the label, under a child of the device seed.

To *sign*, it checks the tag and that $`lo<hi`$. It rebuilds $`\mathsf{A}_l`$ for $`lo\le l<hi`$, with this range and all commitments to $\alpha$, and then $m$ and the message $`\varphi=\varphi_{lo}`$. It takes an approval, at which point we say that the key has *logged* $(\alpha,m,lo,hi)$. Only then does it run trials, and no other call runs any.

Calls read a key's chain of secrets only through its export, its trials and the other children that the signer game hands out. Every call whose output depends on an account seed either takes an approval, which fills a slot with that seed's label, or checks a tag on that label. We assume that at most 256 labels are approved on each device.

**The account game.** The attacker makes any of these calls on any bytes, grants the approvals itself, and opens devices as before. It outputs a transaction's body and, for every group $l$, two shifted keys and a witness of the link relation. For each row it also gives a witness of the signature relation, on the same $t_1$ and at $`\mu=H_{\mu}(kd_n,pid,n,\varphi_l)`$. The throwaway keys of dummy rows are the attacker's own.

An account is *honest* if an unopened key enrolled it, and its seats are those listed in that enrollment. A seat is *malicious* if its word is not the seat word of an unopened key. The attacker wins if some group's link opens an honest $\alpha$ and a range $(lo,hi)$, although the seats that are malicious or hold a key that logged $(\alpha,m,lo,hi)$ number fewer than $\mathsf{t}$.

**Theorem (accounts).** The account game is won with probability at most $`\varepsilon_{cr}+\varepsilon_{tag}+\varepsilon_{sg}`$. Here $`\varepsilon_{cr}`$ is the probability of a collision of an $H_x$ or of $`H_{\mu}`$, or a preimage of 0, among the hashes in the witnesses, those computed by validators and devices, and those that give the keys' seat words. And $`\varepsilon_{tag}`$ is the probability that a device not yet opened accepts a tag on an account and label for which it issued none.

*Proof.* Exclude both events, and start from the winning group $l$. By (L1), its link opens $\varphi_l$ to the words in the body. If $l>lo$, then (L3) and the link of group $l-1$ open $`\mathsf{A}_{l-1}`$ in the same way, so that link has the same $(lo,hi)$ and $\alpha$. Descend to group $lo$, whose link opens $\alpha$ to the enrolled $(\mathsf{t},rt)$.

Compare the path of each row $n\le\mathsf{t}$ with the enrolling device's tree, from the root down. It cannot enter an empty subtree, since 0 would then be a hash value, so it ends at the listed word of its seat. These rows therefore sit at $\mathsf{t}$ distinct listed seats. In a win, one of them holds an unopened key $i$ that did not log $(\alpha,m,lo,hi)$, and its seat word opens to $h_i$.

Suppose that key $i$ ran a trial on that row's $\mu$. Its request then had the same item $`\varphi_{lo}`$, and so the same $`\mathsf{A}_{lo}`$, $m$ and $lo$. The device rebuilt $`\mathsf{A}_{lo}`$ from its own range and account, which must be $(lo,hi)$ and $\alpha$, and logged them. This is a contradiction, so the row wins the signer game.

It remains to run the account game inside the signer game. A wrapper answers the device's calls from exports, other children and trials, and runs opened devices from their seeds. On an unopened device it refuses any unapproved call on a label that fills no slot, as the device does when no tag is forged. ∎

Lean proves the first three paragraphs of this proof as `refine` and `auth`, for any hashes. Its devices accept any account that a request names, so it has no enrollment tag and no term for one. For each of 34 checks and hash inputs of the link, the rows and the device, deleting it gives a counterexample in a toy instance ([`auth_mut`](../../lean/keys/either-order-signing/SigningProofs/RuleMutants.lean)).

The figures above leave out $`\varepsilon_{cr}`$, which is a term for 32-byte digests. For random functions it reaches 1 at about $2^{128}$ classical or $2^{85}$ quantum queries. To get from accounts to notes, we use the value proof. It ensures that spending a note of $\alpha$ puts a commitment to $\alpha$ into $`\mathsf{A}_l`$ (see the proof of Lemma 7 in [the end-to-end analysis of the tower design](../systems/tower-design-end-to-end.md)). Barring collisions, the link then opens this same $\alpha$.

### The link lane

The link lane proves a ring equation inside a proof over the binary field $`\mathbb{F}=\mathbb{F}_2(\mathsf{x})`$, of size $2^{128}$. It breaks the equation into many small integer equations, moves these into the exponent of $\mathsf{x}$, as [Bloemen et al.](https://eprint.iacr.org/2026/2141) also do, and proves the resulting products by sumcheck.

The lane adds blocks of committed bits to the wallet proof in Section 4 of [the page on the tower's inner protocols](../short-proofs/tower-inner-protocols.md). Each integer is a sum of bits with fixed weights. For $r$ these are $2^0,\ldots,2^{11},-2^{12}$, and for $e'$ they are $2^0,\ldots,2^{11},1024,-5120$. The possible sums are exactly the ranges of the link equation, so no range needs checking. The integers $h$ and $t_1$ have 12 and 10 binary weights. The bits of $h$ are the very bits that are hashed, and those of $t_1$ are also public.

**Stages.** The equation to prove is $y=Ax$ in $R_q^8$, with $x=r$ and $y=2^{13}t_1-2^{11}h+e'$. Written out, each coefficient of $Ax$ is a sum of 1,792 terms. A number-theoretic transform cuts this to at most 16: we evaluate $x$ at the roots of $X^{256}+1$ in two stages, multiply by $A$ there, and interpolate in two more.

Let $\psi$ have order 512 modulo $q$, and write $x[a,b]$ for the coefficient at $16a+b$, with $`a,b<16`$. For each polynomial, the prover commits to arrays $u_1,\ldots,u_4$ of 23-bit integers such that, modulo $q$,

```math
\begin{aligned}u_1[a,b]&\equiv\sum_{a'}\psi^{16(2a+1)a'}x[a',b],\\ u_2[a,s]&\equiv\sum_b\psi^{(2a+1+32s)b}u_1[a,b],\\ u_{3,i}[a,s]&\equiv\frac{1}{256}\sum_jA_{ij}(\psi^{2a+1+32s})\,u_{2,j}[a,s],\\ u_4[a,b]&\equiv\sum_s\psi^{-32sb}u_3[a,s],\\ \psi^{16a'}y[a',b]&\equiv\sum_a\psi^{-(2a+1)b-32aa'}u_4[a,b].\end{aligned}
```

Each congruence becomes an integer equation $S=0$, linear in bits. We replace each bit's coefficient by a small residue modulo $q$, and subtract $q$ times a committed quotient of 6 or 7 bits, in two's complement. When it loads a circuit file, the verifier checks three things.

- (N1) Whatever the other bits are, the quotient fits in its bits.
- (N2) $`|S|<2^{32}-1`$ for all values of the bits.
- (N3) $\mathsf{x}$ has order $2^{128}-1$.

**Lane rows.** An exponent has room for four such equations $S_0,\ldots,S_3$, as digits in base $2^{32}$, and together they make a *lane row*. If a bit $b$ has coefficients $\tau_0,\ldots,\tau_3$ in them, put $\tau=\sum 2^{32i}\tau_i$. The bit gives the *factor*

```math
1+b\,(\mathsf{x}^{\pm\tau}+1)=\mathsf{x}^{\pm b\tau},
```

which goes on the left side with a plus sign, or on the right with a minus. A constant term gives a constant factor. The lane row says that the products of the two sides are equal.

**Lemma (lane rows).** Given (N2) and (N3), any bits that satisfy the lane rows have $y=Ax$. Given (N1), bits with $y=Ax$ can be extended to satisfy them.

*Proof.* By (N3), a lane row says that $\sum 2^{32i}S_i\equiv 0$ modulo $2^{128}-1$. By (N2), the sum is smaller in size than $`(2^{32}-1)\sum_{i<4}2^{32i}=2^{128}-1`$, so it is 0. Then $2^{32}$ divides $S_0$, which forces $S_0=0$, and so on for the others.

Now $(2a+1+32s)(16a'+b)\equiv 16(2a+1)a'+(2a+1+32s)b$ modulo 512. So $u_2[a,s]\equiv x(\psi^{2a+1+32s})$, and these are the values of $x$ at the 256 roots of $X^{256}+1$. Then $u_3$ holds the values of $Ax$ divided by 256, and the last two stages interpolate, by the same identity. For the converse, take the residues in $[0,q)$ and their quotients. ∎

Lean proves the first claim in two steps, from lane rows to integer equations (`row_eqs`, with (N3) as `order128`) and from these to the link equation with its ranges (`stages_link`). For the converse it shows that residues exist for all five stages (`stages_fill`), with integer quotients, and that a sum in $[-q2^c,q2^c)$ splits into a residue on 23 bits and a quotient on $c+1$ bits (`fill`). That each stage's sum lies in this range is (N1).

**The many-message link.** Here $y=512t_1-64h+e'$ lies in $R_q^6$. Split $x=x_0(Y)+Xx_1(Y)$ with $Y=X^2$, and transform both halves at the 128 roots of $Y^{128}+1$, by the same stages on arrays of 16 by 8. The third stage uses $`(Ax)_0=A_0x_0+YA_1x_1`$ and $`(Ax)_1=A_1x_0+A_0x_1`$. The last two polynomials of $r$ are treated like those of $y$, and pass through stages 4 and 5. Those stages are a bijection modulo $q$, so the $u_3$ of such a polynomial is its transform divided by 128, which the third stage reads. The lemma holds with the same proof.

**The cap.** The cap needs squares, but a factor must be affine in bits. The small case $(b-b')^2=b\oplus b'$ shows the way, since XOR is linear in a binary field. In general $bb'=(b+b'-(b\oplus b'))/2$, so any weights $\omega_p$ that sum to 0 give

```math
\Big(\sum_p\omega_pb_p\Big)^2=-\sum_{p<p'}\omega_p\omega_{p'}\,(b_p\oplus b_{p'}).
```

The weights $1,2,4,\ldots,64,65,-192$ and $1,2,4,\ldots,128,32,-287$ each sum to 0, and give exactly the link's ranges $[-192,192]$ and $[-287,287]$.

Cut the coefficients of $(r,e')$ into 128 parts, and spend the cap part by part. Further lane rows say that $`P_d+(\text{squares of part }d)=P_{d-1}`$, where $`P_{-1}`$ is the cap and each $P_d$ is an unsigned integer of 27 bits. They meet (N2), using unsigned partial sums wide enough for all values. Together they give $`\Vert(r,e')\Vert^2=P_{-1}-P_{127}`$, and they have a solution exactly when the cap holds. Lean proves that these integer equations give the many-message link equation, its ranges and the cap (`stages_linkCap`), and the converse (`stagesCap_fill`).

**Claims and rounds.** Both lanes use the language of Section 2 of [the page on inner protocols](../short-proofs/tower-inner-protocols.md). The prover commits to a *table*. The verifier keeps a running *claim*, which is a value together with a function of the table that should equal it, and their difference is the *defect*. A round is *faithful* of degree $d$ if it turns a nonzero defect into a nonzero polynomial of degree at most $d$ in its challenges, unless a check fails. We give each round's degree in square brackets. By Lemma 1 there, a protocol of faithful rounds is *sound for tables*: if the table is not a witness and no challenge hits a root, then a check fails or the last claim is false. Each *grinding bit*, a further challenge bit that must be zero, halves the error of its round.

Faithful rounds are built from six moves. (M) merges claims with random weights, (I) is a round of sumcheck, and (O) opens a claim into its parts. (P) removes one factor from a product, (R) rewrites by an identity, and (Z) hides a message under committed *pads*. Sum, eq and radix rounds are kinds of (I). A tilde marks a multilinear extension, $\tilde{f}(r)=\sum_i\mathrm{eq}(r,i)f(i)$, and eq rounds *renew* the point $r$ by replacing it with their challenges.

**The protocol.** Lane rows are indexed by $(\varrho,d)$, with $`\varrho<32`$ and $`d<2^D`$, where $D=8$ for two keys. For each $d$ there are 128 *nodes* $\mathsf{N}(n,d)$, which lane rows may share. A node is a product of 64 factors with public constants, arranged as a tree of arity 4 and depth 3, and missing entries are 1. A lane row selects ten nodes $m_a(\varrho,d)=\mathsf{N}(\pi_a(\varrho),d)$, five for each side. Unused lane rows have all $m_a=0$. The protocol descends from lane rows to nodes, and down the trees to the bits. Let $\xi$ be the first $D+5$ challenges of the wallet proof's step 1.

1. **Join the running claim.** Along with the wallet proof's challenge $\eta$, the verifier draws $\mu_1$ and $\mu_2$. The claim gains the term $`\mu_1\sum\mathrm{eq}(\xi;\varrho,d)\,(\prod_{a<5}m_a+\prod_{a\ge 5}m_a)`$, with value 0. It also gains $\mu_2$ times the constraints that the committed bits of $t_1$ equal the public ones. These are packed 128 at a time, and merged by eq weights in the first challenges.
2. **Descend to the nodes.** Renew $\xi$ by $D+5$ eq rounds [5]. The prover sends $m_0,\ldots,m_9$, and the verifier draws $y$ [10]. It adds $`\mu_1(\prod_{a<5}m_a+\prod_{a\ge 5}m_a)+\sum y^{a+1}m_a`$ to the value, which cancels the products and claims the ten values in their place. The lane's term is now $`\sum_{n,d}c(n)\,\mathrm{eq}(\xi;d)\prod_{k<4}f_k(n,d)`$, where $c$ is public and the $f_k$ are a node's children.
3. **Descend the trees.** Run $D$ eq rounds [4] and 7 radix rounds of type $(2,5)$ [5], which leave $`s_0\prod\tilde{f}_k`$ for a public $s_0$. The prover sends $f_0,\ldots,f_3$, and the verifier draws $y$ [7]. It adds $s_0\prod f_k+\sum e_kf_k$ to the value, where $`e_k=y\,\mathrm{eq}((y^2,y^4),k)`$. The point gains the coordinates $(y^2,y^4)$, and $s_0$ becomes $y$. Repeat for the two lower levels, using $D+9$ and then $D+11$ eq rounds [4].
4. **Rejoin the wallet proof.** Steps 2 and 3 end before its last layer, layer 0. The factors are affine in bits, so once constants move into the value, the lane's term is linear. With the term of $\mu_2$, it enters the claim of layer 0 as the glue term enters that of layer 2 in the wallet proof's step 2, again rejecting $`r_j\in\{0,1\}`$. After layer 0, a radix round of type $(3,2)$ [4] folds the digit that tells a lane block from the two parts of a hash call's block.

To hide the witness, round messages carry pads, and sent values are masked by *blinding entries*. These are two unused lane rows and, at each level, two indices under nodes that no lane row selects. They hold pads, with one 0 in each product.

**Shared steps.** A step of the lane may run alone, or share a step of the wallet proof's layers 3, 2 and 1, which then fold one bit per round. An *appended* step has both messages and independent challenges, and the value gains both increments. A *merged* step has one challenge, and one message for the sum $\mathsf{h}$ of the two round polynomials. That sum is tied to the value by the lane's rule $\mathcal{L}(\mathsf{h})=(1+\xi_0)\mathsf{h}(0)+\xi_0\mathsf{h}(1)$. Here $\xi_0$ is the lane's current coordinate, or the constant $`\mathsf{a}_1`$ of its radix round, and the verifier rejects $`\xi_0\in\{0,1\}`$.

The wallet proof adapts to this rule. Its radix rounds take $(1+\xi_0,\xi_0)$ as their constants. An eq round at the coordinate $r_0$ multiplies its polynomial by

```math
\epsilon(Y)=\frac{(1+r_0)(1+Y)}{1+\xi_0}+\frac{r_0Y}{\xi_0},
```

and the factor $\epsilon(y)$ stays on its weights.

**Theorem (link lane).** Let the public inputs be fixed before the first challenge. The wallet proof's protocol with the lane is sound for tables, for its own constraints, the lane rows and the constraints on $t_1$. Its rounds have the degrees in brackets, and a shared step has the larger of its two. With $\lceil\log_2d\rceil+4$ grinding bits, a round of degree $d$ has error at most $2^{-132}$.

*Proof.* We check that every round is faithful. The new constraints are merged by the first challenges, linearly in each, and join the claim under monomials of their own: this is (R) and (M). The lane's sumcheck rounds are (I) with $\mathcal{L}(1)=1$, so all other terms of the claim pass through them unchanged.

When the prover sends $f_0,\ldots,f_3$, whose true values are $`f_k^{*}`$, a defect $e$ becomes

```math
e+s_0\Big(\prod f_k+\prod f_k^{*}\Big)+\sum e_k(f_k+f_k^{*}).
```

The $e_k$ are a basis of the span of $y,y^3,y^5,y^7$. So if this polynomial is zero, then $`f_k=f_k^{*}`$ for all $k$, and hence $e=0$. The same holds for the $m_a$, with the weights $y^{a+1}$. Stepping down a level is (R). The sum $`\sum e_k\tilde{f}_k`$ is $y$ times the extension of the children's table at the longer point, plus public multiples of 1 and of the pads at blinding entries, and at Boolean points each child is the product of its own entries. Blinding entries have product 0 for all pads, so they change no lane row.

Any step that runs alone turns $e$ into $e+\mathsf{D}(y)$, and if $\mathsf{D}$ is constant then it is 0, as are the defects that join at that step. For (I) this holds because $\mathcal{L}(\mathsf{D})=0$, and for (P) and the steps that send values, by comparing coefficients. An appended step gives $e+\mathsf{D}(y)+\mathsf{D}'(y')$, which is the zero polynomial only if $\mathsf{D}$ and $\mathsf{D}'$ are both constant. A merged step is (I) for the sum, since an eq round's polynomial $g$ has

```math
(1+\xi_0)\,g(0)\epsilon(0)+\xi_0\,g(1)\epsilon(1)=(1+r_0)g(0)+r_0g(1),
```

and $g\epsilon$ has degree 3. Defects that are still waiting to join the claim are multiplied by $\epsilon\ne 0$, and have degree 2. Step 4 is a rewrite followed by (I), and Lemma 2 of that page, which passes from bits to committed symbols, holds for any weights. ∎

Lean proves steps 2 and 3 sound round by round, with these degrees and the blinding entries, for a lane that runs alone (`lane_ok`), and proves that a true claim is not counted as lost (`lane_live`), so that this soundness statement has content. Of the shared steps it has the identity for $\epsilon$ (`Round.merged`), and the rest is on paper.

The theorem is about a protocol. To apply it to a particular circuit file and verifier, we assume the following.

**Assumption (built link).** The link's circuit file, as fixed by its digest, has the lane described above (its weights, coefficients and nodes), the signer's matrix, and constraints that state (L1)–(L3). The verifier runs this protocol, and itself writes the rows' $t_1$ and the body's item into the public inputs. The rounds that open the commitment, in Theorem 1 of [the page on inner protocols](../short-proofs/tower-inner-protocols.md), have error at most $2^{-132}$ at the link's dimensions.

For [our link](../../code/keys/either-order-signing/link/), the two checks that `ord_lane` assumes [return true](../../code/keys/either-order-signing/link/check.out) on the one-message file, run as compiled code, and one of them fails on each of ten altered copies. They cover the hash constraints and the description of the lane. The nodes and the verifier are tested: each false witness is refused, and accepted once the part that should refuse it is removed (all the hash constraints, the lane rows of one or two stages or of the cap, or the constraints on $t_1$) or, for a range, widened by one weight.

### The signature lane

The signature lane checks all the rows under an aggregator's proof at once, and commits to no intermediate value of their ring arithmetic. It merges their equations into a single claim, and carries that claim through three fields. In a large prime field, sumcheck removes the product $ct_1$ and leaves a weighted sum of bits. In a binary field whose multiplicative group has that prime order, the sum moves into the exponent. Finally the claim crosses to $\mathbb{F}$, where the bits are committed. A related lane is built on [the page on proving a hidden signature](../signing/product-lane-signature-proof.md).

**The base.** The lane extends a *base* protocol, such as the batch protocol in Section 5 of [the page on inner protocols](../short-proofs/tower-inner-protocols.md). That protocol runs one *program* many times, and proves its Keccak calls on tables In and Out of their inputs and outputs. We call each run a *batch slot* (a *copy* there), and need one property of the base.

- (H) Start from a claim of the form that its step 1 leaves, at any point and value, with any weights on the constraints and on the bits of In and Out. Then all later rounds are faithful. Absent batch slots count as zero, constants included.

The proof of Theorem 2 there gives (H) when the number of batch slots is a power of two and none is absent.

Let there be $n\le 2^{14}$ batch slots, and put $L=\lceil\log_2n\rceil$. Each runs the link's verifier and, for $T\le 2$ rows, the Keccak calls for $\mu$, for $\tilde{c}$ and for one block of SampleInBall's stream. Some 64-bit words of In and Out are its *lane words*, whose bits in slot $j$ we write $b_j(i)$. They hold $t_1$, and $w_1$ as it is hashed. They hold each coefficient $c_d$ as bit $2d$ minus bit $2d+1$. They hold $z+Z$ and $u+U-1$ on 19 binary weights and one more, $2Z+1-2^{19}$ and $2U-2^{19}$ respectively. By Lemma 10 of [the page on proving a hidden signature](../signing/product-lane-signature-proof.md), the possible values are exactly those with $`\Vert z\Vert_{\infty}\le Z`$ and $`-U<u\le U`$.

Number the rows by $`\nu<nT`$, so that row $\nu$ lies in slot $\lfloor\nu/T\rfloor$. With $A$ centered, its equation has the error

```math
E_{\nu}=Az-2^{13}ct_1-2\gamma_2w_1-u\quad\text{over }\mathbb{Z}[Y]/(Y^{256}+1),
```

which we must show to be 0 modulo $q$. On loading, the verifier checks that $`Z\max_k\Vert A_k\Vert_1+2^{32}<2^{51}`$, where $A_k$ is the part of $A$ that gives polynomial $k$ of $Az$. So $`|E|<2^{51}`$ for all bits.

**The ball constraints.** These ensure that $c$ really is the challenge. SampleInBall takes 60 signs $`\sigma_{\iota}`$ from the start of its stream, and then shuffles. For each index from 196 to 255, it reads bytes until one is at most that index, and makes a swap at the position that this byte names. How many bytes it skips depends on the data, so the circuit carries a counter of the swaps that remain.

Let $`\beta_{\tau}`$, for $`\tau<128`$, be the block's bytes after the signs. The prover supplies a counter byte $`D_{\tau}`$ and a byte of carries $`C_{\tau}`$ for each, and $`D_{-1}=59`$. Write $`p=D_{\tau-1}`$ and $`p'=D_{\tau}`$. Majority gates make $`C_{\tau,b}`$ the carry out of bit $b$ of $`\beta_{\tau}+(p\bmod 64)`$. The bit $`a_{\tau}=p_0+p'_0`$ says whether the byte is taken, and the constraints on bits are

```math
a_{\tau}=(1+C_{\tau,7})(1+p_6),\qquad p_{b+1}+p'_{b+1}=p'_b(1+p_b)\ \text{ for }b<6,\qquad p'_7=0,
```

along with $`D_{127}=127`$. Products of bits then select the positions $`j_{\iota}=\sum_{\tau}[p=59-\iota]\,a_{\tau}\beta_{\tau}`$. Starting from the zero vector, in the two-bit code, step $`\iota<60`$ reads $`v=c[j_{\iota}]`$, replaces it by $`(-1)^{\sigma_{\iota}}`$, and adds $v$ at position $196+\iota$. The result must equal the lane words of $c$.

**Lemma (ball).** The ball constraints have a solution if and only if SampleInBall ends within 136 bytes, and then $c$ is its output.

*Proof.* Reading $`p_b+p'_b`$ as a borrow, the constraints say that $`p'=p-a_{\tau}`$ modulo 128. By induction, the counter runs down through $59,\ldots,0,-1$, and $`a_{\tau}=1`$ exactly when $p\ge 0$ and $`\beta_{\tau}\le 255-p`$. That is SampleInBall's test at index $255-p$. The constraint on $`D_{127}`$ says that 60 bytes were taken, one for each $p$. Position $196+\iota$ is zero before step $\iota$, so each step is the right swap, with $v=0$ if $`j_{\iota}=196+\iota`$. ∎

Lean proves this lemma as `ball_rows`, over bits, for a sampler that equals the SampleInBall of [note 000014](../../../000014-standards/) under the cap (`sib_eq`). It also proves that [our program](../../code/keys/either-order-signing/lane/) states the constraints on each byte (`gates_iff`), and the others are [tested](../../code/keys/either-order-signing/lane/slot.out) one at a time.

**The protocol.** It runs once the table and the statement are fixed, in place of the base's step 1. Let $\mathsf{M}$ be the prime $2^{127}-1$. Let $`K'=\mathbb{F}_2[X]/(P')`$ with $P'=X^{127}+X+1$, a field in which $g=X$ has order $\mathsf{M}$. A 128-bit challenge is cut to 127 bits for $`\mathbb{F}_{\mathsf{M}}`$, or reduced modulo $P'$ for $K'$. It then hits one of $d$ roots with probability at most $(d+1)2^{-127}$ or $`d\,2^{-127}`$. Absent batch slots and rows are zero.

1. **Merge the congruences.** With random integer weights, a false congruence would slip through about once in $q$ tries, so we use polynomials. The verifier draws $`e'_a`$ for $`a<\lceil nT/64\rceil`$, 64 values $`e''_b`$, 8 values $\rho_k$ and 256 values $\omega_i$ [4]. It reads each as a polynomial in $X$ of degree at most 15, with signed bytes as coefficients. Put $`e_{64a+b}=e'_ae''_b`$ and $`\Phi=\sum e_{\nu}\rho_k\omega_iE_{\nu,k}[i]\in\mathbb{Z}[X]`$.

   The prover sends the quotient $V'\in\mathbb{Z}[X]$, of degree at most 60 and with coefficients of size at most $2^{100}$. The verifier checks both bounds and draws $`x\in\mathbb{F}_{\mathsf{M}}`$ [60], and the claim is that $\Phi(x)=qV'(x)$.

2. **Remove the product,** over $`\mathbb{F}_{\mathsf{M}}`$, where $\mathrm{eq}(r,i)=\prod(r_ji_j+(1-r_j)(1-i_j))$. Eight sum rounds on $i$ [2] and (O) leave weights $W_i=\mathrm{eq}(\cdot,i)$. Put $\eta(i)=-2^{13}W_i$ and, because $Y^{256}=-1$, $\eta(256+i)=2^{13}W_i$. A row's product term is then $`\sum_{m,d}\eta(m+d)\,t_1[m]\,c_d`$, where $t_1[m]$ is summed over $k$ with weights $\rho_k(x)$. Give the linear terms the weight $\mathrm{eq}(0,m)$.

   Eight sum rounds on $m$ [2], low bit first and with challenges $`x_{\tau}`$, fold $`\eta(i):=(1-x_{\tau})\eta(i)+x_{\tau}\eta(i+2^{\tau})`$. They leave $`\sum_{\nu}e_{\nu}(\mathsf{a}_{\nu}\mathsf{b}_{\nu}+\Lambda_{\nu})`$, with $\mathsf{a}$ linear in $t_1$, $\mathsf{b}$ in $c$, and $\Lambda$ in $(z,u,w_1)$. Run sum rounds on $\nu$ [3], open the three values by (O), and merge them by (M) [2]. Once constants are moved, the claim is that $\sum_jy_jS_j=v$, where $S_j=\sum_i\kappa(i)b_j(i)$ and $y_j,\kappa(i)\in[0,\mathsf{M})$ are public.

3. **Move to the exponent,** over $K'$. Put $G_j=\prod_i(1+b_j(i)(g^{\kappa(i)}+1))$, which is $g^{S_j}$, and $`B_{\beta}=\prod_j(1+y_{j,\beta}(G_j+1))`$, where $`y_{j,\beta}`$ is bit $\beta$ of $y_j$. The prover sends $`B_0,\ldots,B_{126}`$. The verifier checks that $`\prod B_{\beta}^{2^{\beta}}=g^v`$, and merges the values, with $`B_{127}=1`$, by eq weights in 7 challenges [7].

   Product layers ([2], [1]), as in Section 6 of the page on inner protocols, descend the binary trees of these products, over $j$ and then over $i$. The first layer over $i$ has a public weight on $j$, and uses sum rounds [3]. The last renews the point $\varsigma\in(K')^L$ on $j$, with one challenge per round. Sum rounds on $i$ [2] leave a claim on a public multiple of $\tilde{b}(\varsigma,\xi)$.

4. **Cross to the base.** The field $K'$ does not embed in $\mathbb{F}$, but $`\mathbb{F}_2[X]`$ maps to both. Let a hat lift an element of $K'$ to a polynomial of degree below 127. Split $i$ into a word $w$ and a bit $\iota$, and $\xi$ likewise into $\xi'$ and $\xi''$. Put $`V^{*}=\sum b_j(w,\iota)\prod_{\tau}(1+j_{\tau}+\hat{\varsigma}_{\tau})\,\widehat{\mathrm{eq}(\xi',w)}\,\widehat{\mathrm{eq}(\xi'',\iota)}`$, of degree at most $252+126L$.

   The prover sends $V$, honestly $`V^{*}`$, in $n_V=\lfloor(380+126L)/128\rfloor$ words of 128 bits. The verifier checks the claim on $V\bmod P'$ and draws $\vartheta\in\mathbb{F}$ [$`128n_V`$]. The base's point is $`r_{\tau}=\hat{\varsigma}_{\tau}(\vartheta)`$. The verifier then draws the challenges that merge the base's constraints, whose number is this round's degree (14 for the batch protocol), and one more, $\lambda$. The base continues from its own claim plus $\lambda$ times the claim that $`V^{*}(\vartheta)=V(\vartheta)`$.

**Theorem (signature lane).** Given (H), the protocol is sound for tables, for the program's constraints and the congruences $`E_{\nu}\equiv 0\pmod q`$, with the degrees in brackets. Give a round of degree $d$ the following numbers of grinding bits, which range from 5 to 15 in the lane: $\lceil\log_2d\rceil+4$ in the first draw and over $\mathbb{F}$, $\lceil\log_2d\rceil+5$ over $K'$, and $\lceil\log_2(d+1)\rceil+5$ over $`\mathbb{F}_{\mathsf{M}}`$. Then each round has error at most $2^{-132}$.

Suppose also that the program's constraints state the calls above, the ties between them and the ball constraints. Then a witness gives, for each batch slot, a string that the link's program accepts, and $T$ witnesses of the signature relation on that slot's words for $t_1$ and $\mu$.

*Proof.* The table defines all bits, and so $E$. If a constraint of the program is false, we follow it alone, in case (B). Otherwise we follow a false congruence, in case (A).

(A) Modulo $q$, $\Phi$ is a nonzero polynomial of degree 4 in the challenges, over the domain $`\mathbb{F}_q[X]`$, in which the $2^{128}$ byte polynomials are distinct. Away from its roots, $\Phi-qV'$ has a coefficient prime to $q$. For all bits, the coefficients of $\Phi$ are at most $2^{15+11}\cdot 16^3\cdot 2^{28}\cdot 2^{51}=2^{117}$ in size, and those of $qV'$ are below $2^{123}$. So that coefficient is smaller than $\mathsf{M}$, and stays nonzero in $`\mathbb{F}_{\mathsf{M}}`$. Evaluation at $x$ is a ring homomorphism.

Step 2 consists of (I), (O), (R) and (M), which are valid over any field; the fold of $\eta$ is the multilinear extension of $\eta(m+d)$ in one bit of $m$. In step 3, the true $`B_{\beta}`$ give $g^{\sum y_jS_j}\ne g^v$, so the check passes only if some $`B_{\beta}`$ is false. The factors of the trees are affine in the $G_j$, and then in bits, so a false claim reaches $\tilde{b}(\varsigma,\xi)$. This equals $`V^{*}\bmod P'`$, so the check of step 4 passes only if $`V\ne V^{*}`$. Evaluation at $\vartheta$ is again a ring homomorphism.

(B) The base's point $r$ is no longer uniform, and we must check that it still catches the false constraint. The sum of its defects in the slots $j$, with weights $\mathrm{eq}(r,j)$, is a nonzero multilinear polynomial in $r$. Over the domain $\mathbb{F}[X]$, each substitution $`r_{\tau}=\hat{\varsigma}_{\tau}`$ makes it vanish for at most one value of $`\varsigma_{\tau}`$. What remains is a nonzero polynomial in $\vartheta$, of degree at most $126L$.

In both cases the last draw is (M). And $`V^{*}(\vartheta)`$ is the sum over $j$ of $\mathrm{eq}(r,j)$ times one fixed combination of the bits of slot $j$, so (H) applies. The last statement follows from Lemma (ball) and the weights of $z$ and $u$. ∎

Lean proves the first claim round by round on the three fields, with (H) as a hypothesis on what follows (`sealML`). It also proves that a run on true rows is not counted as lost, provided that what follows does not count a true claim as lost (`honestML`).

An honest row passes the lane if $u>-U$ and SampleInBall ends within its block. [Our signer](../../code/shared/shifted-keys) tests both. The honest quotient has $`|V'|<2^{95}`$, and the lane divides by nothing.

The lane's product layers are not committed. Their tables are made from challenges, and they evaluate no hash. Section 8 of [the page on inner protocols](../short-proofs/tower-inner-protocols.md) discusses what such uncommitted wires mean for Fiat–Shamir.

**Many-message rows.** The same lane checks these rows, with other lane words and one more step. The words hold $z_1+2^{16}$, $\rho+2^{17}$, $w_1$ and $t_1$ on 17, 18, 8 and 14 binary weights. They hold $z_0$ on the weights $1,2,4,-8$, and its lowest bits are the output bits of $H$, so the parities need no constraint. Six polynomials of $E_{\nu}$ are now $Az_1+\rho-z_0(512\,t_1-b_0)-\gamma w_1$. The other two hold the 512 integer forms of the spectral test, each set equal to a word whose weights reach exactly the allowed range. On loading, the verifier checks that the coefficients of $A$ and $b_0$ that enter one polynomial sum to less than $2^{34}$ in size, which keeps $`|E|<2^{51}`$. It also checks that no form can wrap around $q$, so that those congruences are equalities.

For the norm, a row has an unsigned 64-bit slack $\mathsf{s}$, and must satisfy $\Vert(z_1,\rho)\Vert^2+\mathsf{s}=B^2$ for the verifier's bound $B$. The difference of the two sides is at most $2^{65}$ in size, so it can be tested in $`\mathbb{F}_{\mathsf{M}}`$. After the rounds on $m$, the prover sends the sum of the squared norms with the weights $`e_{\nu}`$. Twelve sum rounds [2] reduce that value to a sum of squares of one linear form per row. A challenge $\eta'$ [2] adds $\eta'$ times this claim and $\eta'^2$ times the equation for the norms to the running claim, and the rounds on $\nu$ then open four values in place of three [3]. Lean proves this form sound round by round (`sealMT`, and `sealMany` on these words), and that its relation gives the equation and the two norm bounds that the forgery bound uses (`rowSeal`), with the ranges and the parity bit read off the words (`ManyImage.rng`, `bit0`).

**Under a top (sketch).** A top proves that the batch verifier accepts, so its program must state this lane's verifier as constraints over $\mathbb{F}$. The obstacle is arithmetic in $`\mathbb{F}_{\mathsf{M}}`$, and the exponent helps once more. A value $`a\in\mathbb{F}_{\mathsf{M}}`$ is sent as $\mathsf{a}=g^a$, which must be nonzero. A sum becomes a product in $K'$, costing two constraints. A product with a challenge or a sent word $b$ becomes an *instance* $(\mathsf{a},b,\mathsf{P})$, which claims that $\mathsf{P}=\mathsf{a}^b$. The batch's prover proves the instances in further rounds of the batch protocol. Every sent value is the output of an instance, or a factor of a product that is checked against a nonzero value, so no separate test for zero is needed. For this, the values that (O) opens and the folded values below are sent as words $b$, which enter only as exponents of instances. A sum round in this form sends all its coefficients, and a product of them is checked against the running claim.

Let $n=2^L\ge 128$ and $nT\le 2^{13}$. Steps 1 and 2 run in this form. Each weight in step 1 is now a product of five challenges, so its degrees are [5] and [75]. The check on loading tightens to $|E|\le 7\cdot 2^{48}$. The coefficients of $\Phi$ are then at most $7\cdot 2^{123}$, and those of $V'$ may reach $2^{103}$. The verifier can no longer afford to read $A$. So $A$ is held in constant words of the batch slots, eight more rounds [2] fold the index $d$, and the prover sends seven folded values of $A$, which join the rounds on $\nu$ under powers of a challenge [7].

The sums $\sum y_jS_j$ over slots are proved by product layers, with each weight split as $`y_j=y'_ay''_b`$. These layers and the instances must descend over the bits of an exponent. Since squaring is additive, $\mathsf{a}^b=\prod_i(1+b_i(\mathsf{a}+1))^{2^i}$ is a tree of depth seven whose nodes have the form $\mathsf{A}\cdot\mathsf{B}^{2^s}$. Sum rounds [3] reduce a layer to claims on $\mathsf{A}$ at a point $r$ and on $\mathsf{B}$ at $r^{2^{-s}}$, and one challenge [1] merges the two. One draw [38] merges all instances with the claims on the weights $g^{\kappa(i)}+1$, in a tree of at most $2^{15}$ leaves, and the descent ends at values that the verifier computes from sent words. In step 4, $\xi$ splits into three parts, which raises the degree of $`V^{*}`$ to at most $378+126L$ and $n_V$ to $\lfloor(506+126L)/128\rfloor$. [Our implementation](../../code/keys/either-order-signing/lane/) lists the rounds, and those of the form for many-message rows.

We expect the theorem to hold in this form too, with the same error per round. Case (B) is unchanged. In case (A), read each nonzero message by its exponent. Away from the roots, the verifier over $`\mathbb{F}_{\mathsf{M}}`$ would reject, given the true sums. If every instance held, then by induction each value would have that verifier's exponent, and it would accept. So some instance is false. All are fixed before the merge, and the layers keep the claim false.

### From block proofs to witnesses

Theorem (accounts) needs witnesses, and a block shows only a proof of proofs. For the one-message scheme, we sketch how to recover them, using the *step theorem*, Theorem 1 of [the analysis of the tower](../recursion/short-proof-tower.md).

Each level has its own hash. Wallet proofs use K, which is SHAKE128 and so built on the Keccak permutation. Batches use H2, which is BLAKE3, and seals and tops use G, which is BLAKE2b. The step theorem makes one of them ideal on the inputs that its level uses, its *slice*, and leaves the others as code. It asks that the level's protocol have small round errors and an extractor for its table (HR), and that the table decode to proofs or witnesses that pass the level below (HC). It then turns an attacker into one that hands these over, with nearly the same success. It is proved there for G, and sketched for K and H2.

Each use on a real hash is one use of the random-oracle heuristic, which Section 5 of that page grants only case by case. For the tower's own circuits it has two grounds: they interpret no program, and whatever the witness, neither a circuit nor its interactive verifier computes its own level's hash on that level's slice. The link and the lanes change those circuits. We assume that both grounds still hold, and that the heuristic extends to the new circuits and to the signer's hashes.

Call it *theft* if a spend of an honest account's note is accepted, although no range over its group has $\mathsf{t}$ seats that are malicious or hold a key that logged $(\alpha,m,lo,hi)$. A block proof's statement is a *list* of items. The digest $kd_n$ is a *chain* of 20 calls of K over $t_1$, starting from $pid$ and tagged by row and index. The first Fiat–Shamir step of the link proof, also a call of K, absorbs $\varphi$, $kd_1$ and $kd_2$.

**Assumption (seal join).**

- (J1) Assumption (built link) holds. The seal runs the signature lane and has property (H), and the levels of its commitment have error at most $2^{-132}$.
- (J2) A batch slot has one chain per row, whose data are both the lane words of $t_1$ and the link's public inputs. Fixed constraints tie the chain's end to the link's first Fiat–Shamir step and to $\mu$, and the item in $\mu$ to the link's item and the listed one. They also fix $pid$, $n$, the tags and the padding.
- (J3) Validators list the item of every group of an accepted transaction, and no format lists a link without its rows.
- (J4) The link's calls of K carry a domain number of their own, and the chain's tags have no other use. At each level, the constraints, the check and the decoder query no point of that level's slice.
- (J5) Link, lane and devices use one matrix and one $pid$, $Z$ and $U$, fixed before any key.
- (J6) Consensus fixes the circuit digest, and honest provers seal only rows that the verifier outside the circuit accepts.

**Lemma (seal join).** Assume (J1)–(J6), and let the value proof's witness be given. Two uses of the step theorem turn theft into a collision or a win of the account game, in which $kd$ is an ideal name as described below. This holds up to that theorem's errors, and we do not count the time of the resulting attacker. The heuristic is used twice if its last use makes K's slice and the signer's hashes ideal together, and three times if the signer's hashes take a step of their own.

*Proof sketch.* At G, condition HR follows from Theorem (signature lane), (J1) and Theorem 1 of [the page on opening folded codes](../short-proofs/folded-tower-openings.md). Keccak is still code here. So for HC, by (J2) and (J3), a batch slot decodes to a link proof on $(\varphi,t_1,kd)$, with witnesses of the signature relation on the same words.

At K there is an obstacle. Devices compute $kd$ with K, but the step theorem lets a game reach the slice only through fixed interfaces. We add one that gives each $(pid,t_1,n)$ a new name, as its interface Name does for circuit files. Each call of a chain has a class of inputs to itself, and includes the digest of the call before. So equal names for two keys would repeat a digest within one class, which the step theorem already counts in its error. With $t_1$ read as part of the list, HR follows from Theorem (link lane), (J1) and Theorem 1 of [the page on inner protocols](../short-proofs/tower-inner-protocols.md). HC follows from Lemma (lane rows) and (J1).

The signer's hashes use Keccak too. Their first calls miss K's slice, by the top byte of the state's 64-bit word 20, and that their later calls miss it is part of the heuristic. Fix their tables, apply the step theorem, which holds for every game, and average. By (J5), the constraints and the extractor read these tables only through constants. ∎

Under a top, a batch slot holds two verifiers, renamed apart: one for a value proof, its *even half*, and the batch slot of (J2), its *odd half*.

**Assumption (tower join).** (J1)–(J6) hold for the batch, along with the following.

- (U1) The top's program is the batch verifier, with the lane in its form under a top, and Theorem (signature lane) holds in that form.
- (U2) The lane's steps keep the layout of H2: rounds are numbered, every challenge has grinding bits, there is no new counter, and there are fewer than $2^{13}$ hash calls.
- (U3) The odd half shares no wire with the even half, and holds the ties of (J2) and all lane words.
- (U4) The even half is the whole value verifier, and the value proof meets HR and HC.
- (U5) A top has one format of batch, and a circuit file has one signature scheme. Only the value proof lacks a domain number.
- (U6) The levels of the commitments have error at most $2^{-132}$ at these sizes, and no challenge of a batch is drawn before its list is fixed.
- (U7) For liveness, admission runs both the verifier outside the circuit and the program, and unused batch slots hold copies.
- (U8) For hiding, the format, the order, the table of anchors and the salt come from data on chain. Blocks carry only tops. The top meets (P1)–(P4) of [the page on what masked proofs hide](../zero-knowledge/masked-proof-hiding.md), and its prover tests the challenges for (T1)–(T4) of that page, stopping before any word that a failed test guards. The prover also meets (Z1) and (Z3) in Section 4 of [the analysis of the tower](../recursion/short-proof-tower.md), on fresh seeds and unpredictable columns.

The checks on loading test neither (U4) nor that the lane's matrix is the link's, so both rest on the circuit digest. A file whose even half is cut to one constraint loads, and [accepts a false value proof](../../code/keys/either-order-signing/lane/lane.out). The check `okM` of Appendix A [refuses it](../../code/keys/either-order-signing/lane/check.out).

**Lemma (tower join).** Under (J1)–(J6) and (U1)–(U6), three uses of the step theorem turn theft into a collision or a win of the account game, as above. The heuristic is used three times, or four if the signer's hashes take their own step. Assume also (U8). Then an honest block prover's top, over batches that pass, can be simulated from its format, list, table of anchors and salt, up to the errors of Theorem 2 of [the analysis of the tower](../recursion/short-proof-tower.md) and the probability of an abort.

*Proof sketch.* At G, Theorem 3 of [the page on inner protocols](../short-proofs/tower-inner-protocols.md) gives batches that satisfy the program's constraints and that between them hold every listed item. HC is (U1). At H2, HR is the theorem for the lane under a top, with (U2) and (U6). For HC, (U3) and (U4) let us split a batch slot by Lemma B.1 of [the page on the tower's block proof](../short-proofs/short-tower-block.md). Its halves may belong to different groups, but $\varphi_l$ and the value proof's item share $`\mathsf{A}_l`$, which pairs them up. At K we argue as before, and the step theorem also gives the value proof's witness.

For hiding, the lane's rounds all belong to the batch, and add only constraints to the top's program. So Theorem 8 of [the page on what masked proofs hide](../zero-knowledge/masked-proof-hiding.md) applies, and gives the remaining condition (Z2) of Theorem 2. ∎
