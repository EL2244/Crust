# Hiding standard signatures inside a proof, and linking proof systems

In [Tachyon](../../01-tachyon.md), each spend is authorized by a short signature under a rerandomized key. The key looks new every time, so it can be published without linking one spend to another. A small *device* can then hold the secret and approve payments, while an untrusted computer, the *host*, does the heavy work of proving. The post-quantum signature standards provide no way to rerandomize a key. Can a device use one of them anyway?

It can, if its key and signature are never published. The host verifies the signature inside the transaction's zero-knowledge proof, under a key that the spent note commits to. Proving knowledge of a signature is familiar from anonymous credentials (Section I). Here we work out what it takes in a shielded ledger, for any scheme with a stateless signer, and then fit ML-DSA to it.

The circuit can do less than a verifier does. An ML-DSA public key contains a 32-byte seed, which a verifier expands into a large matrix by hashing and rejection sampling. We let the device do that, and hash the expanded key to a short *handle*, to which its notes commit. The circuit opens the handle and uses whatever it finds there, without checking that this is the expansion of any key.

That sounds reckless, since a thief can invent a matrix for which signing is trivial. But the invented matrix has a handle of its own. To spend somebody else's note, the thief must open a handle that an honest device computed, and short of a collision that handle opens only to the honest key. So a key can reach the circuit in whatever representation suits the circuit. For standard ML-DSA the expanded matrix still has to be hashed, which takes about two thirds of the room of computing it (Section G).

The main result bounds theft. Each device keeps only a seed, and derives both its keys and its signing randomness from that seed with a pseudorandom function. Take $N$ such keys on $N_s$ seeds. The attacker runs every host, clones devices, chooses their random inputs, corrupts seeds as it goes and puts keys of its own into shared accounts. If the circuits are correct, it spends an honest owner's note without approval with probability at most

```math
N\cdot\mathrm{EUF}+N_s\cdot\mathrm{PRF}+\mathrm{CR}+\mathrm{TD}+\kappa.
```

The five terms measure forging under one key, telling the pseudorandom function from a random one, finding a hash collision, finding a preimage of one fixed digest, and making a proof from which no witness can be extracted without rewinding (Lemma 1, Theorems 1 and 2). The bound covers classical and quantum attackers, with the proof's own hash modeled as a random oracle. With several proof systems, $\kappa$ is the sum of their errors. Against $Q$ quantum queries, the other four terms are taken at a running time that, with ordinary gates, grows as $Q^2$ (Section B). The bound is for proofs that validators check directly and that verify no other proof. Once proofs are wrapped or merged recursively, extraction becomes an assumption.

The cost is in the proof. Our prototype uses [a hash-based prover over a binary field](../short-proofs/blake3-leaf-proof.md), with an extension for integer products called the [product lane](product-lane-signature-proof.md). For a payment with two inputs and two outputs, it gives these [sizes and times](../../code/shared/signature-rows/times.out) and [counts](../../code/shared/signature-rows/sizes.out). A *hash call* is one compression computed inside a circuit.

| | No signature | One ML-DSA-87 signature |
|-|-|-|
| Proof size | 66 kB | 88 kB |
| Proving time, on one core | 118 ms | 284 ms |
| Hash calls to verify the proof inside another | 1,131 | 1,504 |

With ML-DSA-65 the proof takes 82 kB (Section G). Here the device signs before the host proves, and allowing either order takes a second proof.

Beside the proof, authorization puts one 32-byte digest on chain, where the keys and signatures of four Tachyon actions take [384 bytes](../../code/shared/tachyon-sizes/tachyon_sizes.out). With the parameters used here, our bounds on extraction and collisions reach 1/2 at about $2^{127}$ classical queries. A quantum attacker can use Grover's algorithm to search for a lucky Fiat–Shamir challenge, and the bound on extraction then reaches 1/2 at $2^{62}$ to $2^{64}$ queries (Section G).

The second half of the page follows a temptation. Verifying ML-DSA is partly hashing, which suits a binary field, and partly arithmetic modulo a prime $q$, which suits $`\mathbb{F}_q`$. Why not give each part to its own proof system? The two proofs must then show that they hold the same hidden bits $w$, and we call a protocol for this a *link*. In ours, each side commits to $w$ and to a pad $y$, the two commitments are hashed to choose a matrix $R$, and each side checks the published value $(y+Rw)\bmod M$ in its own ring, for a suitable even $M$. Nobody checks the pads, because they were fixed before $R$ was known.

Links are compact. Against classical attackers, in the random-oracle model and for a pair of proofs that validators check directly, a link is sound (Theorem 3), assuming each side has a suitable extractor, whether or not that extractor rewinds. If a side offers only a binding commitment (type $\mathsf{R}$ in Section D), the bound keeps at most half of the binding game's bits, 64 with 256-bit digests. If the two proofs already hold the value as bits, our prototype's link, with the list adapter of Section F, adds 2.3 kB for a 32-byte value and 4.8 kB for a 2 kB value, and its bound is 1/2 at $2^{126}$ queries. We have no quantum bound for this pair. The larger overhead is having two proofs at all. Our linked pair weighs 158 kB or more before it checks any signature, so among our prototypes the single proof wins on size.

## A. Keys, signature checks and games

This section builds up from one hidden signature to a ledger, and ends by saying what counts as theft.

### Hashes and signatures

Each use of a hash has its own *domain*, written as a subscript: $`H_{\mathsf{ak}}`$, $`H_{\mathsf{note}}`$ and so on. These are fixed functions, each with an injective encoding of its arguments. Digests have 256 bits in [profile](../../conventions.md#security-bounds) P1, where each round of a proof has error $2^{-128}$, and 384 bits in profile P2, where it has error $2^{-256}$. A *collision* is two different pairs (domain, input) with one digest. $\mathrm{CR}$ is the probability that an explicit algorithm, named in each proof, outputs a collision.

A signature scheme $\mathsf{Sig}=(\mathsf{Gen},\mathsf{Sign},\mathsf{Ver})$ has a stateless signer and a deterministic verifier. $\mathrm{EUF}$ is its ordinary EUF-CMA advantage: one key generated from uniform randomness, and at most $q_s$ signatures, each with fresh uniform randomness.

A message is an injectively encoded triple $M=(\mathsf{use},\text{digest},\text{salt})$. Use 0 is an approval, use 1 is a certificate for a delegate, and larger uses serve other purposes. The salt is empty, and left unwritten, except in the digest form below.

### The signature check

The ledger *registers* a scheme under an identifier $\mathsf{alg}$. For every circuit that will ever be accepted, the identifier fixes:

- the scheme $\mathsf{Sig}$, with all its public parameters;
- a deterministic function $\mathrm{Exp}$ on public keys, the *expansion*;
- a relation $R(xk,M;\omega)$, which is what the circuit checks of an expanded key $xk$, a message and a witness $\omega$;
- a decoder $\mathrm{dec}$, which turns a witness back into a signature;
- an efficiently decidable set $\mathrm{Out}$ of valid signatures that the circuit need not handle.

The relation must agree with the verifier in both directions. For every $pk$ in the range of $\mathsf{Gen}$ and every $M$:

- (KF) if $R(\mathrm{Exp}(pk),M;\omega)$ holds, then $\mathsf{Ver}(pk,M,\mathrm{dec}(\mathrm{Exp}(pk),M,\omega))=1$;
- (KC) if $\mathsf{Ver}(pk,M,\sigma)=1$ and $(pk,M,\sigma)\notin\mathrm{Out}$, then a witness $\omega$ can be computed from $(pk,M,\sigma)$.

Nothing is asked of $R$ on a string $xk$ that is not an expansion. The relation is deterministic, so a check that uses one of the proof's random challenges is not covered by (KF), and needs a round error of its own.

A key has one of two types. A *direct* key signs approvals, and a *chain* key signs certificates that let another key approve in its place. The device computes the key's handle, $`ak=H_{\mathsf{ak}}(\mathsf{alg},\mathsf{type},\mathrm{Exp}(pk))`$. A *signature check* opens a handle and runs $R$ on what it finds:

```math
\mathrm{Row}_{\mathsf{alg}}(ak,\mathsf{type},M;\,xk,\omega):\quad ak=H_{\mathsf{ak}}(\mathsf{alg},\mathsf{type},xk)\ \text{ and }\ R(xk,M;\omega).
```

The expansion can be chosen freely, but only once. It is built into every handle, so a new representation is a new $\mathsf{alg}$, with new keys, new addresses and its own anonymity set.

### A signer that keeps only a seed

Devices get restored from backups and duplicated, and their random generators fail. So we make everything that a device outputs a function of its seed and the request. A clone, a restore or a replay is then one more call to the same function.

Let $F$ be a keyed function, and let $\mathrm{PRF}$ be the advantage in telling it from a random function by classical queries, for one uniform 256-bit key. A key is named by a *label* $\ell$, which lists the network, a branch, an index, the type, $\mathsf{alg}$ and all public parameters that $\mathsf{Gen}$ reads. With seed $sd$, the *seed-only signer* computes

```math
(pk,sk)=\mathsf{Gen}(F(sd;\mathsf{key},\ell)),\qquad\sigma=\mathsf{Sign}(sk,M;F(sd;\mathsf{coin},\ell,rnd,M)).
```

Every other use of the seed is a value $F(sd;\mathsf{aux},\cdot)$. An honest device puts its own randomness in the extra input $rnd$, as in the hedged signatures studied by [Aranha, Orlandi, Takahashi and Zaverucha](https://eprint.iacr.org/2019/956). Our games let the adversary choose it, as theirs does. They build on the nonce-based signatures of [Bellare and Tackmann](https://eprint.iacr.org/2016/290), whose signer derives its randomness from a secret seed and a nonce, and on the derandomized signatures of [Bellare, Poettering and Stebila](https://eprint.iacr.org/2015/1157). Lemma 1 treats the case in which the seed stays secret, for many keys that are themselves derived from it.

**Game MU (multi-user forgery).** There are $N_s$ uniform seeds. Seed $s$ has $n_s$ key slots, each for a scheme fixed in advance, and $N=\sum_sn_s$. A new label takes the next free slot of its scheme, and $\mathrm{EUF}$ is the largest value over the schemes. The adversary may be quantum, but its calls are classical:

- $\mathrm{Key}(s,\ell)$ returns $pk$.
- $\mathrm{Sgn}(s,\ell,M,rnd)$, after that, returns a signature. Each key signs at most $q_s$ distinct pairs $(rnd,M)$.
- $\mathrm{Aux}(s,\cdot)$ returns the seed's other values.
- $\mathrm{Corrupt}(s)$ returns the seed.

It wins with $(s,\ell,M,\sigma)$ if $\mathrm{Key}(s,\ell)$ was called, $s$ was never corrupted, $\mathsf{Ver}(pk,M,\sigma)=1$, and $M$ was never sent to $\mathrm{Sgn}(s,\ell,\cdot,\cdot)$. The name of a game also stands for the probability of winning it.

### Policies and transactions

We model only the authorization rules of a hash-based ledger. Its other checks, such as balance and membership, can only restrict the adversary further.

A note belongs to a *policy*, which lists up to eight ways to spend it. Each way names one or two keys and a range of *epochs*, the ledger's coarse unit of time. For example, Alice's policy might let her spend together with a co-signer now, and let her backup key spend alone from next year.

Formally, a policy $pol$ is the root of a binary tree of depth 3, with one hash domain for each level. Each of its eight leaves is either a filler $`H_{\mathsf{fill}}(\cdot)`$ or

```math
H_{\mathsf{leaf}}(\mathsf{alg},from,until,ak_1,ak_2),
```

and a leaf for a single signer has $ak_1=ak_2$. A note is $`\lambda=H_{\mathsf{note}}(pol,\nu)`$, where $\nu$ holds its other fields.

A transaction consists of $m$ *parts*, each of which spends notes of one policy and has its own proof. The device never looks at a proof, so it needs another way to learn what a part does. For this each part $j$ publishes an *effect commitment* $u_j$, a hash of its policy and of the notes that it spends. The host opens $u_j$ to the device, and the circuit opens it too. This one digest per part is the on-chain cost of authorization.

The transaction's effecting data $tx$ lists the parts, their effect commitments and an expiry epoch $e^{+}$. Validators compute $`sh=H_{\mathsf{sh}}(tx)`$. One approval covers the parts numbered $lo$ to $hi$, and signs

```math
msg=H_{\mathsf{msg}}(sh,lo,hi).
```

Validators also compute the statement $x$ of part $i$. It contains $i$, $u_i$, $sh$, $e^{+}$ and the name of a form (below). It also contains the epoch $e$ of the *anchor*, which is the ledger state that the part is proved against, and identifiers $id_1,\ldots,id_g$, the nullifiers that mark notes as spent. The hidden data of the authorization is $au=(\mathsf{alg},lo,hi,ak_1,ak_2,pol)$.

Two relations have to hold. The *part relation* $`R_{\mathrm{part}}(x;au,\ldots)`$ leads from the statement to a pair of handles.

- (C1) The effect commitment opens: $`u_i=H_{\mathsf{eff}}(lo,hi,pol,\theta,pin_1,\ldots,pin_g)`$ with $lo\le i\le hi$. Here $\theta$ is a blinding value, and $pin_l$ names the note in slot $l$.
- (C2) Each slot $l$ is a spend or a dummy. A spend has $`\lambda_l=H_{\mathsf{note}}(pol,\nu_l)`$, $pin_l=\lambda_l$ and $`id_l=H_{\mathsf{id}}(\lambda_l,\phi_l)`$, for any further input $\phi_l$, such as a nullifier key and an epoch. A dummy has $`id_l=H_{\mathsf{dum}}(\cdot)`$.
- (C3) A path leads from $pol$ to a leaf $`H_{\mathsf{leaf}}(\mathsf{alg},from,until,ak_1,ak_2)`$ with $from\le e$ and $`e^{+}<until`$.

The *authorization relation* $`R_{\mathrm{auth}}(au,sh,e^{+};\ldots)`$ checks signatures under those handles, all with the scheme $\mathsf{alg}$, in one of three modes.

| Mode | Signature checks (handle, type, message) | Other conditions |
|-|-|-|
| Pair | $(ak_1,\text{direct},(0,msg))$ and $(ak_2,\text{direct},(0,msg))$ | none |
| Single | $(ak_1,\text{direct},(0,msg))$ | $ak_1=ak_2$ |
| Chain | $`(ak_1,\text{chain},(1,H_{\mathsf{cert}}(sub,pol,until')))`$ and $(sub,\text{direct},(0,msg))$ | $ak_1=ak_2$ and $`e^{+}<until'`$ |

In chain mode, $sub$ is the handle of a delegate, whose certificate runs out at epoch $until'$. The test $ak_1=ak_2$ belongs to this relation, so the circuit that checks the signatures makes it on its own copy of $au$.

### Four forms

The simplest arrangement proves both relations at once. The signature is then part of the witness, so proving has to wait for the device. To allow [signing and proving in either order](../../goals.md#r6), we can split the work into a proof that needs no signature and a second proof that finishes it. We define four *forms*, and the one named in $x$ fixes which statements validators require.

**Inline.** There is one statement, $x$, which asks for $`R_{\mathrm{part}}`$ and $`R_{\mathrm{auth}}`$ on one $au$.

The next two forms split the relations at the policy. Let $au^{-}=(\mathsf{alg},lo,hi,pol)$ be $au$ without its handles. Let $`R_{\mathrm{part}}^{-}(x;au^{-},\ldots)`$ be (C1) and (C2), which read no handle, and let $`R_{\mathrm{auth}}^{+}(au,sh,e^{+},e;\ldots)`$ be (C3) and $`R_{\mathrm{auth}}`$ on one $au$. The halves meet in a salted digest, which plays the role of Tachyon's rerandomized key:

```math
rk(salt,au)=H_{\mathsf{rk}}(salt,H_{\mathsf{au}}(au^{-})).
```

**Detached.** The two proofs stand side by side, and $x$ also holds a digest $rk$. They may come from different proof systems, and be made in either order.

- The first statement is $x$. It asks for $`R_{\mathrm{part}}^{-}`$ and $rk=rk(salt,au)$.
- The second is $(rk,sh,e^{+},e)$, which validators read from the same $x$. It asks for $rk=rk(salt',au')$ and $`R_{\mathrm{auth}}^{+}(au',sh,e^{+},e)`$.

**Wrapped.** The second proof verifies the first, so validators see only one proof, at the price of a level of recursion.

- The inner statement is a digest $X$. It asks, for some $x'$, that $`R_{\mathrm{part}}^{-}(x';au^{-},\ldots)`$ hold and that $`X=H_{\mathsf{in}}(H_{\mathsf{st}}(x'),rk(salt,au),sh(x'),e^{+}(x'),e(x'))`$.
- The outer statement is $`d=H_{\mathsf{st}}(x)`$. Its circuit verifies an inner proof for some $X$, and asks for $`X=H_{\mathsf{in}}(d,rk(salt',au'),sh',e'',e')`$ and $`R_{\mathrm{auth}}^{+}(au',sh',e'',e')`$. It never reopens $d$.

**Digest.** This form suits a specialized proof that knows nothing of policies, and shows only that some key signed a public digest $\mu$. It is for schemes that, like ML-DSA, first hash the key and the message together:

```math
\mathsf{Ver}(pk,M,\sigma)=\mathsf{Ver}^{\circ}(pk,H_{\mu}(H_{\mathsf{tr}}(pk),M),\sigma).
```

The scheme is registered for this form only, with $`\mathrm{Exp}=H_{\mathsf{tr}}`$. In place of $R$ it has a relation $R^{\circ}(pk,\mu;\omega)$ that implies $\mathsf{Ver}^{\circ}(pk,\mu,\mathrm{dec}(pk,\mu,\omega))=1$ on the range of $\mathsf{Gen}$. The statement $x$ also holds $\mathsf{alg}$, $\mu_1$ and $\mu_2$.

- The first statement is $x$. It asks for $`R_{\mathrm{part}}`$ and, for $j=1,2$, that $`ak_j=H_{\mathsf{ak}}(\mathsf{alg},\text{direct},tr_j)`$ and $`\mu_j=H_{\mu}(tr_j,(0,msg,salt_j))`$.
- Each $j$ has one more statement, $(\mathsf{alg},\mu_j)$. It asks for $`\mu_j=H_{\mu}(H_{\mathsf{tr}}(pk'),M')`$ and $R^{\circ}(pk',\mu_j;\omega)$.

Collisions then include those of $`H_{\mu}`$ and of $`H_{\mathsf{tr}}`$, each with itself. This form has no chain mode. It recomputes the key's digest, so it makes no use of an unchecked expansion.

**The leaf is chosen late.** In the detached and wrapped forms, the first proof does not say who will sign. So the circuit that checks the signatures must prove (C3) itself, and must receive $e$. If (C3) stayed in the first proof while $rk$ omitted the handles, anybody's key could finish an honest proof. If $e$ were left free, a leaf could spend before its start date.

There is also an *early-leaf variant*, which hashes all of $au$ into $rk$ under a domain of its own, keeps (C3) in the first proof and passes no $e$. It fixes the signers when that proof is made. Theorems 1 and 2 hold for it too, but Proposition 1(c), which hides a change of signers, does not.

### The theft game

The challenger runs the devices and nothing else. Hosts, provers, aggregators and miners are all inside the adversary. The challenger keeps a log of what the owners confirmed, and the adversary tries to get a part accepted that the log does not justify. Each call to a device is *atomic*: one request, one confirmation and one answer. A real device has to ensure this, for example by reading the request only once, so that the host cannot change it between the confirmation and the signature. What a device shows on its screen, and the account data that hosts hold, are outside the game.

**Game Theft.** The adversary has $\mathrm{Key}$, which now also returns $ak$, and $\mathrm{Aux}$ and $\mathrm{Corrupt}$. It has four more calls.

- $\mathrm{Enrol}$ takes eight leaf preimages, with arbitrary strings as handles. It computes $pol$ and logs the tree.
- $\mathrm{Approve}(s,\ell,tx,lo,hi,\text{openings},salt,rnd)$ is for a direct key. It checks that $`lo\le hi<m`$, and that each $u_j$ with $lo\le j\le hi$ has a given $`H_{\mathsf{eff}}`$-preimage with this $(lo,hi)$. It logs $(tx,lo,hi,\text{openings})$ under the key, and signs $`(0,H_{\mathsf{msg}}(H_{\mathsf{sh}}(tx),lo,hi),salt)`$.
- $\mathrm{Certify}(s,\ell,sub,pol,until',rnd)$ is for a chain key. It logs $(sub,pol,until')$ and signs $`(1,H_{\mathsf{cert}}(sub,pol,until'))`$.
- $\mathrm{Other}$ signs any message of use 2 or more.

A signing call tries $(rnd,0),(rnd,1),\ldots$ in place of $rnd$, up to a fixed bound, and returns the first signature outside $\mathrm{Out}$. All tries count towards $q_s$.

At the end the adversary outputs $tx$, an index $i$, a statement $x$ with the $i,u_i,sh,e^{+}$ of $tx$, and evidence for $x$. It also names an honest enrollment, with root $pol$, as its victim. To show that the part concerns this policy, it gives a *target* of one of two kinds:

- (a) a note that the part spends, which is $(\nu,\phi,l)$ with $`id_l=H_{\mathsf{id}}(H_{\mathsf{note}}(pol,\nu),\phi)`$;
- (b) an $`H_{\mathsf{eff}}`$-preimage of $u_i$ that contains $pol$.

*Who is protected.* A policy deserves protection if every way of spending from it needs an honest key. A key is *honest* if $\mathrm{Key}$ returned it and its seed was never corrupted. A leaf is *live* if it is not a filler, $from\le e$ and $`e^{+}<until`$. The enrollment is *honest* if every live leaf holds the handle of an honest key, and if $sub$ is the handle of an honest key in every certificate $(sub,pol,until')$ with $`e^{+}<until'`$ that is logged under an honest key. The other handle in a leaf may be anything that the adversary likes.

*What counts as approval.* A logged approval *matches* if it has this $tx$ and $lo\le i\le hi$, and if its opening of $u_i$ contains $pol$ and agrees with the target. For (a) this means $`pin_l=H_{\mathsf{note}}(pol,\nu)`$, and for (b) that the opening is the target. An honest direct key *consents* if it has a matching approval. An honest chain key consents if it logged $(sub,pol,until')$ with $`e^{+}<until'`$, and an honest direct key with handle $sub$ consents. The part is *approved* if, for some live leaf, every honest key with its handle in that leaf consents.

The adversary wins if its evidence is valid and the part is not approved. In $`\mathrm{Theft}_{\Pi}`$ the evidence is accepted proofs, as on a real ledger. In $`\mathrm{Theft}_W`$ it is witnesses for all statements of the form, which in the wrapped form means both witnesses, on one $X$.

## B. The theft theorem

The bound comes in three steps. Lemma 1 reduces many keys with untrusted randomness to one ordinary key. Theorem 1 shows that a thief who hands over witnesses has forged a signature or found a collision. Theorem 2 gets those witnesses out of proofs. Every step is *straight-line*: it runs the adversary once, and never rewinds it.

### From many keys to one

**Lemma 1 (seed-only signer).** For every EUF-CMA scheme, $\mathrm{MU}\le N\cdot\mathrm{EUF}+N_s\cdot\mathrm{PRF}$. The reductions run the adversary once, make at most $q_s$ signing queries and hold for quantum adversaries. If only keys of seeds named in advance count as targets, $N$ and $N_s$ count only those.

*Proof.* Let $`\mathrm{Win}_s`$ be a win at seed $s$, so that $`\mathrm{MU}\le\sum_s\Pr[\mathrm{Win}_s]`$. Fix $s$, and stop the game as lost when $s$ is corrupted, which does not change $`\Pr[\mathrm{Win}_s]`$. The seed is now used only through $F(sd;\cdot)$, and $`\mathrm{Win}_s`$ is efficiently decidable. So replacing $F(sd;\cdot)$ by a random function costs $\mathrm{PRF}$.

In the new game, split the wins by the slot $j\le n_s$ of the winning label. The forger gives its challenge key to the label $\ell$ that takes slot $j$. It relays each new $(rnd,M)$ under $\ell$ to its signing oracle, and repeats stored answers. It samples all other values of the random function lazily, and runs the other seeds itself. The inputs $(\mathsf{key},\ell)$ and $(\mathsf{coin},\ell,rnd,M)$ are distinct and used nowhere else, so the simulation is exact, and a win at $(s,j)$ is a forgery. $\square$

The lemma would be false if $rnd$ went straight to the signer. Take a secure scheme, and change it to append $sk$ to the signature whenever its randomness is all zero. It is still EUF-CMA, but an adversary who chooses that randomness learns the key. For the same reason, two builds of firmware that share a seed and a label must sign and frame messages alike. The input to $F$ does not name the build, so a malicious $rnd$ could make two different algorithms use the same randomness.

Theorems 1, 2 and 5 use MU as a black box, so another signer needs only its own bound on MU. Lemma 6 gives one for the hedged signing of the ML-DSA standard.

### From witnesses to approvals

**Lemma 2 (signature check).** Let $pk$ be a generated key with handle $`ak=H_{\mathsf{ak}}(\mathsf{alg}_0,\mathsf{type}_0,\mathrm{Exp}(pk))`$. A witness of $`\mathrm{Row}_{\mathsf{alg}}(ak,\mathsf{type},M)`$ gives a collision, or else $`(\mathsf{alg},\mathsf{type})=(\mathsf{alg}_0,\mathsf{type}_0)`$ and it gives a string $\sigma$ with $\mathsf{Ver}(pk,M,\sigma)=1$.

*Proof.* The witness and the device each hold a preimage of $ak$. If they differ, they are a collision. If they are equal, then $xk=\mathrm{Exp}(pk)$ under the same $\mathsf{alg}$ and type, and (KF) gives $\sigma$. $\square$

The theorem repeats this move along a chain of digests. From a nullifier we reach a note, then its policy, a leaf, a handle and a signed message. At each stage we already know one preimage, from the target or from the devices' log, and the thief's witness must agree with it.

**Theorem 1 (theft, given witnesses).** For all four forms together, $`\mathrm{Theft}_W\le\mathrm{MU}+\mathrm{CR}`$, and hence

```math
\mathrm{Theft}_W\le N\cdot\mathrm{EUF}+N_s\cdot\mathrm{PRF}+\mathrm{CR}.
```

The reductions are black-box and straight-line, leave $q_s$ unchanged, and hold for quantum adversaries. For a set of seeds fixed before the game, such as a victim's own and its delegates', call only the keys of those seeds honest; $N$ and $N_s$ then count only those.

*Proof.* The challenger can be run exactly from the oracles of MU. We give a deterministic procedure that takes valid witnesses and the log, and finds a collision, a win of MU or an approval. One reduction outputs the forgery. The other holds the seeds and outputs the collision. Whenever we call two preimages "equal" below, the procedure holds both in full, and has a collision if they differ.

*Step 1: both proofs speak of one authorization.* In the detached form, both witnesses open $rk$, so their $`H_{\mathsf{au}}`$ values are equal and $au^{-}=au^{\prime-}$. Validators put the same $sh$, $e^{+}$ and $e$ in both statements. In the wrapped form, both witnesses open $X$, so its five arguments are equal. Then $`H_{\mathsf{st}}(x')=d`$ gives $x'=x$, hence $(sh',e'',e')=(sh,e^{+},e)$, and $au^{-}=au^{\prime-}$ as before. In either form, (C1) and (C2) hold for $au^{\prime-}$, while (C3) and $`R_{\mathrm{auth}}`$ hold for $au'$. So the witnesses together satisfy the inline relation on $au'$. In the early-leaf variant, the same comparison gives $au=au'$.

*Step 2: the policy is the victim's.* For target (a), slot $l$ of the witness is not a dummy, since $\mathsf{dum}$ and $\mathsf{id}$ are different domains. So $`\lambda_l=H_{\mathsf{note}}(pol,\nu)`$, the witness's policy is $pol$, and $pin_l=\lambda_l$. For target (b), the target and (C1) are two preimages of $u_i$, so they are equal.

*Step 3: the leaf was enrolled.* Walk down from $pol$. At each level, the witness's path and the logged tree give two inputs with one digest, so these are equal, and the path ends at a logged leaf value. That value is not a filler, which has another domain, so the witness's leaf is a logged leaf. It is live by (C3), so it holds the handle of an honest key. Take any honest key $pk$ whose handle is in it. We show that $pk$ consents.

*Step 4: a direct key that signed consents.* Suppose that $\sigma$ is valid on $M=(0,msg,salt)$ under an honest direct key. If $M$ was never signed under that key, this wins MU. Otherwise an Approve call signed it, since no other call signs use 0. That call's $`(H_{\mathsf{sh}}(tx'),lo',hi')`$ equals $(sh,lo,hi)$, so $tx'=tx$. By (C1), $lo\le i\le hi$, so the call opened $u_i$, and its opening equals the witness's. By step 2 the approval matches.

*Step 5: each mode yields such a signature.* In pair or single mode, some signature check has the handle of $pk$, in single mode because $ak_1=ak_2$. Lemma 2 shows that $pk$ is direct and gives $\sigma$, and step 4 applies.

In chain mode, the handle of $pk$ is $ak_1$. Lemma 2 shows that $pk$ is a chain key, and gives a valid signature on $`(1,H_{\mathsf{cert}}(sub,pol,until'))`$. Either this wins MU, or a Certify call under $pk$ logged an equal triple. As $`e^{+}<until'`$ and the enrollment is honest, $sub$ is the handle of an honest key. Lemma 2 on the second check, and step 4, show that this key is direct and consents.

In the digest form, let $ak_j$ be the handle of $pk$. Its two preimages are equal, so $pk$ is direct under $\mathsf{alg}$ and $`tr_j=H_{\mathsf{tr}}(pk)`$. The two preimages of $\mu_j$ are equal, so $`H_{\mathsf{tr}}(pk')=tr_j`$ and $pk'=pk$. Then $\mathsf{Ver}^{\circ}(pk,\mu_j,\sigma)=1$ for the decoded $\sigma$. This says that $\mathsf{Ver}(pk,(0,msg,salt_j),\sigma)=1$, and step 4 applies.

So every honest key of this leaf consents, and the part is approved. $\square$

The proof speaks only of the handles of honest keys. It therefore needs none of the properties beyond unforgeability that [Cremers et al.](https://eprint.iacr.org/2020/1525) study (exclusive ownership, message binding and non-resignability), nor strong unforgeability, and we claim none of them for unchecked expansions. In return, three things have to hold outside the proof. The key holder computes $ak$ itself. Members of a shared policy compare their handles without going through the host. And no identifier hashes a signature, witness or proof.

The theorem says that a part was approved, and leaves two things to the rest of the ledger. One is that an approval is used only once. The identifiers and $e$ need not be in $tx$, and both $\phi_l$ and a dummy's $pin_l$ are free, so one approval covers several statements. If $tx$ lists the identifiers, step 4 fixes them with no change to the proof. The other is that a leaf's dates mean what they say, for which validators must keep the current epoch between $e$ and $e^{+}$.

[The registry design's specification](../systems/registry-specification.md) puts the relations of Section A in a whole ledger, in its Sections 3, 5 and 6. There $`H_{\mathsf{id}}`$, $`H_{\mathsf{note}}`$ and $`H_{\mathsf{eff}}`$ are compositions of hashes, which step 2 follows in the same way. Its Theorem 2 takes up what a payment of several parts can lose, where the value goes, and whether a note can be burned.

### From proofs to witnesses

An extractor that rewinds would spoil the reduction. On a second run, the adversary might ask a device to approve the very message on which we hoped to extract a forgery. [Fiore and Nitulescu](https://eprint.iacr.org/2016/112) study this problem of extraction beside a signing oracle. They give counterexamples, and a positive result for [Micali](https://doi.org/10.1137/s0097539795284959)'s proofs in the random-oracle model. We likewise ask for an extractor that only watches the adversary's oracle queries. Theorem 5(b) will admit a proof whose extractor rewinds, by linking it to a straight-line proof that holds the whole witness.

**Straight-line arguments.** Take a non-interactive argument with random oracle $O$, for relations that do not call $O$. Let an algorithm with unbounded time output a list of proofs, using $Q$ queries, verification included. The argument has *error* $\kappa(Q)$ if one efficient extractor, which answers the queries to $O$ and sees only the statements, the proofs and its record of those queries, finds a witness for each accepted proof of every such algorithm, except with probability $\kappa(Q)$. (If a bound is known only for single proofs, multiply it by the number of proofs in one part, which is at most three.)

Against classical queries, the extractor reads the table of queries. Against quantum queries, it simulates $O$ perfectly with [Zhandry's](https://eprint.iacr.org/2018/276) compressed oracle, which keeps that table in superposition, and it measures once at the end.

Our prototype builds on [the BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md), whose Theorem 2 gives

```math
\kappa=Q\varepsilon+\frac{Q^2}{2^{257}}\quad\text{classically,}\qquad\kappa=10Q^2\left(\varepsilon+\frac{Q}{2^{256}}\right)+\frac{2k_V}{2^{256}}\quad\text{quantumly.}
```

Here $\varepsilon$ is the error per round, and $k_V$ is the number of the verifier's queries on all proofs in the list, which the quantum $Q$ counts twice. In that system $O$ and $H$ are one compression function under disjoint tweaks, and we [assume](../systems/hash-modes.md) that the calls under the proof's tweaks act as a separate random oracle.

A relation may also have a branch "or $`H_{\mathsf{td}}(s)=0`$", so that a simulator who is given $s$ can prove anything. This *simulation trapdoor* is the technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010). Nobody generates $s$, since the target is a public constant, but whoever found one could forge proofs. $\mathrm{TD}$ is the probability of outputting such an $s$.

**Theorem 2 (one proof layer).** Let validators accept only the inline, detached and digest forms. Let their statements be proved, with correct circuits, in straight-line arguments with independent oracles $O_1,\ldots,O_r$. Suppose that none of these oracles is called by $F$, $H$, a signature scheme or a relation. Then, against classical or quantum queries, and with $q_s$ unchanged,

```math
\mathrm{Theft}_{\Pi}\le\mathrm{MU}+\mathrm{CR}+\mathrm{TD}+\sum_j\kappa_j(Q).
```

*Proof.* The reduction simulates all the oracles and relays the challenger's messages once. It then runs the verifiers and extractors, and outputs witnesses in place of proofs. The simulation is perfect, and "not approved" reads only the log and classical outputs other than the proofs.

The challenger never queries $O_j$. So for each $j$, the adversary, the challenger and the other oracles form one algorithm with $Q$ queries to $O_j$, and extraction from some accepted proof of system $j$ fails with probability at most $\kappa_j(Q)$. In the quantum case, that algorithm holds the other oracles in compressed form. The final measurements act on different registers, so measuring the others does not change what extractor $j$ sees. Outside these events, each witness is a trapdoor $s$ or valid evidence for $`\mathrm{Theft}_W`$, and Theorem 1 applies. If a proof takes the digest $`H_{\mathsf{st}}(x)`$ as its public input, the extracted statement is $x$ or gives a collision, within the same $\mathrm{CR}$. $\square$

Only the proof's hash is idealized here. The signature's own hash stays concrete, as it must if a circuit is to compute it. Nor do we need simulation extractability: honest hosts hold no signing secret and run inside the adversary, so no proof is ever simulated.

*The cost of the reduction.* The terms $\mathrm{MU}$, $\mathrm{CR}$ and $\mathrm{TD}$ are taken at the size of the reduction, which runs the adversary, the devices, the oracles and the extractors. Classically it keeps a table of $Q$ entries, at a cost nearly linear in $Q$. In the quantum case the table is in quantum memory, and a $2Q$-wise independent function cannot replace it, because the extractor has to read it. With ordinary gates each query passes over the whole table, which makes about $Q^2$ steps in all.

At $Q=2^{63.8}$ (Section G) this is about $2^{128}$ steps, more than a collision of 256-bit digests costs and close to a Grover search for a 256-bit seed. So the terms mean something only if calls to $F$, $H$ and the signature's hash are counted apart from time. Beyond the devices' own, the reduction adds almost none of these calls, so its time does not affect bounds that count them for ideal functions. Circuits compute $H$ and the signature's hash, so treating those two as ideal is a heuristic.

The lattice problems have no such count. Model their part of $\mathrm{EUF}$ as time divided by the [quantum core-SVP cost](../../conventions.md#lattices) of the LWE instance, $2^{165}$ for ML-DSA-65 and $2^{229}$ for ML-DSA-87. For $N=2^{30}$ keys and the same $Q$, we [compute](../../code/signing/hidden-stock-signatures/parameters.py) that it contributes $2^{-7.7}$ and $2^{-71}$. At the $2^{125.7}$ queries that Section G gives for P2, $Q^2$ exceeds both costs, and this part says nothing even for one key. It recovers if recording a quantum query is cheap, as at the unit cost that Section 8 of [the tower theorem](../recursion/tower-theorem.md) assumes. Quantum RAM is enough too, for ML-DSA-87 or for one ML-DSA-65 key: there a query takes about $2^{24.5}$ gates at P2, and the simulation adds an error below $2^{-10}$ (Lemma 6 of [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md)).

### Through recursion

Merging proofs breaks a hypothesis of Theorem 2, because a circuit that verifies a proof has to compute that proof's hash. Extraction then has to be [assumed](../../07-recursion.md), and what Theorem 1 adds is the step from extracted witnesses to approvals.

Call a *transfer with loss* $\tau$ a way to turn an adversary that gives some other kind of evidence into one that gives witnesses, losing at most $\tau$ in probability. By Theorem 1, a transfer gives $\mathrm{Theft}\le\mathrm{MU}+\mathrm{CR}+\tau$, at the running time and signing queries of the new adversary. For validators that accept proofs of levels up to $L$, and a classical adversary, Theorem 0 of [the tower theorem](../recursion/tower-theorem.md) gives a transfer with

```math
\tau=\mathrm{TD}+\mathrm{FOLD}+(L+1)\kappa(Q)+\sum_l\delta_l,
```

once its collision term is counted in $\mathrm{CR}$. Here $\kappa$ is that page's, and $Q$ and the new adversary's time $`T^{*}`$ include the work of its extractors. $\mathrm{FOLD}$ is the soundness error of accumulating the claims that a merge leaves to be checked later.

The theorem is stated for a ledger of its own, but its proof asks only that the devices never call the proof's hash and that the adversary can test whether it has won. The first is a condition on the scheme: as in Theorem 2, we require that $F$, $H$ and the signature schemes never call that hash. The second holds for Theft, since the adversary makes every call to a device and names its target. It also needs correct circuits whose parameters meet its error per round, atomic device calls and the division of hash calls among the levels that its Section 1 lays out. For circuits with the lanes of Section G, Section 3 of [the page on authorization from a standard signer](../keys/stock-signer-authorization.md) makes three adjustments to the theorem, whose proofs have no lanes. In the detached and digest forms, its count of parts becomes a count of proofs, each made in the tower's own system. Every statement, the second ones included, must start with constants that fix its length and the circuits that may prove it, so that a proof without signature checks cannot stand for an inline part or an authorization. A proof of another system, if it meets the hypotheses of Theorem 2, validators check it directly and no circuit calls its oracle, is extracted as there, and adds its $\kappa_j(Q)$.

The assumption is that page's hypothesis $`\mathrm{IH}_l`$ at every level, taken for our challenger and for the event that the part is not approved. It allows a loss $\delta_l$ when the proof hash of level $l$ is replaced by an oracle. This is the [random-oracle heuristic](../recursion/soundness-through-recursion.md), so the bound is evidence rather than a reduction. The heuristic also swaps the thief for another adversary, which may call the devices more often. So $\mathrm{MU}$ is taken at the game's full limits of $N$ keys and $q_s$ signatures each, however few the thief asked for.

The wrapped form needs $L\ge 1$ even if nothing is merged. Its transfer is in Section 3 of [the page on authorization from a standard signer](../keys/stock-signer-authorization.md), under hypotheses stated there. It has one more $\mathrm{FOLD}$ term and new instances of the assumed $\delta_l$. The wrap takes up the first level of merging, and shifting the other levels up by one to restore it is a sketch there.

### Privacy

No statement in the inline or detached form depends on the signature, which is just part of a witness. So hiding it needs no property of the signature scheme, even against an observer who knows every secret key.

**Proposition 1 (the signature adds no privacy term).** Let $n$ adaptively chosen proofs be witness indistinguishable with advantage $\eta$, against distinguishers that choose the statements and both witnesses. Here $\eta$ is for all the proofs together, in every system that the form uses, each made with fresh randomness. In the inline and detached forms, take an observer who sees statements and proofs and holds all public and secret keys, but does not see the signatures.

- (a) Take two efficient signing procedures, with any seeds and state, that on each request both refuse or both return valid signatures outside $\mathrm{Out}$ under the same generated keys, those that one live leaf of the part's policy and one mode call for. The observer tells them apart with advantage at most $\eta$.
- (b) If every relation of the form has the trapdoor branch, and a trapdoor $s$ exists, the observer's view is within $\eta$ of one in which the proofs are computed from the statements and $s$. Inline statements hold no field that the part relation lacks. Detached ones add $rk$, which is indistinguishable from uniform up to the $n$-key PRF advantage of $`H_{\mathsf{rk}}`$, keyed by fresh secret salts, and replacing it adds that advantage to $\eta$. Both advantages in (b) are against distinguishers that hold $s$.
- (c) Suppose that the joint distribution of all the salts does not depend on the leaves used. Then (a) also holds for two procedures that use different live leaves of the part's policy, under one $\mathsf{alg}$ and in modes that one circuit serves, even when a part is finished several times.

*Proof.* (a) The statements do not depend on the signature. By (KC), both signatures give valid witnesses, so a distinguisher draws the keys, seeds and state itself, runs both procedures and submits the two witnesses. (b) Submit the real witness and the trapdoor witness, with $s$ as advice. After that, each salt is used only in $rk$. (c) The sequence of statements does not depend on the leaves, since $rk$ reads only the salt and $au^{-}$. Argue as in (a). $\square$

So a threshold signer whose output verifies, and whose key satisfies (KC), looks like a single signer of the same $\mathsf{alg}$ and mode. Nothing that a malicious device hides in the contents of its signatures reaches the chain, provided that the prover's randomness is fresh and the device cannot predict it. It can still signal by refusing or delaying, for instance by signing only those transactions whose hash begins with a bit that it wants to leak. Unlinkability across a whole ledger depends on the rest of the statement, and is a separate question, as is the privacy of the wrapped and digest forms.

*What the chain sees.* The form, the scheme and the number of signature checks are visible unless one circuit serves them all. A circuit with one check has no pair or chain mode, so its delegates can only be enrolled as leaves. To hide who uses co-signers or certificates, everyone has to pay for two checks.

*What the prover sees.* Whoever proves the signature checks sees $pk$, $pol$, the signature, and the leaf with its dates and position. It also sees three sibling digests, which it can test against handles that it knows, because leaves are not salted.

*A change of epoch.* When the anchor's epoch changes, the second detached proof must be made again, which takes the signature, and wallets that cannot do this stand out. Replacing $from\le e$ by $`from<e^{+}`$, in (C3) and in the definition of a live leaf, would remove $e$ and leave our theorems' proofs unchanged. But it dates leaves correctly only if the ledger keeps $e^{+}$ at most one above the current epoch.

*A change of signers.* Part (c) is the reason to choose the leaf late. In the early-leaf variant, a part that is finished twice, with a derived salt or a reused first proof, shows the same $rk$ for the same leaf and a different one after a change of signers. That variant satisfies (c) only if every finish redoes both proofs with a fresh salt.

The digest form has the same leak, since $\mu_j$ changes with the signer. Also, anyone who knows $pk$ and $salt_j$ can compute $\mu_j$ from public data. So while Theorem 1 holds for any salts, privacy needs each salt to be secret, of full length and used for one $j$ in one part, which means signing each part separately. A certificate is meant to be reused, and its published digest would link a delegate's spends. That is why this form has no chain mode.

### What has to be remembered

The device keeps only its seed. Hosts are inside the adversary in Theorems 1, 2 and 5, so losing, rolling back or cloning a host's data cannot cause an unapproved spend.

A host can rebuild $pk$ and $xk$ from the device, and also a single signer's policy, if its dates and fillers are functions of the seed. So, as far as authorization goes, an inline single signer keeps [no memory that matters](../../goals.md#r39), up to the scheme's limit of $q_s$ signatures ($2^{64}$ for ML-DSA), provided that everyone uses one scheme and one number of checks. For privacy, the prover's randomness must also be fresh, or derived from a secret, the prover's build and all its inputs (Proposition 2). The other arrangements do keep something. A shared policy needs the other members' handles, a delegate needs its certificate, and the detached form must keep or redo the signature at a change of epoch.

The salts of $rk$ must follow one rule for everyone. They are either fresh, or a PRF of the form, $au^{-}$ and $u_i$, under a secret shared by all hosts that can prove the part. They never depend on the leaf. If neither host nor device has fresh randomness, one thing still shows: a second finish equals the first exactly when the signers, and the prover of their signature checks, are the same.

### Faults and threshold signing

The devices in our game compute correctly and leak nothing. Faults are a real concern for hedged ML-DSA: [Krahmer, Pessl, Land and Güneysu](https://eprint.iacr.org/2024/138) recover keys by correcting faulty signatures, and [Kosuge and Xagawa](https://eprint.iacr.org/2025/904) analyze which faults it can be proved to withstand.

The joint control that we prove secure is a leaf with two keys. Threshold signing, which [note 000001](../../../000001-threshold-ml-dsa/) surveys for ML-DSA, would fit as follows, in sketch. Theorem 1 can take a threshold scheme's own forgery game in place of MU, such as one from the hierarchy of [Bellare, Tessaro and Zhu](https://eprint.iacr.org/2022/833), with consent meaning that of one honest signer. For this, (KF) must hold for the scheme's keys, and each signer must compute $ak$ itself and make the Approve checks before its first output that depends on the message. To match our game, the threshold game would have to cover adaptive corruption, malicious randomness, clones and resets within a session, and the randomness for key generation would have to be bound to the label and the signers. Note 000001 covers these four threats for an honest majority. [Its sealed form of Moulin](../../../000001-threshold-ml-dsa/proofs/resets-moulin-majority.md#adaptive-corruption) withstands them together, provided that each honest party's own long-term secrets come from a sound draw at set-up, and that each session holds one honest party, in signing a signer, that is never cloned, reset or corrupted. [Its stateless signers](../../../000001-threshold-ml-dsa/ideas/test-opened/stateless.md), for $3f+1$ parties up to about 13, need no such party in signing. What we leave open is the fit of such a scheme to (KF), to the Approve checks and to the binding of its key generation.

## C. The ML-DSA instance

To register ML-DSA, we need an expansion and a relation that satisfy (KF) and (KC). Most of verification is hashing, a range check and one linear equation, all of which a circuit can copy. The awkward step is rounding with hints, whose definition has several cases. We replace it by one congruence and a range, and show that nothing is lost. Then we look at two variations on the signer.

We treat ML-DSA-65 and ML-DSA-87, in the notation of FIPS 204. Both work in $`R_q=\mathbb{Z}_q[X]/(X^{256}+1)`$ with $q=8380417$, and have $\gamma_1=2^{19}$ and $\gamma=(q-1)/32$, which is the standard's $\gamma_2$.

| | Matrix size $(k,l)$ | Margin $\beta$ | Challenge weight $\tau$ | Hint bound $\Omega$ |
|-|-|-|-|-|
| ML-DSA-65 | $(6,5)$ | 196 | 49 | 55 |
| ML-DSA-87 | $(8,7)$ | 120 | 60 | 75 |

ML-DSA-44 has $\gamma_1=2^{17}$ and $\gamma_2=(q-1)/88$, so it rounds to 44 values in place of 16 and needs a different circuit. Section S6 of [the supplement on the flat ledger](../systems/flat-ledger-theorems-details.md) carries Lemmas 3(a) and 4 over to it.

Write $\mathsf{S}$ for SHAKE256 and $\mathsf{S}'$ for SHAKE128. We need only these features of the scheme.

- *Key generation* turns a seed $\xi$ into $(\rho,\rho',K)=\mathsf{S}(\xi\Vert k\Vert l)$. It expands the matrix $A$ from $\rho$ with $\mathsf{S}'$, and the short secrets from $\rho'$. The public key is $pk=(\rho,t_1)$, and its digest is $tr=\mathsf{S}(pk)$.
- *Signing* reads the framed message $M'$ only through $\mu=\mathsf{S}(tr\Vert M')$. It reads $K$ and its 32 bytes of randomness $rnd$ only through $\rho''=\mathsf{S}(K\Vert rnd\Vert\mu)$.
- *Verification* decodes the signature to $(\tilde{c},z,h)$, and computes $c=\mathrm{SampleInBall}(\tilde{c})$, $r=Az-2^{13}ct_1$ and $w_1=\mathrm{UseHint}(h,r)$. It accepts exactly if $`\Vert z\Vert_{\infty}<\gamma_1-\beta`$ and $\tilde{c}=\mathsf{S}(\mu\Vert\mathrm{w1Encode}(w_1))$.

We frame our message $M$ as $M'=0\Vert 6\Vert ctx\Vert\text{digest}\Vert\text{salt}$, with a 6-byte context that ends in $\mathsf{use}$, and a salt of 0 or 31 bytes. The use takes one byte, and the total length shows whether a salt follows the digest, so the framing is injective. We assume that ML-DSA, with the concrete SHAKE, is EUF-CMA for $q_s\le 2^{64}$. Lemma 1 then applies, with $\xi$ and the standard's $rnd$ as the two values derived from the device's seed.

### A hint is a choice between two integers

The verifier needs to know which of 16 buckets of width $2\gamma$ holds each coefficient of the signer's commitment. It can only compute an approximation $r$, which sometimes falls in the next bucket. So the signature has a *hint* bit for each coefficient, which says whether to move to the nearer neighboring bucket.

In the standard, Decompose takes $r\in[0,q)$ and finds $r_0\equiv r\pmod{2\gamma}$ in $(-\gamma,\gamma]$. The bucket is $r_1=(r-r_0)/2\gamma$, except in the *corner* where $r-r_0=q-1$. There the buckets wrap around, so it sets $r_1=0$ and lowers $r_0$ by one. $\mathrm{UseHint}(h,r)$ is $r_1$ if $h=0$. If $h=1$, it is $r_1+1$ when $r_0>0$ and $r_1-1$ when $r_0\le 0$, modulo 16.

All these cases vanish when we multiply by 16. Since $16\cdot 2\gamma=q-1$, we have $16r\equiv 16r_0-r_1\pmod q$, so the bucket can be read from the low four bits of the centered residue of $16r$. [Azouaoui et al.](https://eprint.iacr.org/2022/1406) use this multiplication to protect Decompose against side channels. It absorbs the hint as well: setting the hint amounts to taking the *other* representative of $16r$ in $(-q,q]$.

For a small case, take $q=97$, so that $\gamma=3$ and the buckets have width 6. The value $r=20$ has $r_1=3$ and $r_0=2$, so UseHint gives 3 without the hint and 4 with it. The two integers in $(-97,97]$ that are congruent to $16r=320$ are $29$ and $-68$. Negated and reduced modulo 16, they are 3 and 4.

Part (a) of the lemma says that this always works. Parts (b) and (c) give a second encoding, for circuits that would rather commit to the bucket $w_1$ itself, with a small remainder $u$ and two flags that stretch the bucket up or down. It is sound, and it is exact on all but three of the $2q$ pairs $(r,h)$.

**Lemma 3 (hints).**

- (a) Map an integer $E\in(-q,q]$ to the pair $(r,h)$ with $16r\equiv E\pmod q$, and $h=1$ exactly if $\lvert E\rvert>16\gamma$. This map is a bijection onto $`\mathbb{Z}_q\times\{0,1\}`$, and $\mathrm{UseHint}(h,r)=(-E)\bmod 16$.
- (b) Suppose that $r\equiv 2\gamma w_1+u+\gamma(p-p')\pmod q$, with $w_1\in[0,16)$, $u\in(-\gamma,\gamma]$ and bits $p,p'$. Then $\mathrm{UseHint}(h,r)=w_1$ for a bit $h\le p+p'$.
- (c) Every $(r,h)$ can be written as in (b) with $w_1=\mathrm{UseHint}(h,r)$ and $p+p'=h$, with three exceptions. For $`E\in\{q,1-q\}`$ there is no such expression with this $w_1$. For $E=-16\gamma$, the hint is $h=0$ but $p+p'=1$ is needed.

*Proof.* (a) In the corner and outside it, $r\equiv 2\gamma r_1+r_0\pmod q$ with $r_1\in[0,16)$, and in the corner $r_0\in[-\gamma,-1]$. Put $v=16r_0-r_1$. Then $v\equiv 16r\pmod q$ and $-v\equiv r_1\pmod{16}$, and $r_0>0$ exactly if $v>0$. Also $v\le 16\gamma$, while $v\ge 16(1-\gamma)-15$ outside the corner and $v\ge-16\gamma$ in it. So $\lvert v\rvert\le 16\gamma=(q-1)/2$.

The interval $(-q,q]$ holds exactly two integers congruent to $16r$. One is $v$. The other is $v-q$ if $v>0$ and $v+q$ if $v\le 0$, and its absolute value is at least $(q+1)/2$. As $q\equiv 1\pmod{16}$, we have $-(v-q)\equiv r_1+1$ and $-(v+q)\equiv r_1-1$ modulo 16.

(b) Put $\epsilon=u+\gamma(p-p')\in(-2\gamma,2\gamma]$ and $E=16\epsilon-w_1$, which is congruent to $16r$. Then $2-q\le E\le q-1$ and $(-E)\bmod 16=w_1$, so we can take $h$ from (a). If $p=p'$, then $1-16\gamma\le E\le 16\gamma$ and $h=0$.

(c) As in (b), an expression with this $w_1$ gives an integer in $(-q,q]$ that agrees with $E$ modulo $q$ and modulo 16, and is therefore $E$. This forces $\epsilon=\lceil E/16\rceil$. As $E$ runs over $[-32\gamma,32\gamma+1]$, this $\epsilon$ leaves $(-2\gamma,2\gamma]$ only at the two ends. As $E$ runs over $[-16\gamma,16\gamma]$, it leaves $(-\gamma,\gamma]$ only at $E=-16\gamma$. In all other cases, take $p=p'=0$ if $h=0$. If $h=1$, set $p$ when $\epsilon>0$ and $p'$ when $\epsilon\le 0$. $\square$

### The relation

A circuit works with $(\tilde{c},z,h)$, whereas a forgery has to be a string of bytes. The next lemma closes that gap. The only condition that the encoding adds is the bound on the number of hints.

**Lemma 4 (encoding).** If $`\Vert z\Vert_{\infty}<\gamma_1`$ and $h$ has weight at most $\Omega$, the standard's encoding of $(\tilde{c},z,h)$ decodes to $(\tilde{c},z,h)$. Every string that decodes gives an $h$ of weight at most $\Omega$.

*Proof.* A coefficient of $z$ is stored in 20 bits as $\gamma_1-z\in[0,2^{20})$, which decoding inverts. The hint is stored as the increasing positions of its ones, polynomial by polynomial, padded with zeros to $\Omega$ bytes, and followed by $k$ running counts, each at most $\Omega\le 255$. Decoding checks that the counts are nondecreasing and at most $\Omega$, that positions increase within a polynomial, and that the padding is zero. It then sets the listed positions. An encoding passes these checks and returns $h$, and a decoding sets no more positions than the last count. $\square$

The expansion is $\mathrm{Exp}(pk)=(tr,A,t_1)$, in any fixed representation from which the circuit computes the products $Az$ and $ct_1$. For example, $A$ and $t_1$ can arrive with the number-theoretic transform already applied. The circuit never expands $A$, never hashes $pk$ to $tr$, and never checks the range of $xk$.

One more step does not fit a circuit. SampleInBall rejects bytes from a SHAKE stream until it has accepted $\tau$ of them, so it has no fixed length. We allow it $b$ bytes, the eight bytes of signs included. The relation $R(xk,M;z,E)$ then asks the following.

1. $E\in(-q,q]^{256k}$, and at most $\Omega$ of its entries exceed $16\gamma$ in absolute value.
2. With $\mu=\mathsf{S}(tr\Vert M')$, $w_1=(-E)\bmod 16$ and $\tilde{c}=\mathsf{S}(\mu\Vert\mathrm{w1Encode}(w_1))$, $\mathrm{SampleInBall}(\tilde{c})$ stops within the first $b$ bytes of its stream. Call its output $c$.
3. $`\Vert z\Vert_{\infty}<\gamma_1-\beta`$.
4. $16(Az-2^{13}ct_1)\equiv E\pmod q$.

The variant $R'$ uses the second encoding of hints. Its witness is $(z,w_1,u,p,p')$, and in place of the conditions on $E$ it has the expression of Lemma 3(b) in every coordinate, with $\sum(p+p')\le\Omega$.

**Lemma 5 (the relations match the verifier).** The following hold for every byte string $pk$ of the key length, generated or not. $R$ and $R'$ satisfy (KF). $R$ satisfies (KC), where $\mathrm{Out}$ is the set of signatures whose sampler reads more than $b$ bytes. $R'$ satisfies (KC) if $\mathrm{Out}$ also holds the signatures that have a coordinate with $`E\in\{q,1-q\}`$, and those in which the weight of $h$, plus the number of coordinates with $E=-16\gamma$, exceeds $\Omega$.

*Proof.* For (KF), take $h$ from Lemma 3(a), or from (b) for $R'$. Its weight is at most $\Omega$. Let $\sigma$ encode $(\tilde{c},z,h)$, so that by Lemma 4 the verifier decodes this triple. With $xk=\mathrm{Exp}(pk)$, the verifier's $tr$, $A$, $t_1$ and $\mu$ are the relation's. SampleInBall reads its stream in order, so a run that stops inside a prefix is the standard's run. Hence $c$ and $r$ agree, $w_1$ agrees by Lemma 3, and both tests pass.

For (KC), decode the signature and compute $r$. Take $E$ from Lemma 3(a), or the expression from (c). Lemma 4 bounds the weight. $\square$

Honest signatures rarely fall in $\mathrm{Out}$. When one does, the device notices and signs again within the same call. We [compute](../../code/signing/hidden-stock-signatures/parameters.py) the first two lines below exactly, for a uniform stream. The third is an estimate. It is the probability that the hint has full weight $\Omega$ and some coordinate has $E=-16\gamma$, taking the coordinates and these two events as independent. The other two exceptions need a hint in the very middle of a bucket, which the rejection tests in the standard's signing rule out.

| Probability of $\mathrm{Out}$ | ML-DSA-65 | ML-DSA-87 |
|-|-|-|
| Sampler needs more than one SHAKE block ($b=136$) | $2^{-140.3}$ | $2^{-87.7}$ |
| Sampler needs more than two ($b=272$) | $2^{-463.6}$ | $2^{-364.6}$ |
| The extra cases of $R'$ | about $2^{-22}$ | about $2^{-21}$ |

### Using the standard's own hedging

Lemma 1 has the device pass its randomness through $F$ before signing. But ML-DSA already hashes $rnd$ with a secret $K$ and the message. A device that calls the standard's signing directly is covered too, at the price of two more terms.

**Lemma 6 (standard hedging under malicious randomness).** Change the seed-only signer so that the adversary's 32-byte $rnd$ goes straight into the standard's signing. Let $\mathrm{PRF}'$ be the advantage in telling $(\rho,\rho',\mathsf{S}(K\Vert\cdot))$, for uniform $\xi$, from two uniform strings and a random function. If key $i$ answers at most $q_i$ queries, then

```math
\mathrm{MU}\le N(\mathrm{EUF}+2\,\mathrm{PRF}')+N_s\,\mathrm{PRF}+\sum_i\frac{q_i^2}{2^{257}}.
```

As in Lemma 1, the reductions run the adversary once, add no signing queries and hold for quantum adversaries, with $\mathrm{EUF}$ and $\mathrm{PRF}'$ taken against quantum algorithms that call their oracles classically. A signing call of the theft game maps $rnd$ and the number of the try to 32 bytes by any fixed function, such as a hash, and each try counts in $q_i$.

*Proof.* As in Lemma 1, reach the game for one key with uniform $\xi$. Replace the triple by its ideal version, which costs $\mathrm{PRF}'$. Now each new $(rnd,\mu)$ gets a uniform $\rho''$, and a repeat gets the same signature. Let the forger compute $\mu$ from $pk$, relay each new pair and repeat stored answers. The messages that it sends are among those that the adversary sent. In the EUF game with the ideal triple, each query also gets a uniform $\rho''$, unless the challenger draws the same $rnd$ twice, which has probability below $q_i^2/2^{257}$. Restoring the real triple costs $\mathrm{PRF}'$ again. $\square$

The last term is $2^{-129}$ for one key that signs $2^{64}$ times, and $2^{-99}$ for $2^{30}$ such keys, which make $2^{94}$ signatures between them. It comes from the reduction, whose own challenger may repeat a random value, and it gives no attack. Deriving the randomness as in Lemma 1 removes both it and $\mathrm{PRF}'$. With SHAKE as a random oracle, [note 000007](../../../000007-verified-ml-dsa/) reduces forgery in a game of this kind, with many keys and chosen $rnd$, to the lattice problems under ML-DSA.

### One matrix for everyone

The matrix is most of an expanded key, and opening the handle means hashing all of it. If every key used the same matrix, it could be a constant of the circuit. With ML-DSA-87, that takes the proof from 88 kB to 77 kB (Section G).

In this *shared-matrix* variant, key generation replaces $\rho$ by a public $\rho_0$, so it is no longer the standard's. Signing and verification are unchanged. The value $\rho_0$ is part of $\mathsf{alg}$ and of the label, so that no $\xi$ is used under two values of it, as the proof below requires. The expansion shrinks to $\mathrm{Exp}(pk)=(tr,t_1)$, and Lemma 5 holds for keys that begin with $\rho_0$.

We want to show that forging under a given key is no easier with a shared matrix than with a standard key. The reduction is handed one standard key, and simply declares that key's matrix to be everyone's. This works directly if $\rho_0$ is random. If $\rho_0$ is a fixed constant, we have to model SHAKE as an oracle, so that the reduction can make $\rho_0$ expand to the matrix that it was handed.

**Lemma 7 (shared matrix).**

- (a) If $\rho_0$ is uniform and drawn before the game, then $`\mathrm{MU}\le N(\mathrm{EUF}+2\,\mathrm{PRG})+N_s\,\mathrm{PRF}`$. Here $\mathrm{EUF}$ is that of standard ML-DSA, and $\mathrm{PRG}$ is the advantage in telling $\mathsf{S}(\xi\Vert k\Vert l)$ from 128 uniform bytes. Theorems 1 and 2 hold with this bound.
- (b) If $\rho_0$ is a constant, and $\mathsf{S}$ and $\mathsf{S}'$ are independent classical or quantum random oracles, then the single-key game for framed messages equals the standard game, at one query per query.

*Proof.* (a) In Lemma 1's game for one key, $\xi$ is uniform and independent of $\rho_0$. The key is a function of $(\rho_0,\rho',K)$. This triple is within $\mathrm{PRG}$ of uniform, and so is the standard triple. The forger sets $\rho_0$ to the seed in its challenge key, and makes all other keys and circuits from it. In Theorem 2, $\rho_0$ is independent of the proof oracles, so $\kappa$ applies for each of its values.

(b) Fix $\xi$, and let $`\rho^{*}`$ be the first 32 bytes of $\mathsf{S}(\xi\Vert k\Vert l)$. Let $\pi$ swap the prefixes $\rho_0$ and $`\rho^{*}`$ on 34-byte inputs of $\mathsf{S}'$, and on inputs of $\mathsf{S}$ that are as long as a public key (1,952 or 2,592 bytes). The map $(\mathsf{S}',\mathsf{S})\mapsto(\mathsf{S}'\circ\pi,\mathsf{S}\circ\pi)$ keeps the entry that defines $`\rho^{*}`$. So it is an involution on the space of oracles, and preserves the uniform distribution.

The scheme's other inputs to $\mathsf{S}$ have other lengths, so $\pi$ fixes them. They have 34 bytes in key generation, 66 in sampling secrets and masks, 104 or 135 for $\mu$ (120 or 151 at P2), 128 for $\rho''$, 832 or 1,088 for $\tilde{c}$, and 48 or 64 in SampleInBall. So under the permuted oracles, the shared-matrix key of $\xi$ has the standard key's $A$, secrets, $K$, $t_1$ and $tr$, and signing and verifying are the same functions. The forger reads $`\rho^{*}`$ from its challenge key, shows $(\rho_0,t_1)$ to the adversary, and answers its queries through the classical involution $\pi$. $\square$

Part (b) cannot be combined with Theorem 2, whose provers compute the concrete SHAKE inside a circuit. With a constant $\rho_0$, that theorem takes MU for the shared-matrix scheme as a hypothesis of its own, with (b) as evidence. The same goes for (a) under recursion. A block hash does not count as a constant for (b), because miners choose it after querying the oracles. Nor is it a uniform draw for (a). If the adversary picks $\rho_0$ from $B$ independent uniform candidates, the forger plants the seed of its challenge key in one of them and guesses right with probability $1/B$. The bound on $\mathrm{MU}$ becomes $`N(B\cdot\mathrm{EUF}+(B+1)\mathrm{PRG})+N_s\,\mathrm{PRF}`$. If $\rho_0$ is an output of a separate random oracle, $B$ is the number of classical queries to it, the one that gives $\rho_0$ included.

The lemma bounds the probability of a first forgery, and says nothing about the cost of further ones under the same matrix. [Alkim, Ducas, Pöppelmann and Schwabe](https://eprint.iacr.org/2015/1092) call this concern "all for the price of one", and avoid it by drawing a fresh public parameter for each key exchange.

## D. Links and their composition

We now split a statement between two proof systems. Side A works modulo a prime $q$, and has committed to a vector $w$ that it proves to consist of bits. Side B works over $`\mathbb{F}_2`$, and has committed to bits $w'$. We want to show that $w=w'$ without revealing either, and without making one system imitate the other's arithmetic. Letters start afresh here, and attackers are classical except in Theorem 3(b).

### One row of a link

Take $q=11$ and $w=w'=(1,0,1)$. The prover picks a random *pad* $y$ from 0 to 9, say $y=5$. Side A commits to $y$ along with $w$, and side B commits to its parity $p=1$ along with $w'$. Only then is a random row of bits drawn, say $R=(1,1,1)$, and the prover publishes the *tag* $\zeta=(y+Rw)\bmod 10=7$. Each side proves one linear equation in its own ring:

```math
y+Rw\equiv\zeta\pmod{11},\qquad p+Rw'\equiv\zeta\pmod 2.
```

The tag is uniform, so it hides $w$. But the sum may wrap around: with $y=9$ the tag is 1, and side A's equation is false. The prover cannot announce the wrap, since that would say something about $Rw$. However, $Rw$ is at most 3, so a wrap always leaves a tag below 3. We let side A *skip* its equation whenever the tag is below 3, wrapped or not.

The same rule gives soundness. Whatever residue a cheater commits as $y$, read it as an integer from 0 to 10. If side A's equation holds with a tag from 3 to 9, the sum cannot have wrapped modulo 11 either. So the equation holds over the integers, and we can reduce it modulo 2. Subtracting side B's equation leaves $R(w-w')\equiv p-y\pmod 2$. The right side was fixed before $R$ was drawn, so if $w\ne w'$, this holds for only half of the rows $R$, however the pads were chosen.

A real link repeats this on hundreds of rows, and allows only a few skips (Section E). The rest of this section is about the word "fixed". The rows come from a hash, which a cheater can try many times. And a proof's commitment need not determine one value: it may leave a list of candidates, or be binding only computationally.

### Links in general

**Late-constraint system.** Each side must be able to commit first, and learn part of its statement afterward. Such a system $X$ has its own random oracle $O_X$, optional public parameters, and algorithms $(c,st)\gets\mathsf{Com}(x,\cdot)$, $\pi\gets\mathsf{Prv}(st,\varphi,ctx)$ and $\mathsf{Vf}(c,\varphi,ctx,\pi)$. Here $x$ is the *linked part* of the witness, a value and a pad. The predicate $\varphi(x,\hat{x})$ is chosen after $c$, and may also read the rest of the witness, $\hat{x}$, which is committed with $x$ or later. All later challenges hash $c$, $\varphi$ and the context $ctx$.

**Link.** The parameters $par$ name both systems, their programs, the layout of the committed values and the link's dimensions. They also name a domain $\mathcal{W}$ for side A's value, and the relation $w\sim w'$ that is to hold between the two values. A link consists of keys $`k\in\{0,1\}^{n_k}`$, a sampler of pads $(y,p)$, a tag $t=\mathrm{Tag}(k,w,y)$, a public test $`\mathrm{ok}_k(t)`$, and predicates $`a_{k,t}(w,y)`$ and $`b_{k,t}(w',p)`$ for the two sides. A key *passes* $(w,y,w',p)$ if some $t$ satisfies the test and both predicates.

- The *error* $\delta$ is the maximum of $\Pr_k[k\text{ passes}]$ over $w\in\mathcal{W}$, $w'\nsim w$ and all $y,p$ in the systems' alphabets, since nothing is proved about pads.
- The link is *complete* if, for honest $w\sim w'$, every $k$ and all sampled pads, $`\mathrm{ok}_k(t)`$ implies both predicates.
- It is *hiding* if, for every $k$, the tag has one efficiently samplable distribution $`\mathcal{T}_k`$ for all honest $w$. The *restart rate* is then $`\varrho=\Pr[\neg\mathrm{ok}_k(t)]`$.

**Composed protocol.** Let $\psi_A$ and $\psi_B$ be what the application wants to prove on each side, where $\psi_A$ implies $w\in\mathcal{W}$.

1. The prover commits to $(w,y)$ in $c_A$, and to $(w',p)$ in $c_B$.
2. It derives the key $k=G(par,c_A,c_B)$ from a third random oracle $G$, and computes the tag $t$. If the test fails, it releases nothing, and redoes both commitments with fresh pads.
3. In either order, it makes a proof $\pi_A$ of $`\varphi_A=\psi_A\wedge a_{k,t}`$ and a proof $\pi_B$ of $`\varphi_B=\psi_B\wedge b_{k,t}`$.

The verifier gets the commitments, the tag and the proofs, and accepts if $`\mathrm{ok}_k(t)`$ holds and both proofs verify.

### What we need from each side

For soundness we want a short list, fixed before the key is drawn, of the values that a side may later turn out to hold. There are three ways to get one. The list may be readable from the oracle queries made so far (type $\mathsf{S}$), or determined by the commitment alone (type $\mathsf{I}$). Or we may have only a binding commitment and an extractor that can rewind (type $\mathsf{R}$), and must make the list ourselves.

**Soundness experiment.** An adversary runs in time $T$, verification included. It makes exactly $Q$ distinct queries to $G$, and the one that gives its output's key has index $I$. The *prefix* $s_i$ consists of the public parameters, the adversary's random tape and all oracle answers before the $i$-th answer of $G$, so it fixes the $i$-th input. If the verifier accepts, each side's extractor $E_X$ runs with its own randomness and outputs $(x,\hat{x})$. It is *straight-line* if it is an efficient deterministic function of the adversary's output and the table of $O_X$-queries.

Side $X$ has a given type if the following holds for all adversaries of the size considered. Except with probability $\varepsilon$, either the verifier rejects, or $\varphi_X(x,\hat{x})$ holds together with the type's condition.

- $\mathsf{S}(L,\varepsilon)$: the condition is $x\in\mathrm{Lst}(c_X,D)$, where the function $\mathrm{Lst}$ gives at most $L$ linked parts, and $D$ is the table of $O_X$ in the prefix $s_I$.
- $\mathsf{I}(L,\varepsilon)$: the same, with a list that depends only on $c_X$ and the parameters. It need not be computable.
- $\mathsf{R}(\varepsilon)$: the extractor may rerun the adversary with fresh answers, and also outputs an opening $o$. The condition is $\mathrm{Open}(c_X,x,o)$, an efficient test that calls no oracle. Two openings of one $c$ to different $x$ win a game $`\mathrm{Bind}_X`$. We put $L_X=1$, and write $T_X$ for the expected time of $E_X$ and these checks, counted as zero on rejection.

The predicates are efficient, and $\delta$, $L_A$ and $L_B$ are the largest values over all $par$ that the verifier allows. Section F proves type $\mathsf{S}$ for a proof in the style of Ligero, and types $\mathsf{R}$ and $\mathsf{I}$ for two ways of using an ordinary prover. For any other system the type is a hypothesis. We expect lattice proofs with relaxed openings to have type $\mathsf{R}$.

**Zero knowledge.** The simulator, too, has to commit before it sees the statement. A *chooser* opens up to $J$ sessions. In each it gives $(x,\hat{x})$ and gets $c$, and may then give $(\varphi,ctx)$ with $\varphi(x,\hat{x})$ true and get $\pi$. It queries $O_X$ throughout and outputs a bit. Side $X$ is $\mathsf{Z}(\eta)$ if choosers have advantage at most $\eta$ in telling $(\mathsf{Com},\mathsf{Prv})$ from a simulator $(S_1(),S_2(\varphi,ctx))$, which may program $O_X$ and calls no other oracle. The property is *computational* for efficient choosers and an efficient simulator, and *statistical* for choosers of unbounded time and any simulator.

### The composition theorem

With lists in hand, soundness is a union bound over $Q$ keys and $L_AL_B$ pairs. The interesting case is type $\mathsf{R}$. Stop the adversary just before it receives a key, consider all the ways in which the run could continue, and call the value that is extracted most often the committed one. If other values come out often, then two continuations give two different openings, which breaks binding.

**Theorem 3 (composition).**

(a) In the classical random-oracle model, the probability that the verifier accepts, and the extractors' outputs fail one of $\psi_A$, $\psi_B$ and $w\sim w'$, is at most

```math
\mathrm{Err}=\varepsilon_A+\varepsilon_B+QL_AL_B\,\delta+\sum_{X\text{ of type }\mathsf{R}}\mathrm{Bind}_X.
```

Here $`\mathrm{Bind}_X`$ is the success probability of an algorithm with *expected* time $(1+Q)T+2T_X$. With more sides and links, the bounds of the links add, provided that each key is drawn from $G$ on an input that fixes the commitments it joins, and the types hold for each link.

(b) Let the queries be quantum, and let both sides have type $\mathsf{I}$, where $\varepsilon_X$ now bounds the probability that the verifier accepts although no member of the list satisfies $\varphi_X$ for any $\hat{x}$. Except with probability $\varepsilon_A+\varepsilon_B+8(Q+1)^2L_AL_B\delta$, acceptance implies that both lists have members that do satisfy their predicates, and that every pair of such members has $w\sim w'$.

(c) Let the link be complete and hiding, and let the sides be $\mathsf{Z}(\eta_A)$ and $\mathsf{Z}(\eta_B)$. Then $J$ attempts on chosen valid witnesses, with restarts visible, are within $\eta_A+\eta_B$ of a simulation that reads only $(par,\psi_A,\psi_B,ctx)$ and never programs $G$. One attempt, conditioned on no restart, is within $(\eta_A+\eta_B)/(1-\varrho')$, where $\varrho'$ is the simulation's probability of a restart.

*Proof.* (a) *A list for type $\mathsf{R}$.* Let $\mathrm{Ev}(i,x)$ be the event that the verifier accepts with $I=i$, and $E_X$ outputs $x$ with $\varphi_X$ true and a valid opening. For a prefix $s$ of index $i$, put $r_x=\Pr[\mathrm{Ev}(i,x)\mid s]$ and $r=\sum_xr_x$, and let $`x^{*}(s)`$ be an $x$ with the largest $r_x$. The probability of a valid output other than $`x^{*}(s_I)`$ is $`\sum_i\mathbb{E}_s[r-\max_xr_x]`$. We bound it by $`\mathrm{Bind}_X`$.

The reduction runs the experiment for side $X$. If some $\mathrm{Ev}(i,x)$ occurs, it reruns the adversary from $s_i$ with fresh answers, extracting only when the run accepts with $I=i$, until some $\mathrm{Ev}(i,x'')$ occurs. It outputs both openings, which open the same $c_X$, the one in the $i$-th input. Given $s$, it wins with probability

```math
\sum_xr_x\left(1-\frac{r_x}{r}\right)\ge r-\max_xr_x,
```

and the events for different $i$ are disjoint.

For its running time, let $\tau_i(s)$ be the expected time spent extracting from a run that continues $s$, counted as zero unless the run accepts with $I=i$. Given $s$, the loop starts with probability $r$, and its independent trials succeed with probability $r$. By Wald's identity its expected cost is at most $r\cdot\frac{1}{r}(T+\tau_i(s))$. Since $\sum_i\mathbb{E}[\tau_i]=T_X$, the loops cost $QT+T_X$, and the first run costs $T+T_X$. So, except with probability $`\varepsilon_X+\mathrm{Bind}_X`$, the output satisfies $\varphi_X$ and lies in the list $`\{x^{*}(s_I)\}`$.

*The key.* For every type, the list for the $i$-th input is now a function of $s_i$, and the $i$-th answer $k_i$ is uniform given $s_i$. So $k_i$ passes some pair of members with $w\in\mathcal{W}$ and $w'\nsim w$ with probability at most $L_AL_B\delta$. Take the union over $i$. Outside all these events, the extracted parts are members of the lists for index $I$, $\psi_A$ gives $w\in\mathcal{W}$, and the tag shows that $k_I$ passes them. So $w\sim w'$. For several links, apply this to each, with one run of each extractor.

(b) We turn the search for a bad key into unstructured search. For an input $\iota$ of $G$, let $B(\iota)$ be the set of keys that pass some pair of members with $w\in\mathcal{W}$ and $w'\nsim w$. Its density $\lambda(\iota)$ is at most $\lambda=L_AL_B\delta$. Draw a bit $g(\iota)$ with mean $\lambda(\iota)$, a uniform key $f_1(\iota)$ in $B(\iota)$, and a uniform key $f_0(\iota)$ outside it. With $\Delta=f_0\oplus f_1$, the function $G(\iota)=f_0(\iota)\oplus g(\iota)\Delta(\iota)$ is a random oracle.

One query to $g$ answers one query to $G$. In the Hadamard basis $h$ of the answer register, compute the bit $\langle h,\Delta(\iota)\rangle$, query $g$ on that bit's Hadamard transform to get the phase $(-1)^{g(\iota)\langle h,\Delta(\iota)\rangle}$, uncompute the bit, and add $f_0$. By Lemma 2.1 of [Kiltz, Lyubashevsky and Schaffner](https://eprint.iacr.org/2017/916), the adversary outputs an $\iota$ with $g(\iota)=1$ with probability at most $8(Q+1)^2\lambda$. Conclude as in (a).

(c) Replace one side's $(c,\pi)$ by its simulator's, taking a computational side first if there is one. The distinguisher and the rest of the prover form a chooser: they hold the values and pads, and by completeness $\varphi$ is true whenever they ask for a proof. Then replace the other side. If it is computational, so was the first, whose simulator is then efficient, and in any case the first simulator does not query this side's oracle. Now each attempt's commitments, and hence its key, are independent of its pads, which enter only $t$. So $t$ has distribution $`\mathcal{T}_k`$, and a restart is a function of $(k,t)$.

For the last claim, let $P$ and $P'$ be the real and simulated distributions of the outcome in $`\{0,1,\text{restart}\}`$. Their distance is at most $\eta=\eta_A+\eta_B$, since a chooser can output membership in any subset. With $`U=\{0,1\}`$ and $m_U=\max(P(U),P'(U))\ge 1-\varrho'$, the conditioned distributions overlap in at least $\sum_U\min(P,P')/m_U\ge(m_U-\eta)/m_U$. $\square$

*The price of type $\mathsf{R}$.* The proof has no square-root loss in probability, but its reduction runs in expected time about $QT$, as does a rewinding Fiat–Shamir extractor. So we prove only half of the binding game's bits.

For example, let binding rest on a 256-bit hash in which time $T'$ finds a collision with probability at most $T'^2/2^{256}$. Stopping an algorithm of expected time $\bar{T}$ at $T'=(2^{256}\bar{T})^{1/3}$ bounds its success by $2(\bar{T}/2^{128})^{2/3}$, by Markov's inequality. For an ideal hash the bound improves to $2\bar{T}/2^{128}$, since each of the first $2^{128}$ queries collides with probability below $2^{-128}$, and more are made with probability at most $\bar{T}/2^{128}$. [Jaeger and Tessaro](https://eprint.iacr.org/2020/1213) give bounds of both kinds. Both become vacuous near $Q=T=2^{64}$, or $2^{96}$ with 384-bit digests.

Theorem 3 gives no bound for quantum queries when a side has type $\mathsf{S}$ or $\mathsf{R}$, and the only side A on this page has type $\mathsf{S}$ (Lemma 12). So part (b) covers none of our pairs. For a side A of type $\mathsf{I}$ with $L_A=1$, and the list adapter at the parameters of Section G, we [compute](../../code/signing/hidden-stock-signatures/parameters.py) that its last term reaches 1/2 at about $2^{63}$ queries. The proof of part (c) is straight-line. It carries over to quantum queries if both sides are $\mathsf{Z}$ against choosers that make such queries and simulate $G$ and the other side's oracle.

The theorem gives no simulation extractability. It does not apply after merging, where a circuit evaluates $G$ or $O_X$, or the commitments are hidden behind a hash.

### Theft with linked proofs

Section B needed straight-line extraction, so a side A that has to be rewound looks useless against theft. But the reduction never has to run side A's extractor. Its mere existence shows that the value extracted from side B has the properties that side A proved.

**Theorem 4 (straight-line extraction through a link).** In the setting of Theorem 3(a), let $E_B$ be straight-line and let side A have any type. Suppose that $\psi_A$, $\psi_B$ and $w\sim w'$ imply an efficient predicate $`\chi(w',\hat{x}_B)`$. An adversary outputs any number of accepted pairs of proofs. The probability that the output of $E_B$ fails $\psi_B\wedge\chi$ on some pair is at most $\mathrm{Err}$ for one pair, with all verifications and runs of $E_B$ added to $T$ and $Q$.

*Proof.* A wrapper runs the adversary, records its queries, verifies all pairs, runs $E_B$ on each with the final table, and outputs the first accepted pair that fails. In the soundness experiment for the wrapper, $E_B$ has the same input. So it fails again, and the event of Theorem 3(a) occurs. $\square$

The next theorem returns to the games of Section A, with its functions $F$ and $H$.

**Theorem 5 (theft with linked proofs).** Let validators accept only the inline form, with its statement proved by a linked pair that they check directly. Let the adversary be classical, in the random-oracle model. Suppose that $G$, $O_A$ and $O_B$ are not called by $F$, $H$, the signature scheme or the predicates, and that one of the following holds.

- (a) Both extractors are straight-line, and whenever $\psi_A$, $\psi_B$ and $w\sim w'$ hold, an inline witness can be computed efficiently from their two outputs.
- (b) Only $E_B$ is straight-line, and under the same conditions an inline witness can be computed efficiently from $`(w',\hat{x}_B)`$ alone.

Then $`\mathrm{Theft}_{\Pi}\le\mathrm{MU}+\mathrm{CR}+\mathrm{Err}`$, with $q_s$ unchanged and $\mathrm{Err}$ taken for the adversary and the challenger together. If a side's statement has a trapdoor branch, an extracted $s$ counts as a failure of that side, so $\mathrm{TD}$ is part of its $\varepsilon_X$. If validators accept only the detached form instead, and the linked pair proves its second statement, read (a) and (b) for a witness of that statement, and let the first proof meet the hypotheses of Theorem 2, with an oracle of its own that nothing in the pair calls. Then add $\kappa+\mathrm{TD}$, and count that proof's verification in $T$.

*Proof.* The adversary and the challenger, with all seeds on the random tape, form one adversary of the soundness experiment. Rerunning it reruns the devices, which is harmless, since the binding reduction holds the seeds. By Theorem 3(a), the extractors' outputs satisfy the three conditions except with probability $\mathrm{Err}$. The reduction to $`\mathrm{Theft}_W`$ samples the oracles and parameters, relays the challenger's messages once, and runs only the straight-line extractors. These read only the first run of the experiment, so their outputs have the same joint distribution with the log as there, whether or not $E_A$ runs afterward. Apply Theorem 1. $\square$

The transfers of Section B cannot carry this theorem through recursion. A transfer ends with witnesses, and witnesses for a link's equations show nothing, since anyone who knows the key can solve for the pads.

*A split of ML-DSA.* Here is how the relation $R'$ of Section C could be divided, in that section's notation. The linked bits are those of $w_1$, $c$ (two for each coefficient), $t_1$ and, for standard keys, $A$. Side A proves over $`\mathbb{F}_q`$ that they are bits, and that the ranges, the ring equation and the bound on hints hold. Side B proves the part relation, opens the handle, and computes $\mu$, $\tilde{c}$ and the sampler. Equal bits on both sides give a witness of $R'$, which is case (a). Linking the bits of $z$ as well gives case (b), because side B's bits then determine $r$, and $(r,w_1)$ determines $E$. The fewest flags that express $E$ are no more than side A used, so they meet the bound on hints. Section G computes the sizes of the links for this split.

## E. The wrap link

This is the example of Section D with many rows. Side A works modulo a prime $q$, its value lies in $`\mathcal{W}=\{0,1\}^n`$, side B works over $`\mathbb{F}_2`$, and $w\sim w'$ means $w=w'$. A key gives an $m\times n$ matrix $R_k$ of bits, so each entry of the integer vector $s=R_kw$ is at most $n$.

Let $M\ge n$ be even. The pads are a uniform $y\in[0,M)^m$ and $p=y\bmod 2$, and the tag is

```math
\zeta=(y+s)\bmod M.
```

The test requires $`0\le\zeta_i<M`$, and side B proves $p+R_kw'\equiv\zeta\pmod 2$ on all rows. Side A has two ways to deal with wraps. It can skip the rows that might have wrapped, or spend a product on each row to allow both outcomes.

- *Linear mode* needs $M\le q$. Row $i$ is *skipped* if $`\zeta_i<n`$, and the test allows at most $d$ skips. Side A proves $y_i+s_i\equiv\zeta_i\pmod q$ on the other rows.
- *Quadratic mode* needs $2M+n\le q$, and has $d=0$. Side A proves $(y_i+s_i-\zeta_i)(y_i+s_i-\zeta_i-M)\equiv 0\pmod q$ on all rows.

As in the example, a cheater is left hoping that $R_k$ maps a nonzero difference to a target chosen in advance, on all but $d$ rows. So let $u(d)$ be the maximum, over bit vectors $D\ne 0$ and $v$, of the probability over $k$ that $R_kD+v$ has at most $d$ odd entries.

**Lemma 8 (wrap link).** The wrap link is complete and perfectly hiding, and $\delta\le u(d)$. Quadratic mode never restarts. Linear mode restarts with probability $\Pr[\mathrm{Bin}(m,n/M)>d]$.

*Proof.* Adding $s$ permutes $`\mathbb{Z}_M^m`$, so $\zeta$ is uniform, and rows are skipped independently with probability $n/M$. As $0\le s_i\le M$, the sum $y_i+s_i$ is $\zeta_i$ or $\zeta_i+M$. The second case gives $`\zeta_i<s_i\le n`$, which linear mode skips. Side B's equation holds because $M$ is even.

For the error, fix $w\in\mathcal{W}$, $w'\ne w$, $`y\in\mathbb{Z}_q^m`$ and $p$. Let $`y_i^{*}`$ be the representative of $y_i$ in $[0,q)$ for linear mode, or in $[-n,q-n)$ for quadratic mode. It does not depend on $k$. On a checked row, $\zeta_i+\vartheta M-s_i\equiv y_i\pmod q$, where $\vartheta=0$ in linear mode, and $`\vartheta\in\{0,1\}`$ in quadratic mode because $q$ is prime. The left side lies in $[0,M)$ or in $[-n,2M)$ respectively, so it equals $`y_i^{*}`$. Hence $`\zeta_i\equiv y_i^{*}+s_i\pmod 2`$. With side B's equation, $`R_k(w-w')+y^{*}-p`$ is even on all checked rows. $\square$

A uniform matrix would do, but side B would pay for all $mn$ of its entries. A prover over a binary field would much rather evaluate a polynomial, by Horner's rule. That is still a linear map on bits, so side A can treat it as a matrix of zeros and ones.

**Lemma 9 (Horner keys).** Cut $w$ into $b=\lceil n/f\rceil$ blocks $`W_0,\ldots,W_{b-1}\in\mathrm{GF}(2^f)`$. For a key $a\in\mathrm{GF}(2^f)$, let $R_a$ be the first $m\le f$ rows of the bit matrix of $w\mapsto\sum_ia^{i+1}W_i$. Then

```math
u(d)\le\frac{b\,V(m,d)}{2^m},\qquad\text{where }V(m,d)=\sum_{i\le d}\binom{m}{i}.
```

Stacking $J$ independent keys, each with $f$ rows, gives $u(d)\le b^JV(Jf,d)/2^{Jf}$.

*Proof.* For $D\ne 0$, the sum $\sum_ia^{i+1}D_i$ is a nonconstant polynomial in $a$ of degree at most $b$, so it takes each value at most $b$ times. There are $V(m,d)2^{f-m}$ values that leave at most $d$ nonzero entries. With $J$ keys, each of the $V(Jf,d)$ such tuples has probability at most $(b/2^f)^J$. $\square$

Side B now pays one field product per block. Side A's verifier combines the rows with a random vector $\upsilon$, and so has to compute the *weights* $\upsilon^{\top}R_a$. With tables, this takes $m/8$ additions per linked bit for each $\upsilon$.

## F. The two sides, prover randomness and lower bounds

### Using an ordinary prover as side B

An existing prover may offer no way to pause between committing and proving. An *adapter* supplies the pause from outside. We make the commitment $c_B$ ourselves, derive the key, and then run the unchanged prover on a statement that includes opening $c_B$. The prover's argument must be straight-line with error $\kappa$, and have an efficient zero-knowledge simulator with advantage $\eta_0$ over $J$ proofs. The functions by which an adapter commits are fixed by $par$, and call none of $G$, $O_A$ and $O_B$. Each attempt, restarts included, draws its salt or seed afresh and keeps it secret. The obvious commitment is a hash.

**Lemma 10 (hash adapter).** Let $`c_B=H_{\mathsf{an}}(w',p,salt)`$, and let $\pi_B$ prove $\varphi_B$ and this equation. Then side B has type $\mathsf{R}(\kappa)$ with a straight-line extractor, and $`\mathrm{Bind}_B`$ is collision finding. It is computationally $\mathsf{Z}(\eta_0+\eta_h)$, where $\eta_h$ is the advantage in telling $J$ values $`H_{\mathsf{an}}(x,salt)`$ from $`H_{\mathsf{an}}(0,salt)`$, for adaptively chosen $x$ and fresh salts.

*Proof.* The witness contains the opening $o=salt$, and $\mathrm{Open}$ recomputes the hash. For zero knowledge, first simulate the proofs, whose statements are true, and then replace the digests. $\square$

We give the salt 64 bytes. If it had only 32, like the digest, then for a random function about a fraction $1/e$ of wrong values would have no matching salt, and an observer with unlimited time could rule them out.

The hash adapter has type $\mathsf{R}$ even though its extractor never rewinds. A circuit computes $`H_{\mathsf{an}}`$, so we cannot treat it as an oracle and read the value from its queries. Theorem 3 therefore gives at most 64 bits with 256-bit digests, whatever side A is. The second adapter avoids this loss by encrypting the value under a short seed, so that there are no more openings than seeds.

**Lemma 11 (list adapter, for the wrap link).** Let $G_1$ and $G_2$ be any functions of a $\sigma$-bit seed $sd'$. Put $c_B=w'\oplus G_1(sd')$ and $p=G_2(sd')$ for a uniform seed, and let $y$ have parities $p$ and uniform higher bits. Let $\pi_B$ prove $\varphi_B$ and both equations, with $sd'$ in the witness. Then side B has type $\mathsf{I}(2^{\sigma},\kappa)$ with a straight-line extractor. If side A is $\mathsf{Z}(\eta_A)$, the composed view of $J$ attempts is within $`\eta_0+\mathrm{PRG}_J+\eta_A`$ of the simulation, where $`\mathrm{PRG}_J`$ is the advantage in telling $J$ outputs of $(G_1,G_2)$ from uniform strings.

*Proof.* The list is $`\{(c_B\oplus G_1(sd'),G_2(sd'))\}`$, over all seeds. An extracted witness $(w',p,sd')$ meets both equations, so its $(w',p)$ is in the list. For hiding, simulate $\pi_B$, whose statement is true because the wrap link is complete for all pads with $p=y\bmod 2$. Then replace the generator's outputs by uniform strings, while side A is still real and efficient. Now $c_B$ is uniform and independent, and $y$ is uniform. Continue as in Theorem 3(c), with the hiding of Lemma 8. $\square$

Here soundness uses no property of the functions inside the circuit, and side B adds no binding term. In exchange, $c_B$ is as long as the value, and the long list means that 128 bits need $\delta\le 2^{-128-\sigma}$.

The list adapter hides only computationally. An observer with unlimited time can try every seed against side B's equation, which a wrong value meets with probability at most $u(0)$, far below $2^{-\sigma}$. So it is almost always left with the true value alone. The generic values of $`\mathrm{PRG}_J`$, for ideal $G_1$ and $G_2$, are about $JQ/2^{\sigma}$ classically and $4JQ^2/2^{\sigma}$ quantumly, the latter by Lemma K5 of [the toolkit for quantum oracles](../quantum-proofs/quantum-oracle-kit.md). At $\sigma=256$, $J=2^{40}$ and $Q=2^{64}$ these [come to](../../code/signing/hidden-stock-signatures/parameters.py) $2^{-152}$ and $2^{-86}$.

If the prover takes a digest of its statement as public input, add $\mathrm{CR}$ to $\kappa$ in both lemmas, as in Theorem 2. If the simulator works by a trapdoor, add $\mathrm{TD}$ as well. The advantages $\eta_h$, $`\mathrm{PRG}_J`$ and $\eta_A$ are then against distinguishers that hold the trapdoor.

### A Ligero-style proof as side A

Side A has to prove that committed values are bits and satisfy linear equations that arrive late. A masked proof in the style of Ligero ([Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608)) does this, since it commits to a table first and learns the equations afterward.

Let $`H_0\subset\mathbb{F}_q`$ be the subgroup of order 256, and $D$ a coset of the subgroup of order $N=8{,}192$ that is disjoint from it. A *row* is a polynomial of degree below 512.

1. *Commit.* Each 256 entries of $w$ or $y$ become the values on $H_0$ of a row $f_l$ that is otherwise uniform. For $i=1,\ldots,6$ there are pairs of uniform rows that define masks $\mu_i=a_i+X^{256}a'_i$ and $\nu_i=b_i+X^{256}b'_i$, where $\mu_i$ is conditioned to sum to zero on $H_0$. There are also 13 uniform rows $c_j$. Leaf $x\in D$ of a Merkle tree hashes $x$, a uniform 256-bit salt of its own and the values of all rows at $x$. The root is $c_A$.
2. *Combine.* The oracle, asked at $(c_A,\varphi,ctx)$, gives uniform coefficients for three kinds of sums. The prover sends 13 rows $P_j$, each $c_j$ plus a combination of all rows other than the $c$'s. It sends six polynomials $L_i=\mu_i+\sum_l\alpha_{il}f_l$ of degree below 768, where $\alpha_{il}$ has degree below 256 and takes on $H_0$ the weights of the $i$-th combination of the equations. And it sends six polynomials $B_i$ of degree below 768, each $\nu_i$ plus a combination of the $f_l(f_l-1)/(X^{256}-1)$ over the rows of bits.
3. *Open.* The oracle, asked at its first answer and these polynomials, gives a uniform set of $T=155$ points of $D$, and the prover opens their leaves. The verifier checks the bound on the degree of each of the 25 polynomials, and the path to $c_A$ from each opened leaf, at the position that its point fixes. It also checks that $L_i$ sums on $H_0$ to the $i$-th combination of the right sides, and that all 25 identities hold at the opened points.

Leaves, nodes and the queries of steps 2 and 3 carry four distinct tags.

**Lemma 12 (side A).** Let $\varphi$ say that the rows of $w$ hold bits, and that some linear equations over $`\mathbb{F}_q`$ hold on the entries of $w$ and $y$. Let the oracle $O_A$ have 256-bit digests, and let $Q'$ bound the queries to $O_A$ and $G$ together. This system has type $\mathsf{S}(1,\varepsilon_A)$ with a straight-line extractor and $\varepsilon_A\le Q'\epsilon_0+3Q'^2/2^{257}$, where $\epsilon_0$ is the largest of $(N/q)^{13}$, $q^{-6}$ and $\binom{4608}{155}/\binom{8192}{155}$. For ML-DSA's $q$ the first is the largest, and $`\epsilon_0<2^{-129.9}`$. It is statistically $\mathsf{Z}(\eta_A)$ with $\eta_A\le J(Q'+JN)/2^{256}$.

*Proof.* *Reading the table.* Each query names at most two digests. Except with probability $3Q'^2/2^{257}$, no answer of $O_A$ repeats an earlier answer or a digest named in an earlier query. Assume this. Then the leaves that the table of queries shows under $c_A$ are the same at the end as when $c_A$ was first named, and only these can be opened. Put zeros in the others, and let $U$ be the resulting rows, without the $c_j$. Call $U$ *close* if rows of degree below 512 agree with it outside one set of at most $e=3{,}584$ points. Two such polynomials differ on at least $N-511>2e$ points, so the rows are then unique and can be decoded efficiently. The list holds their values on $H_0$, and the extractor outputs these.

*First query.* It comes after $U$ is fixed. If $U$ is not close, then by Theorem 1.6 of [Ben-Sasson et al.](https://eprint.iacr.org/2020/654), at the relative distance $`e/N=7/16<(1-512/N)/2`$, each of the 13 sums is within $e$ of a row with probability at most $N/q$, independently. That theorem is for affine spaces, and we take the committed $c_j$, whatever it is, as the offset. Suppose that $U$ is close and its decoding violates an equation. The sum of $\mu_i$ on $H_0$ is fixed, whatever it is, so each true $L_i$ has the right sum with probability $1/q$. If the decoding has an entry that is not a bit, each combination of the $f_l(f_l-1)$ vanishes at that point of $H_0$ with probability $1/q$. So a first query is bad with probability at most $\max((N/q)^{13},q^{-6})$.

*Second query.* After a good first query, some identity holds on few points. If $U$ is not close, some $P_j$ agrees with its combination on fewer than $N-e=4{,}608$ points. Otherwise some $L_i$ differs from the true one, or some $(B_i-\nu_i)(X^{256}-1)$ vanishes at a point of $H_0$ where its combination does not. Both sides have degree at most 1,023, so the identity holds on at most $e+1{,}023$ points of the committed table. All opened points fall among 4,608 with probability $\binom{4608}{155}/\binom{8192}{155}<2^{-130.3}$. A tagged query is a first query or a second one, never both, so each query is bad with probability at most $\epsilon_0$. Take the union over the queries.

*Zero knowledge.* Since $T\le 256$ and $X^{256}-1$ has no root in $D$, the opened values of each $f_l$ are uniform. The pair $(a_i,a'_i)$ gives the same $\mu_i$ after adding $(-X^{256}g,g)$ for any $g$ of degree below 256. So $L_i$ is uniform among the polynomials with the right sum, the opened values of $a'_i$ are uniform given $L_i$, and the identity fixes those of $a_i$. The same holds for $B_i$ with no condition on the sum. Each $P_j$ is a uniform row, and its identity fixes the opened values of $c_j$. The simulator builds the tree over uniform leaf digests, samples the polynomials and the opened values in this way, and programs the $T$ opened leaves under fresh salts. The two views agree unless some query, by the chooser or in another session, names the point and salt of a leaf before it is opened. A query does so with probability at most $J/2^{256}$. $\square$

This covers the wrap link in linear mode. Quadratic mode, and the ring equation in the split of ML-DSA, need a side A that also tests products.

The bound $\eta_A$ is for true randomness and classical queries. A prover that expands a seed, as our prototype does, adds the advantage in telling its expansions from uniform ($\mathrm{PRF}$ in Proposition 2, if the seed is derived), and is only computationally $\mathsf{Z}$. For quantum queries we have a sketch: Lemma K3 of [the toolkit for quantum oracles](../quantum-proofs/quantum-oracle-kit.md), with each session closing the leaf inputs that hold its salts, gives a leading term $2Q'\sqrt{J}/2^{128}$. This is $2^{-43}$ at $J=2^{40}$ and $Q'=2^{64}$.

The lemma does not stretch to P2. Longer digests, and 26 and 12 sums in place of 13 and 6, are easy to supply. But we [compute](../../code/signing/hidden-stock-signatures/parameters.py) that an error of $2^{-256}$ in step 3 takes $T=301$ points, while zero knowledge needs $T\le 256$, which gives $2^{-217}$. A side A for P2 needs longer masks on its rows.

### A pad answers one key

Two tags on one pad reveal $`(R_k-R_{k'})w\bmod M`$. Likewise, the commitment of an interactive oracle proof is masked for only one opening. So a host that repeats its randomness, after a rollback for instance, can leak $w$, which costs privacy if $w$ is a public key and funds if it is a secret. As with the device, the remedy is to derive the randomness from everything that the output depends on.

**Proposition 2 (derived prover randomness).** Let everything that a call to the prover releases be a deterministic function of an input $\mathcal{I}$ and some randomness. Let the randomness be $F(\text{host key};\mathcal{I})$, for a uniform secret host key. Then any sequence of calls is within $\mathrm{PRF}$ of one that has fresh uniform randomness for each distinct $\mathcal{I}$, and identical output on repeats.

*Proof.* Replace $F$ by a random function. $\square$

The work is in meeting the hypotheses.

- *The input is complete.* For a link, $\mathcal{I}$ holds $par$, both statements, contexts and witnesses, and the number of restarts so far.
- *There is one function.* So $\mathcal{I}$ also names the prover's build, circuit and parameters, any proof-of-work search takes the least nonce, and the host has no faults.
- *The host key is secret.* It is one fixed uniform key, and has to protect a host whose random generator fails. So the generator's output goes into $\mathcal{I}$, and is neither used as the host key nor XORed into it. The blinding value $\theta$ of (C1), or a salt, is not enough for a host key, since whoever made an earlier proof for the part holds it. And the host key must stay secret, because whoever learns it can test a guess of $\mathcal{I}$ against any past proof.

The first condition fails when an input arrives after the commitments. This happens if the link key is drawn from the root of a batch, or if a commitment is made before the signature exists and extended later. The prover then needs true randomness, kept in memory and used for one answer.

Our prototype [runs these attacks](../../code/signing/hidden-stock-signatures/link.out) on our own link, with a 256-bit value. When the randomness depends on a seed alone, it solves for the value from three proofs with different parameters, or from four with different contexts. With randomness as in Proposition 2, both attacks fail, but three link keys drawn from different batch roots still give the value away.

### How small a link can be

Hiding works against soundness. Every value has the same distribution of tags, so a cheater can commit to different values on the two sides and hope that their tags coincide.

**Lemma 13 (lower bounds).** Take a complete, hiding link with honest pairs $w\sim w'$ and $\hat{w}\sim\hat{w}'$, where $w\nsim\hat{w}'$. If side B's predicate reads $t$ through $\beta_t$ bits, then $\delta\ge(1-\varrho)^22^{-\beta_t}$. If either side's pad takes $P$ values, then $\delta\ge(1-\varrho)/P$.

*Proof.* Draw independent pads $(y,p)$ and $(\hat{y},\hat{p})$ before $k$, and let $t$ and $\hat{t}$ be the tags for $w$ and $\hat{w}$. Given $k$, they are independent with distribution $`\mathcal{T}_k`$. By Cauchy–Schwarz, both pass the test and agree on the bits read with probability at least $(1-\varrho_k)^22^{-\beta_t}$, where $\varrho_k$ is the restart rate for this key. In that case $t$ satisfies $`a_{k,t}(w,y)`$ and $`b_{k,t}(\hat{w}',\hat{p})`$. Averaging over $k$ gives the first bound by convexity, since an average over pads is at most $\delta$.

For side B's pad, if $t$ passes the test, it is also a tag of $\hat{w}$ under some sampled pads, so $`b_{k,t}(\hat{w}',\hat{p})`$ holds for some $\hat{p}$. A uniform guess, made before $k$, is right with probability at least $1/P$. For side A's pad, use $\hat{t}$ and guess $y$. $\square$

In quadratic mode with Horner keys, side B reads $m$ bits of the tag and holds an $m$-bit pad, for an error of at most $b/2^m$. So that side is optimal to within $\log_2b$ bits, while the whole tag is longer by a factor of $\log_2M$.

## G. Parameters and measurements

### The theft bound

Take the formulas for $\kappa$ in Section B, and the generic value $\mathrm{CR}=Q^2/2^{257}$. We [compute](../../code/signing/hidden-stock-signatures/parameters.py) the number of queries at which these terms reach 1/2. The last line assumes that the same formulas hold with longer digests.

| Error per round | Digest bits | Classical, $\kappa+\mathrm{CR}$ | Quantum, $\kappa$ |
|-|-|-|-|
| $2^{-132}$ (the proofs below) | 256 | $2^{127.4}$ | $2^{63.8}$ |
| $2^{-128}$ (P1) | 256 | $2^{126.6}$ | $2^{61.8}$ |
| $2^{-256}$ (P2) | 384 | $2^{191.5}$ | $2^{125.7}$ |

The signature term loses $\log_2N$ bits from the scheme's own strength, which is 30 bits for $2^{30}$ keys and only a few for a victim named in advance. The PRF term loses $\log_2N_s$.

The same script evaluates the terms that the table leaves out, for ideal functions and $n$-bit digests, with the lemmas of [the toolkit for quantum oracles](../quantum-proofs/quantum-oracle-kit.md). Against quantum queries, $\mathrm{CR}$ is about $\frac{8}{3}Q^3/2^n$ (K4c) and $\mathrm{TD}$ is at most $(2Q+1)^2/2^n$ (K2). Here $Q$ includes the devices' own calls to $H$, which the reductions make. Adding both terms moves no entry while there are at most $2^{83}$ of these. For a 256-bit seed, $\mathrm{PRF}$ is $Q/2^{256}$ classically and about $4Q^2/2^{256}$ quantumly (K5). With up to $2^{30}$ seeds this moves only the quantum entry for P2, to $2^{125.5}$ for one seed and to $2^{111.5}$ for $N_s=2^{30}$.

A longer seed would not repair this for ML-DSA. Its key generation also starts from 256 bits, so a Grover search makes $\mathrm{EUF}$ about $Q^2/2^{256}$ or more, and $N\cdot\mathrm{EUF}$ reaches 1/2 by $2^{112.5}$ for $2^{30}$ keys. ML-DSA-65 also has only [$2^{225}$ challenges](../zero-knowledge/lattice-signature-exposure.md) $c$, against $2^{257}$ for ML-DSA-87. A forger can fix $c$ and search for a $z$ on which the verifier's hash gives $c$ back, so Grover's algorithm takes $\mathrm{EUF}$ to 1/2 at about $2^{113}$ queries, even for one key. So with ML-DSA the quantum figure for P2 comes near $2^{125}$ only for ML-DSA-87, only for a victim named in advance, and only if recording a query is cheap (Section B).

The classical figure for P2 needs ML-DSA-87 too. If we model $\mathrm{EUF}$ as time divided by the classical core-SVP cost, $2^{182}$ for ML-DSA-65, the term reaches 1/2 at $2^{181}$ for one key and at $2^{151}$ for $2^{30}$. A signature check at P2 would also [need larger fields](product-lane-signature-proof.md) in the product lane.

The cap of $2^{83}$ on the devices' calls to $H$ comes from $\mathrm{CR}$. With 256-bit digests, its quantum value reaches 1/2 at $2^{84.5}$ calls, so it says nothing when $2^{30}$ keys sign $2^{64}$ times each. This is a loss of the count, which charges the devices' classical calls as quantum ones. For $C$ classical calls beside $Q$ quantum ones, [Hamoudi, Liu and Sinha](https://eprint.iacr.org/2024/360) (Theorem 6.1) show that the best probability of a collision has order $(C^2+CQ^2+Q^3)/2^n$, which is about $2^{-34}$ at $C=2^{94}$ and $Q=2^{63.8}$.

### A signature check in the wallet proof

[The signature circuits](../../code/shared/signature-rows) extend the BLAKE3 wallet proof with the product lane, and with a *bit lane* for Boolean circuits such as Keccak (Section 2.2 of [the page on authorization from a standard signer](../keys/stock-signer-authorization.md)). They check the ring equation by Lemma 9 of [the page on the product lane](product-lane-signature-proof.md), which is a deterministic relation, as (KF) requires. The lanes add challenges, whose errors belong to $\kappa$. Corollary 1 there keeps the formula for $\kappa$ under three conditions. The sizes must stay within its limits and leave room in the commitment for the lanes' masks, as ours do. The circuit's key must hash the forms of the product lane's slots. And the proof's hash calls must name the product lane, its size and that page's $n_a$ (Section H).

The table is for two inputs and two outputs, with [counts](../../code/shared/signature-rows/sizes.out) and [bytes and times](../../code/shared/signature-rows/times.out) from the programs. Times are for one core of a Xeon Platinum 8488C. A *block* is the room that one hash call takes in a circuit. "Standard" means ML-DSA-87, and "shared" is its variant with a constant matrix, which needs the extra hypothesis of Section C. The unsigned proof is the first proof of the early-leaf variant.

| Proof | Blocks | Size (kB) | Proving (ms) | Hash calls to verify |
|-|-|-|-|-|
| No signature | 503 | 66.2 | 118 | 1,131 |
| Inline, ML-DSA-65, one check | 1,072 | 81.8 | 227 | 1,397 |
| Inline, standard, one check | 1,461 | 88.5 | 284 | 1,504 |
| Inline, standard, two checks | 2,424 | 95.8 | 517 | 1,644 |
| The same, tuned for size | 2,424 | 89.4 | 756 | 1,537 |
| Inline, shared, one check | 759 | 76.9 | 185 | 1,301 |
| Inline, shared, two checks | 1,020 | 81.6 | 256 | 1,393 |
| Detached, first proof | 497 | 66.2 | 118 | 1,130 |
| Second proof, shared, one check | 271 | 66.4 | 145 | 1,125 |
| Second proof, shared, two checks | 532 | 72.8 | 219 | 1,238 |
| Second proof, standard, two checks | 1,936 | 89.8 | 471 | 1,545 |
| Wrapped, outer proof, shared, two checks | 1,745 | 89.7 | 416 | 1,549 |
| Wrapped, outer proof, standard, two checks | 3,146 | 90.9 | 1,191 | 1,519 |

Sizes vary by a few hundred bytes from one proof to the next. The last column is for Merkle trees that put data in BLAKE3's key slot, and so [assume](../short-proofs/blake3-leaf-proof.md) collision resistance with a freely chosen chaining value. [Trees with a fixed key](../zero-knowledge/hiding-binary-iop.md) take about 24% more calls.

A proof grows slowly with its circuit: one standard check nearly triples the circuit, and adds only a third to the proof. For the same reason, even a small second circuit is expensive. The detached form takes 133 to 156 kB in all, and with two standard checks it takes 2,675 hash calls to verify. The wrapped form gets back to one proof, after about 115 ms of proving before the signature.

Outside a circuit, the unsigned proof verifies in 2.1 ms and the proof with one standard check in 5.2 ms. Its merge [costs](../../code/shared/signature-rows/times.out) one core 119 ms for each transaction, up from 92. Our merge circuits can hold the verifier of every inline and wrapped proof in the table other than the one with 1,644 calls. That exception explains the line tuned for size.

Without the product lane, an *adder circuit* does the arithmetic with binary adders. With one check, the inline proof then takes 2,349 blocks for standard keys and 1,128 for shared ones, against 1,461 and 759. The proofs barely grow, to 90 kB with 1,552 hash calls and 78 kB with 1,344. Section H of [the page on the product lane](product-lane-signature-proof.md) compares the two in detail.

*What the unchecked expansion saves.* A standard check adds 958 blocks, and 738 of them go to opening the handle. [A circuit that computes](stock-signer-row-lemmas.md) $A$, $tr$ and the transform of $t_1$ instead takes 300 Keccak permutations, and 1,095 blocks in all, the step [from 215 to 1,310](../../code/signing/stock-signer-row-lemmas/counts.out). So we save about a third of this item. A ledger that would rather not freeze a representation can register the identity as its expansion, and pay the difference.

### The device, and other signatures

A device that keeps only its seed generates its key again for each approval, signs, and verifies the result. For ML-DSA-87, [our firmware](../../code/shared/mldsa-signer) does this in 26 million cycles and 15.5 kB of memory on an emulated Cortex-M4, and takes 5.5 million more for the handle. With the matrix kept in memory, it takes 13 and 2.7 million in 60 kB. (The pqm4 figures reported by [Kim, van Vredendaal, Banegas and Seo](https://eprint.iacr.org/2026/635) add up to 15.8 million cycles with 108 kB of stack, or about 45 million in 18 kB.) As a guard against faults, the device can repeat the accepted signing attempt, or everything but the handle. That brings [the totals](../../code/shared/mldsa-signer/totals.out) to 37 and 54 million in 15.5 kB, or 18 and 27 million in 60 kB. A shared matrix can sit in flash, so that the device neither expands nor hashes it. The totals are then 13 and 18 million, in 15.5 kB.

Three signatures of our own can do the same job, all sized for 128-bit security. Here they are beside ML-DSA-87, which aims higher, at [NIST category 5](../../conventions.md#lattices). Each line is for one check in the proof, and an emulated device that uses at most 20 kB of working memory and repeats its work against faults.

| Signature | Blocks per check | Proof (kB) | Hash calls to verify | Device cycles (millions) | Device sends (kB) |
|-|-|-|-|-|-|
| ML-DSA-87, standard | 958 | 88 | 1,504 | 37–54 | 7.2, with its key |
| ML-DSA-87, shared | 256 | 77 | 1,301 | 13–18 | 7.2, with its key |
| [Ladder hypertree](ladder-hypertree-signatures.md) | 640 | 78 | 1,350 | [249–295](../../code/signing/ladder-hypertree-signatures/device/run.out) | 38 |
| [Line signature](aes-line-signatures.md) | 174 | 71 | 1,211 | [72](../../code/signing/aes-line-signatures/device/run.out) | 11 |
| [Preimage-proof signature](one-call-device-signatures.md) | 258 | 74 | 1,252 | [61](../../code/signing/one-call-device-signatures/device/cycles.out) | 16 |

Standard ML-DSA-87 costs the most in the proof, about as many bytes and hash calls as two ladder checks. In return it is a standard, and the device works and sends the least. At category 3, an ML-DSA-65 check takes 569 blocks against the ladder's 640, although its proof is still larger, at 82 kB against 78. The ladder needs only hashing, but rests on hash games specific to it. The last two in the table are themselves Fiat–Shamir proofs, so once a circuit verifies them, their random-oracle theorems are only evidence.

### The cost of a link

[Our script](../../code/signing/hidden-stock-signatures/parameters.py) sizes the wrap link with Horner keys, from Lemmas 8 and 9. The field has $f=192$ bits, or 384 at P2. Lines with $d=0$ are in quadratic mode, and lines with $m=576$ stack three keys, for a list adapter with $\sigma=256$. Theorem 3 takes $\log_2L_AL_B$ bits off these figures. The lines for P2 size the link alone, since Lemma 12 gives no side A there.

| Linked value | $n$ | $m$ | $d$ | $\log_2M$ | $-\log_2\delta$ | Restart rate | Tag (bytes) |
|-|-|-|-|-|-|-|-|
| 32 bytes | 256 | 192 | 12 | 14 | 129.2 | $2^{-16}$ | 336 |
| 32 bytes | 256 | 136 | 0 | 8 | 135.0 | 0 | 136 |
| 32 bytes | 256 | 576 | 35 | 13 | 386.4 | $2^{-13}$ | 936 |
| 32 bytes, P2 | 256 | 384 | 24 | 14 | 258.0 | $2^{-28}$ | 672 |
| 2 kB | 16,384 | 192 | 10 | 21 | 131.8 | $2^{-21}$ | 504 |
| 2 kB | 16,384 | 136 | 0 | 14 | 129.6 | 0 | 238 |
| 2 kB | 16,384 | 576 | 31 | 20 | 386.2 | $2^{-29}$ | 1,440 |
| 2 kB, P2 | 16,384 | 384 | 23 | 20 | 256.4 | $2^{-26}$ | 960 |
| ML-DSA-87, shared, case (a) | 29,184 | 192 | 10 | 21 | 131.0 | $2^{-13}$ | 504 |
| ML-DSA-87, shared, case (b) | 65,024 | 192 | 10 | 22 | 129.8 | $2^{-12}$ | 528 |
| ML-DSA-87, standard, case (a) | 358,912 | 139 | 0 | 19 | 128.1 | 0 | 331 |

The last three lines are for the split after Theorem 5. With a $k\times l$ matrix, it links $256(14k+2)$ bits. Case (b) adds $5120l$ for $z$, and standard keys add $5888kl$ for the matrix. Even then the tag stays at a few hundred bytes.

[Our prototype](../../code/signing/hidden-stock-signatures/link) implements the lines with 192 and 576 rows, for 32 bytes and for 2 kB. Side A is the proof of Lemma 12, untuned, and its own statement already proves that the value consists of bits. Side B is the unmodified prover of the BLAKE3 wallet proof, at a round error of $2^{-128.1}$, on a filler statement padded to 703 blocks. [Counts](../../code/signing/hidden-stock-signatures/link.out) and [times](../../code/signing/hidden-stock-signatures/link_times.out) are means of ten runs.

| Value; adapter | Side A (kB) | Side A proves; verifies (ms) | Added to side B: hash calls; products | Tag and $c_B$ (bytes) | The link in all (bytes) |
|-|-|-|-|-|-|
| 32 bytes; no link | 92.1 | 10.7; 1.7 | | | |
| 32 bytes; hash | 92.6 | 11.3; 1.7 | 4; 2 | 368 | 813 |
| 32 bytes; list | 92.9 | 11.9; 1.9 | 8; 6 | 968 | 2,304 |
| 2 kB; no link | 120.0 | 34.5; 7.3 | | | |
| 2 kB; hash | 120.5 | 35.5; 7.8 | 36; 86 | 536 | 981 |
| 2 kB; list | 121.0 | 36.7; 9.3 | 102; 258 | 3,488 | 4,824 |

Side A's bytes vary by a few hundred with its Merkle paths, so we compute the share of the pads, at 445 bytes for each row of 256. Side B's padding absorbs the added calls, so its proof stays at 65.4 kB and about 170 ms. The tag and $c_B$ take at most 1.5 ms to compute.

With the hash adapter, Theorem 3 gives at most 64 bits. With the list adapter, its terms are $\varepsilon_A$, side B's $\kappa+\mathrm{CR}+\mathrm{TD}$ and $Q\cdot2^{256}\delta$, and we compute that their sum reaches 1/2 at $2^{126}$ queries.

Other settings would pay more. If side A would otherwise hold its value as whole field elements, the link must also be charged for committing to the bits. We compute 28.5 kB for a 2 kB value, and 51 kB for case (a) of the shared ML-DSA-87 split. Extending side A's commitment later would take a second Merkle tree, of 29 kB. And a verifier inside a circuit has to compute the weights. At the 336 additions of words that one compression makes, we estimate, with 110 calls to build the tables, 220 calls for each key at 32 bytes, 7,100 at 2 kB and 12,600 for that split, where a whole inline proof takes about 1,500.

So for spend authority, one proof is the better choice in our prototypes. It takes 77 to 90 kB with an ML-DSA-87 check, and the linked pair takes 158 to 190 kB before it checks any signature. For proving before signing, the detached form puts 32 more bytes on chain, but needs only collision resistance to join its proofs, whereas a link made in advance must keep one-time randomness in memory. A link is worth having when side A is much cheaper over $`\mathbb{F}_q`$, or has only a rewinding extractor.

## H. Lean and code

[The Lean files](../../lean/signing/hidden-stock-signatures) check deterministic steps, and model no probabilities or oracles. Their README matches each theorem to this page.

- *Theft.* They prove Lemma 2 and the five steps of Theorem 1, for the four forms and the early-leaf variant. Small ledgers meet the hypotheses in every mode and form. They also admit a theft under each of twelve weakened rules, such as single mode without the test $ak_1=ak_2$, a free epoch $e$, or (C2) without the pin.
- *ML-DSA.* They prove Lemma 3(a) and (b), the existence claim of (c), and (KF) and (KC) for $R$. The verifier is FIPS 204 as stated in [note 000014](../../../000014-standards/), which also proves Lemma 4. This verifier accepts nothing under a key whose matrix expansion never ends, and [agrees with OpenSSL](../../lean/runs/HiddenVectors.out) on 96 strings, more than half of them built to sit at the edge of one test. [A C program](../../code/signing/hidden-stock-signatures/hint_check.c) also checks Lemma 3 on every residue.
- *Links.* They prove the integer steps of Lemma 8, the root count of Lemma 9 and the displayed inequality in the proof of Theorem 3(a).

[The code folder](../../code/signing/hidden-stock-signatures) contains the scripts and the link prototype. The signature circuits implement the relations of Sections A and C in the inline, detached and wrapped forms. They are tested, and their correctness stays a hypothesis of Theorem 2. The surrounding programs are written for measurement, and the theorems' hypotheses do not all hold for them. The signer resamples any signature that lands in $\mathrm{Out}$ and hedges as in Lemma 6, but does none of the Approve checks. The validator accepts the inline and wrapped forms and no others. The detached form uses two circuits, and the wallet builds both of their statements. A validator, by contrast, has to derive the second statement from the first, including $e$. The prover does without the host key of Proposition 2, and $\mathsf{alg}$ uses only 40 bits to label the key's layout. The proof's hash calls identify its shape with 8 bits that do not depend on the product lane. As a result, circuits that differ only in the lane must be given distinct names by hand.

In these circuits, the functions $H$ of Section A are chains of BLAKE3 compressions. By Lemma K of [the registry design's specification](../systems/registry-specification.md), a collision gives one in the compression function, with chaining inputs that are constants or earlier outputs. We assume that this is hard (CR1 there), which does not follow from the collision resistance of plain BLAKE3.

In the notation of Section C, the circuits use the relation $R$ with the sign of $E$ reversed, and check that $v=-E$ lies in $[-q,q)$. The shared-matrix adder circuit encodes hints in a third way. It commits to $w_1$ and to an integer $v\in[-2^{22},2^{22})$ with $v\equiv-16r\pmod q$. Modulo 16, $w_1$ must be $v$ or its *step*, which is $v-1$ for $v\ge 0$ and $v+1$ otherwise. A coordinate counts against $\Omega$ if it takes the step or has $v\notin[-16\gamma,16\gamma)$. This gives a witness of $R$, and hence (KF): take $E=-v$, or the other representative in $(-q,q]$ if the step is taken. As in $R'$, the case $E=-16\gamma$ counts although its hint is 0.

## I. Related work

*Hidden signatures.* Anonymous credentials prove knowledge of a signature, as we do. [Policharla, Westerbaan, Faz-Hernández and Wood](https://eprint.iacr.org/2023/414) do so for a variant of Dilithium adapted to STARKs, and [Feneuil and Rivain](https://eprint.iacr.org/2025/061) design post-quantum signatures that are cheap to verify in a circuit. Two works hide an unmodified ML-DSA signature: [Abou Haidar, Kikuchi, Perez-Kempner and Tiepelt](https://eprint.iacr.org/2026/2472) bind a credential to a device with one, and [Baum and Beckmann](https://eprint.iacr.org/2026/2473) make a blind signature of about 1 MB by proving knowledge of one. For batches under public keys, [Alloul](https://eprint.iacr.org/2026/2739) and [Zhang and Zhang](https://eprint.iacr.org/2026/2936) prove verification with the challenge hash inside, and so does Moraine, in [note 000001](../../../000001-threshold-ml-dsa/ideas/aggregate/proving-mldsa.md), which also surveys these provers. [Frigo and shelat](https://eprint.iacr.org/2024/2010) keep ECDSA exactly as deployed, and [Yuen et al.](https://eprint.iacr.org/2025/855) anonymize a standard signature after secure hardware has made it. [Eagen et al.](https://eprint.iacr.org/2026/251) split a credential into an early proof and a late one that checks a device's signature, joined by a commitment, which is the shape of our detached form. For wallets, [Deegan, Fitzwater, Gur and Nugent](https://eprint.iacr.org/2026/380) derive hierarchies of ML-DSA keys from a seed, and [Zakharov, Kudinov, Balatska and Chopa](https://eprint.iacr.org/2026/1628) weigh the use of one matrix for a whole network.

*Links.* [Campanelli, Fiore and Querol](https://eprint.iacr.org/2019/142) give a framework for composing commit-and-prove systems. [Agrawal, Ganesh and Mohassel](https://eprint.iacr.org/2018/557) compose algebraic and circuit statements, and show one value equal in two groups by committing to its bits in both. In multi-party computation, [Escudero et al.](https://eprint.iacr.org/2020/338) convert between arithmetic and binary shares with random integers whose bits are shared too, an approach that Baum et al. (below) adapt to proofs. Frigo and shelat join a prime field to a binary one by computing the same MAC on both sides. The wrap link's test comes closest to that of [Baum et al.](https://eprint.iacr.org/2021/750), who compare the parities of random subset sums, under masks whose bits are verified. An unverified mask, with an abort unless the response falls in a public window, bridges two moduli in the work of [Chase, Orrù, Perrin and Zaverucha](https://eprint.iacr.org/2022/1593) and of [Orrù, Kadianakis, Maller and Zaverucha](https://eprint.iacr.org/2024/265). [Biasioli et al.](https://eprint.iacr.org/2026/1289) mask a projection by letting it wrap, and commit to the carries.

*Extraction.* Theorems 4 and 5(b) follow the shape of a compiler by [Ganesh et al.](https://eprint.iacr.org/2022/1618), which sets an extractable commitment to the witness beside a proof of consistency. [Rotem and Tessaro](https://eprint.iacr.org/2024/1724) instead make a multi-round protocol straight-line itself, with a variant for quantum attackers.
