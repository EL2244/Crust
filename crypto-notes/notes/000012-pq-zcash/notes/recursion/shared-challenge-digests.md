# Sharing Fiat–Shamir digests under one Merkle root

Hash-based proofs of payments can be [merged with no random oracle in any circuit](merging-cutting-proofs.md), if the verifier derives every Fiat–Shamir challenge itself. For that, each proof leaves a digest of each of its rounds on chain. One merge leaves 421 bytes, and 372 of them are its six digests. Does every proof need digests of its own?

A digest binds the prover to its messages before the challenge is drawn, and a position under a Merkle root does that as well. Suppose that 256 provers have each just finished a round. They send their hashes to someone, whom we call a *clock*, who builds a Merkle tree and hands back the paths. Each prover derives its challenge from the root and its own position. The chain stores one root and 256 one-byte positions in place of 256 digests. The paths are checked inside the next merge, and then thrown away.

Soundness needs no trust in the clock, and its bound loses no factor for the number of positions (Theorem 2). At our parameters, with clocks used only for merges and under [the merging page's](merging-cutting-proofs.md) Assumption P on the constraints of a spend, it still reaches 1/2 at $2^{114}$ work. We estimate that with one clock for all mergers and 910 payments per block, a merge then leaves 57–70 bytes, roots included, which brings a payment from 1.7 kB on chain to 1.4 kB.

The price is that proving becomes interactive. A merger holds no secret, but a wallet does. Copies of one wallet can now get different challenges on the same commitment, and enough of their answers reveal the witness (Proposition 4). A cosigner that is trusted to keep state can make the copies repeat one transcript (Lemma 5). Our proofs are for classical attackers and an ideal oracle.

## 1. The base construction

We call [the construction that we start from](merging-cutting-proofs.md) the *base*. It uses a random oracle $G$, which no circuit calls, and a fixed hash $h$ with $\sigma$ output bits. Let $\mathsf{C}$ be the problem of finding a collision of $h$, and $\mathsf{C}'$ the same for $h$ truncated to $\sigma'$ bits. We assume that they have *work factors* $W$ and $W'$: each collision finder that the analysis builds succeeds with probability at most its expected time divided by the work factor. In the numbers, $h$ is the TurboSHAKE256 of [Bertoni et al.](https://eprint.iacr.org/2023/342), with 64 bytes truncated to 62, and $W=2^{255}$, $W'=2^{247.5}$.

**Proofs.** Wallet proofs and merge proofs, the base's leaves and nodes, come in fixed *types*, each a public-coin interactive oracle proof with $r$ rounds. The first message $\tau_1$ holds the Merkle root of $\ell$ *columns*, and the *ports* $y$, the values that the proof shares with its parent. Let $\tau_i$ be the first $i$ messages, and let the digest $d_i$ be $h(\tau_i)$, truncated. Round $i$ also has a short clear part $`\mathsf{cl}_i`$, and makes the query

```math
q_i=(\text{type},i,\mathsf{lk}_{i-1},d_i,\mathsf{cl}_i),\qquad G(q_i)=(g_i,\mathsf{lk}_i,\rho_i).
```

Here $\rho_i$ is the challenge, and the last one opens at most $t$ columns. The $\mu$-bit *links* $`\mathsf{lk}_i`$ chain the queries in order. They start from a header $`\mathsf{lk}_0`$, which for a wallet proof is its statement $x$. The prover *grinds*, varying a nonce until the $b_i$ bits of $g_i$ are zero, so that each usable challenge costs about $2^{b_i}$ queries.

The pairs $`(d_i,\mathsf{cl}_i)`$ go into a public log, from which the verifier asks every query and tests that $g_i=0$. The rest of the proof is its *body*: $\tau_r$, and the opened columns with their paths. Given the challenges, a procedure Check tests a body with no oracle. A merge proof proves that its children's bodies pass Check, and those bodies are then dropped. An *object* is a log with the bodies of its top proofs, or with a *final proof* that replaces them and ends the merging.

**Hypothesis (L)** says that a wallet proof's witness can be decoded from $v$ columns, even if $e$ of them are wrong. In each round $`i<r`$, what came before fixes a set of *bad* challenges, of density at most $\varepsilon_i$. The last challenge stays inside any fixed set of fewer than $v$ columns with probability at most $\varepsilon_r$. Call a committed column *clean* if some accepted $\rho_r$ opens it. If no earlier challenge is bad, and the accepted $\rho_r$ have density above $\varepsilon_r$, then any $v$ distinct columns, all but $e$ of them clean, decode to a witness. Merge proofs have a hypothesis of their own, (N).

**Extraction.** A program M runs all parties, with $Q$ queries in time $T$, and outputs accepted objects. It may simulate wallet proofs by programming $G$. It must then program only new queries of wallet proofs, in order and with uniform links, and hold a passing body for each programmed $q_1$ that the verifier accepts.

Anyone may *cut* a child out of a merge, leaving a digest. The base's Theorem 1 extracts a witness for each uncut child of a merge, and for each uncut wallet proof that was not simulated. It assumes (L), (N), a condition on the sizes that merges declare, and the work factors. Its error includes the error $\kappa$ of the final proof, and $`1.5\,QT/2^{\mu}`$ for links that repeat or are guessed. The base's Theorems 2 and 3 give a merge proof that meets (N) and can prove its own Check.

The extractor reruns M from the point where $g_i=0$ was drawn. A run *opens* a proof if a passing body is shown at the top or read from its parent's witness. The first $\tau_i$ that a rerun opens is *listed*, and stands for what the prover committed to. An opened proof can then go wrong in three ways. In the event Dev, some $\tau_i$ is not the listed one, which solves $\mathsf{C}'$. In Col, a column differs from the first one seen under the same root, which solves $\mathsf{C}$. In Bad, some $\rho_i$ is bad for the listed messages.

## 2. Shared digests

Anyone can be a clock. It collects $\sigma$-bit posts for one *tick*, builds a tree over them with $h$, and returns the paths. Each prover gets an *address* $(\mathsf{ro},\mathsf{dp},j)$: the root truncated to $\sigma'$ bits, a depth no greater than a cap that the type fixes, and a position $`j<2^{\mathsf{dp}}`$. A string $\tau$ with $\mathsf{dp}$ siblings of $\sigma$ bits *opens* the address if the climb from $z_0=h(\tau)$, steered by the bits of $j$, ends in a hash $`z_{\mathsf{dp}}`$ that truncates to $\mathsf{ro}$. Only the root is truncated.

Now let $d_i$ be an address, written out in full in $q_i$, so that the verifier refuses a depth above the cap or a position out of range. The body gains $r$ paths, and Check tests that each $\tau_i$ opens $d_i$. Nonces sit in $`\mathsf{cl}_i`$, so the prover grinds after it has its address. Any round may use any clock and any tick. An address of depth 0 is the old digest, so a prover can always work alone.

**Lemma 1 (an address binds).** Two different openings of one address solve $\mathsf{C}'$.

*Proof.* Take the highest level $k$ at which the two inputs to $h$ differ. If $k=\mathsf{dp}$, both hashes truncate to $\mathsf{ro}$. Otherwise the inputs one level up agree, and $j$ names the half that holds $z_k$, so the two $z_k$ agree. ∎

One might expect to lose a factor $2^{\mathsf{dp}}$, since a cheat can fill a whole tree and pick the position with the luckiest challenge. But each address that it tries costs a query, just as each digest did.

**Theorem 2 (extraction with shared digests).** Let M also run the clocks, and take $\kappa$ and hypothesis (N) for the new Check. Then the base's Theorems 1–3 hold, with the same bounds evaluated at the new sizes. No factor $2^{\mathrm{cap}}$ enters.

*Proof.* The base's Lemmas 1–4 and 6, and its bounds on Bad and Col, use $d_i$ only as a field of a query. The links order the rounds, whatever the order of the ticks. Just two steps use what $d_i$ means. In Dev, two different values come in bodies that pass Check under one $q_i$. In the proof's last step, two bodies under one $q_1$ show different ports. In both cases the bodies' paths give two openings of one address, and Lemma 1 gives the collision. The base's Theorem 2 reads no digest.

For the base's Theorem 3, the new Check must have one shape at every depth. Lay out as many path steps in each round as the cap allows, one hash call each. Equate $`z_{k-1}`$ with the half of input $k$ that $j$ names, with coefficient 1 if $k\le\mathsf{dp}$ and 0 otherwise. For each $k$ from 0 to the cap, equate the truncated $z_k$ with $\mathsf{ro}$, with coefficient 1 if $k=\mathsf{dp}$ and 0 otherwise. These conditions are of the base's kind (a): affine, of fixed shape, and with coefficients that the verifier knows. ∎

[We evaluate](../../code/recursion/shared-challenge-digests/figures.py) the theorem for merge proofs with a cap of 16, over wallet proofs with a cap of 0. The merge's Check gains six paths, or 96 hash calls. The proof that merges two merges can still check its own kind, in 26 blocks of 64 calls per child against 24 in the base, with 1,646 calls in room for 1,648. Its 180 kB body grows by 8.4–11.5 kB at depths 8–16. The base's other types with one or two slots keep their layouts. Its type with four slots has eight rounds, and room only for eight paths of five steps.

The final proof keeps its error. The new conditions are affine, so Lemma S9 and Theorem S11 of [the base's instance](merging-cutting-proofs-instance.md) apply to them. The errors there do not depend on the number of calls, and the parameter set for 1,792 calls still holds any one top: one with up to two slots now makes at most 1,687, and one with four slots 1,776. So $\kappa$ is the base's, and the final proof over a merge of two merges takes 29.6 kB in place of 28.0. For 4,096 payments and 64 levels, with the types of one or two slots, the bound reaches 1/2 at $Q=T=2^{114.0}$ and $2^{-20}$ at $2^{98.1}$, as in the base (settings 4 and 6 of its Section 6). Both rest on the base's Assumption P, that the relation of a spend has constraints of the form and size that its wallet proof allows.

### A wallet that uses a clock

A clock sees a wallet's posts and chooses its addresses. Could it steer the challenges, and so defeat a proof that hides only from an honest verifier? A secret salt in the first query prevents this. The clock can compute no challenge until the wallet *releases* its proof, by handing it to others, and by then all the addresses are chosen. A clock can also return a wrong path, so the wallet checks its own proof before it releases it.

The base's wallet proofs take their digests from a chain of hashes with the nonces inside (Part 8 of [its instance](merging-cutting-proofs-instance.md)), and at a cap of 0 they keep that format. With a clock, $z_0$ is the chain's untruncated value. Lemma 1 still holds, since two $\tau_i$ with one such value give a collision of $h$. The nonces move to the clear parts, beside the salt, and together they [take](../../code/recursion/shared-challenge-digests/figures.py) about 76 bytes on chain for a payment's three proofs. Their twelve paths fit the 23 blocks per slot of the merge of two payments only up to a cap of 1. A cap of 16 takes 26 blocks. That merge then makes 1,642 calls in its parent's room for 1,648, and the bound stays at $2^{114.0}$.

**Proposition 3 (simulated wallet proofs).** Let $`\mathsf{cl}_1`$ always hold a fresh 128-bit salt, which is in no $\tau_i$. Let the prover query $G$ on only one address per round, chosen independently of its secrets. Let it try its nonces in order, and let the time of each of its messages depend only on public values, the clock's replies and the nonces so far. Let it release its proof only if the body passes Check, paths included, and stall otherwise. Assume, of the wallet proof and $h$, that its transcript (the base's body, the clear parts with their nonces, and uniform challenges) can be simulated from $(x,y)$ within $\eta$, against time about $T$.

The simulator gets $(x,y)$ at the first post, draws a transcript and posts its hashes, at the times that its nonces dictate. It too releases only a passing body. At that point it programs all the $q_i$, those with failed nonces too, and M stops if one was already asked. This M obeys the rules of Section 1. Take $S$ sessions with fresh randomness, at most $m$ of them on any one statement $x$. They are simulated within

```math
S\eta+\frac{mQ}{2^{128}}+\frac{1.5\,QT}{2^{\mu}}.
```

*Proof.* Give the real prover fresh answers, and program them at its release, or at the end of the run if it stalls. Until then its salt and links are independent of the attacker's view, so nothing changes unless a query guesses one. A first query names one $x$ and one salt. So it tests the salts of at most $m$ sessions, even if the clock gives them all the same address, and $Q$ counts the programmed queries too. A later query names one link, and fewer than $Q$ are secret, which the last term covers. The posts, their times, the body and whether it passes are now functions of the clock's replies and one transcript with uniform challenges, which we replace by a simulated one. ∎

We replace one session at a time, so $\eta$ must hold for statements and witnesses that are chosen during the run, and $T$ includes the other sessions' provers. With $\mu=256$ and $Q=T=2^{114}$, the last two terms are $m2^{-14}$ and $2^{-27.4}$. For the base's spend proof, the argument of Theorem F2 of [batching across provers](cross-prover-batching.md) gives $\eta\le\ell\delta$ with $\ell=2^{16}$. Here $\delta$ is the advantage against $h$ as a PRF keyed by a leaf's 32-byte salt, an assumption that soundness does not need. Randomness expanded from a seed adds a PRF term for each session. Since the simulator gets $(x,y)$ at the first post, the proposition does not claim to hide them from the clock, even in a session that stalls.

## 3. Clones

A wallet that proves alone can derive its randomness from its seed and all its inputs. Copies of it, or *clones*, then make the same proof, which is harmless. But an address arrives only after the wallet has committed. Copies that get different addresses answer different challenges on the same columns, and so do the extractor's rewinding for it. This is a reset attack on our construction, in the sense of [Canetti, Goldreich, Goldwasser and Micali](https://eprint.iacr.org/1999/022). Threshold signers that fix a nonce before the challenge meet the same attack ([note 000001](../../../000001-threshold-ml-dsa/ideas/across/state.md)).

**Proposition 4 (clones reveal the witness).** Let $v$ copies of the prover of a perfectly complete wallet proof that meets (L) share $x$, $\tau_1$ and the columns. Let each pair get different addresses in some round, chosen without $G$, and let all release their proofs. Then their bodies decode to a witness, except with probability

```math
v\varepsilon_r+\sum_{i<r}\varepsilon_i+\frac{1.5\,QT}{2^{\mu}}.
```

*Proof.* The links carry each difference forward, so the last queries all differ and the $\rho_r$ are independent. By completeness, every opened column is clean for the first copy. Until there are $v$ columns, each body adds a new one, except with probability $\varepsilon_r$. If no challenge of the first copy is bad, (L) applies. ∎

The base's wallet proofs are complete only on *valid* challenges, and a prover treats an invalid one as a failed nonce. Its challenges are then uniform among the valid ones. So if these have density at least $`\beta>\varepsilon_r`$ in every round, and the validity of the last challenge does not depend on what came before it, the same proof holds with each $\varepsilon_i$ divided by $\beta$. The spend proof meets this with $`\beta>0.9`$, and the first term is about $2^{-90}$.

Fewer than $v$ copies can suffice. We counted one new column per body, and $v=866$ for the base's spend proof. But that proof holds its witness in polynomials of degree below 512, and each body opens them at 16 points. So about 33 copies give the whole witness by interpolation, and two can already leak part of it. The spend proof is the row proof of [batching across provers](cross-prover-batching.md). In [a test on that proof](../../code/recursion/cross-prover-batching/row/reuse.c), with a Merkle path as the witness, two bodies from the same randomness whose challenges part before the last round reveal the direction of the path at every level.

Nor need the clock be malicious. A wallet with seed-derived randomness that releases a proof and then retries is its own clone, and an honest clock gives it new addresses. Mixing in fresh bits that are never stored makes retries and copies from disk into separate sessions. That leaves *live* clones, copied from a running prover along with its fresh bits.

Against these, someone outside the wallet can keep the state. The wallet settles its ticks and its position before it commits, and derives its randomness from that schedule. It then accepts a root only if its *cosigners* have *echoed* it, by signing it as the root of that tick.

**Lemma 5 (cosigned ticks).** Let the prover follow these rules.

1. Its randomness and salt come from a PRF whose key is outside the witness. The PRF's input is the software build, the type, the prover's input, any fresh bits, and a mode.
2. The mode is either "alone" (depth 0), or the cosigners' keys, which are fixed in the build, with a start, a stride and a position $j$, given before the first post.
3. With cosigners, round $i$ uses position $j$ of the tick numbered $\text{start}+i\cdot\text{stride}$, or the session ends. All cosigners must echo $(\text{number},\mathsf{ro},\mathsf{dp})$.
4. Each nonce is the least that works, and the prover releases only a body that passes Check.

Let echoes be unforgeable, and let one cosigner never echo two values for one number, however much later it is asked. Then copies with equal PRF inputs send prefixes of one string, barring a solution of $\mathsf{C}'$. With the PRF taken as ideal, other copies have independent randomness.

*Proof.* Copies with equal inputs have equal $\tau_1$. The honest echo gives them equal $d_i$, so by induction they have equal $q_i$, $\rho_i$ and $`\tau_{i+1}`$. Released paths pass Check, so they agree by Lemma 1. ∎

Concretely, the first claim costs $T/W'$ and the advantage of forging an echo under any honest cosigner's key. The second costs the PRF's advantage once for each wallet's key. That key must be independent of the witness, so if a seed gives both, their derivation is one more PRF step. Any one cosigner can stop every cosigned proof by staying silent.

The duty not to be cloned has moved to the cosigner, which can keep a counter and erase its old keys. A proof costs $r+1$ round trips, and starts again if it misses a tick. Each cosigner serves one clock. A stateful hash-based signature suits the echo. In the LMS of [RFC 8554](https://www.rfc-editor.org/rfc/rfc8554), with $w=8$ and a tree of height 25, it takes 1.9 kB, and one key signs a tick per second for a year.

So clocks do not suit [stateless wallets](../../10-wallets.md), whose files are only a cache and may be lost or copied. Their live clones leak unless a cosigner is trusted. The log shows which wallets use a clock, and at which ticks, and the clock sees their network addresses unless they hide them. With such wallets, only mergers gain.

## 4. Savings and related work

At 910 payments per block, with no memos, a payment in the base takes [1,720 bytes](../../code/recursion/oracle-free-merging/tests/bench.out) on chain. Of these, in rounded shares, 525 are for the transaction, 421 for its merge, 31 for the final proof and 744 for three four-round wallet proofs: one for the spend and two for signers' keys.

For [an estimate](../../code/recursion/shared-challenge-digests/figures.py), let only the mergers use a clock, of depth 8, that ticks once per second. The log stores each root once, and refers to it by its tick. A merge's six addresses then take 3 bytes if it keeps one position for consecutive ticks, and we allow 11 otherwise, so that the merge takes 52–60 in all. The roots, each with a byte for its depth, add about 5 bytes per payment if the chain keeps one table of them. Each level of merging takes six ticks, unless one merger makes the whole level. So a block with its own table needs the roots of its 75 ticks and of 60 more for ten levels, which is 9.3 bytes per payment, and we allow 10. Each further clock adds roots of its own.

With the transaction, the wallet proofs and 33 bytes for the longer final proof, a payment comes to 1,359–1,372 bytes. [With no interaction](merging-cutting-proofs.md#the-prototype), merging in fours takes 1,495. [We estimate](../../conventions.md#tachyons-sizes) 775 for [Tachyon](../../01-tachyon.md), a proposed protocol for Zcash. It needs no clock and spends notes (coins) of any age, where the base's expire in days.

The roots do not shrink with the load. In a block of 75 payments, with seven levels, they take 63–98 bytes per payment. A payment then comes to 1,778–1,821 bytes, against 2,079 in the base and 1,863 for merging in fours. The clock costs time and work too. Ten levels of six ticks wait at least a minute, where a merge in the base takes 52 ms, and the merge of two merges commits to 8% more rows.

Schnorr signatures have a close analogue of a shared digest. In the DahLIAS aggregate signature of [Nick, Ruffing and Seurin](https://eprint.iacr.org/2025/692), the signers share one nonce and each derives its own challenge from it (their equation 3). [Christ, Choi and Bonneau](https://eprint.iacr.org/2023/1554) draw a randomness beacon from an accumulator, such as a Merkle root, over many parties' posts. The most similar earlier beacon, by their account, is HeadStart, by Lee et al. (NDSS 2022), which also uses Merkle trees. In the beacon of Christ, Choi and Bonneau, a delay function keeps the coordinator from steering the output, as the wallet's secret salt does for our clock (Proposition 3).

Our cosigner keeps state for a machine that may be rolled back, as a ledger does for [Kaptchuk, Miers and Green](https://eprint.iacr.org/2017/201), and the Nimble service for [Angel et al.](https://eprint.iacr.org/2023/761) Kaptchuk, Miers and Green also derive the machine's randomness by a PRF, bound to its input and to the ledger, much as rule 1 of Lemma 5 binds ours to the input and the schedule. Angel et al. name A2M, by Chun, Maniatis, Shenker and Kubiatowicz (SOSP 2007), and TrInc, by Levin, Douceur, Lorch and Moscibroda (NSDI 2009), as earlier trusted primitives that keep a node from sending conflicting messages. Our cosigner does that for the clock.

We leave open hiding in the presence of clones, privacy of the whole ledger, and security against quantum attackers. A real clock would also need a defense against floods of posts, and a way to be paid.
