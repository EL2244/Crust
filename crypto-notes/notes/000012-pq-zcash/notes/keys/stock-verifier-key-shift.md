# Unlinkable keys that the standard ML-DSA verifier accepts

In [Tachyon](../../01-tachyon.md), each *action* (a spend or an output) carries a 32-byte key $rk$ and a 64-byte signature under it. For a spend, $rk$ is the owner's curve key with a uniform shift added. The result is uniform, so it [tells no later reader](../../goals.md#r19) whose it is, and [spends look like outputs](../../goals.md#r14). The shift also divides the work. A small *device* holds the seed and signs what the user approves. An untrusted computer, the *host*, fixes $rk$ and [makes the proof](../../goals.md#r4) that ties it to the note (the coin) being spent. The two can [work in either order](../../goals.md#r6).

Can a lattice signature do the same, with the ML-DSA verifier of FIPS 204 left exactly as it is? It can. On the parameters of ML-DSA-87, there is a shift wide enough to hide the key statistically, and short enough that forgery still reduces to the problems behind ML-DSA. The price is 7.2 kB per action against Tachyon's 96 bytes, a modified signer, one matrix shared by all keys, and only one signature under each shifted key.

## The idea

An ML-DSA public key is a rounding of $t=As_1+s_2$, where $A$ is a matrix of polynomials and the secrets $s_1,s_2$ are short. The signer draws a *mask* $y$ from a box, hashes the message with the high bits of $Ay$ to get a challenge $c$, and answers $z=y+cs_1$. If this *trial* could say something about the secret, the signer throws it away and runs another; this is Fiat–Shamir with aborts. The verifier checks that $z$ lies in its box, recovers the high bits of $Ay$ from $Az-ct$, and recomputes the challenge. A few *hint* bits in the signature make up for the rounding of $t$.

The verifier's equation is linear. For any vector $r$,

```math
A(z+cr)-c(t+Ar)=Az-ct.
```

We exploit this by having all keys share a common matrix $A$ and letting the host know $t$. The host samples a *shift* $r$ and publishes the rounded value of $t+Ar$ as the *shifted key* $rk$. The device signs with the secret it holds. In the hash, it places the digest of $rk$ where ML-DSA would place that of the public key. From the device's *reply* $(c,z)$ the host computes $z'=z+cr$ together with the hints, and the result is a signature that ML-DSA's verifier accepts under $rk$. At no point does the device need $r$, and the seed is all it stores. This succeeds because ML-DSA verification looks at one norm, one count and one hash equation, and is blind to how the key or the mask was sampled. Note 000001 [depends on this freedom too](../../../000001-threshold-ml-dsa/ideas/ground/mldsa.md).

The host's *spend proof* shows in zero knowledge that $rk$ comes from the spent note's key by a shift within range. Since $rk$ commits to no note, each action also carries a 32-byte hash tag that binds it to its note (Proposition 8).

Two requirements pull the size of $r$ in opposite directions.

**The shift must be short.** We draw its coefficients from $[-3456,3455]$. A challenge has 60 coefficients $\pm 1$ and the rest zero, so the coefficients of $cr$ are at most 207,360 in size. The verifier's box reaches almost to $2^{19}$. The device therefore draws its masks from half the usual range, up to $2^{18}=262{,}144$, and leaves the other half for $cr$.

A forger can use the whole box, so undoing the shift leaves a vector $z'-cr$ with coefficients as large as 731,527. The security argument for ML-DSA-87 already assumes that solutions with coefficients up to $\zeta=769{,}537$ are hard to find. It needs that much for the part of the solution that absorbs rounding and hints. We spend the same allowance on the shift.

**The shift must be wide.** The map from $r$ to $rk$ acts as a hash with the random key $A$, and its output can be uniform only if enough entropy goes in. The shift has 1,792 coefficients and 22,856 bits of entropy. The shifted key has 2,048 coefficients of just under ten bits, or 20,474 bits in all. That leaves 2,382 bits to spare.

The signature uses some of them. Add a secret $`r\in\{0,1,2\}`$ to a uniform $`z\in\{0,\ldots,9\}`$. A sum of 5 says nothing about $r$, but a sum of 0 gives it away. In the same way $z'$ says something about $r$ wherever it lands near the edge of its range, and the hints say something about the bits that rounding dropped. Our bound charges about 950 bits for one signature. What remains is enough for $rk$ and its signature to have almost the same distribution, whichever key made them.

The proof is much longer than this count, because ML-DSA's ring is not a field. It splits into 256 copies of a field with fewer than $2^{23}$ elements, and Sections E and F show that the shift still hides the key there.

## The result

The theorem covers quantum attackers, in the random-oracle model. An *attempt* is one shifted key with the one request that the host sends to the device for it. A little over 1% of shifted signatures fail a final public test, which among other things limits the number of hints. The host then *redraws*: it starts a new attempt, with a new $rk$, proof and request.

**Main theorem.** Take the scheme of Section G on the parameters of ML-DSA-87, with the standard verifier, masks up to $2^{18}$, shifts in $[-3456,3455]$, and $N$ keys derived from uniform 256-bit seeds.

1. *Unforgeability.* Let a malicious host choose its shifts, reset devices and see the outcome of every trial. Let it use at most $q_s$ keys and requests per seed, and let $Q\le 2^{256}$ bound the quantum queries, honest hashing included. Let it hand over the witness of its spend proof along with its forgery. Then the probability that it signs an unapproved message for an uncorrupted key is at most

   ```math
   \varepsilon_{\mathrm{cr}}+17Q^2N(2^{-256}+9q_s2^{-512})+2N(\varepsilon_{\mathrm{LWE}}+\varepsilon_{\mathrm{ST}}(\zeta)+2^{-1000}),\qquad\zeta=769{,}537.
   ```

   If seeds can be corrupted only before the game, the last term becomes $`8(2N\varepsilon_{\mathrm{LWE}}+\varepsilon_{\mathrm{ST}}(\zeta)+2^{-1000})`$. Strong unforgeability adds the advantage against Module-SIS.

2. *Unlinkability.* Let $`N<2^{64}`$. Let each host use fresh randomness, talk to its device over a secret channel, and obtain one reply per $rk$. Let the adversary hold all seeds and have unlimited computation, with at most $q_F$ quantum queries, honest ones included, to the hashes that derive randomness. For all but a fraction $2^{-20}$ of matrices, its advantage in telling owners apart, or spends from outputs, over $q_c\le q_F$ attempts is at most

   ```math
   2^{-140}q_c+13q_F\sqrt{q_c}\,2^{-256}.
   ```

   The constant $2^{-140}$ is a numerical evaluation, in double precision, of an explicit bound.

Here $`\varepsilon_{\mathrm{cr}}`$ is the probability of a hash collision. The advantages $`\varepsilon_{\mathrm{LWE}}`$ and $`\varepsilon_{\mathrm{ST}}`$ are against Module-LWE and SelfTargetMSIS at the [standard parameters](../../conventions.md#lattices) of ML-DSA-87; SelfTargetMSIS is, roughly, forging under a uniform public key without having seen a signature. So item 1 reduces to the same problems as ML-DSA does, though not to ML-DSA itself. FIPS 204 makes a challenge in two layers, by hashing and then sampling from the digest, and we assume SelfTargetMSIS for that two-layer hash. Lemma 14 derives this from the usual form with a single oracle for classical queries, and [note 000007](../../../000007-verified-ml-dsa/README.md#the-hash-assumptions) does so for quantum ones, at a small factor. A real forger does not hand over its witness, so we also assume a straight-line extractor for the spend proof, whose error adds to the bound.

Item 1 becomes vacuous near $Q=2^{85}$, through $`\varepsilon_{\mathrm{cr}}`$, since that is the cost of [generic quantum collision search](../quantum-proofs/quantum-oracle-kit.md) on 256-bit digests. The term for guessing a seed does so only at $Q=2^{111}$, for $2^{30}$ keys. The number of signatures hardly matters: at $q_s=2^{64}$, the term in $q_s$ is below $2^{-188}$ times the seed term. Section G gives the linear terms for classical queries, after Lemma 13.

The extractor's error, which item 1 leaves out, gives out sooner. Section H runs our circuit in [the BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md), at round error $2^{-132}$. For proofs that are not merged, the bound of Theorem 2 there then [reaches 1](../../code/keys/stock-verifier-key-shift/bounds/costs.py) at $2^{64.3}$ quantum queries.

Most of the proof is generic. In any scheme that meets the conditions of Section A, forgery reduces to the pseudorandomness of keys and a self-target problem (Theorems 1 to 3). With one more condition, linking is bounded by three statistical distances from distributions that involve no key (Theorem 4). Theorem 5 bounds those distances for schemes built from boxes over a fully split ring, and Theorem 6 assembles the main theorem. These theorems are argued on paper. The arithmetic under them (rounding, extraction and rejection) is proved in Lean, and Section H describes those proofs and an implementation whose signatures pass two unmodified ML-DSA verifiers.

## What it costs

| | On the parameters of ML-DSA-87 |
| --- | --- |
| Bytes per action | 2,560 for $rk$, 4,627 for the signature and 32 for the tag, which is 75 times Tachyon's 96 |
| Sent by the device | A reply of 4,320 bytes, and 5.9 kB once to give a host $t$ |
| Device's work | About six trials; 13.3 million cycles and 10 kB of RAM on an emulated Cortex-M4 |
| Host's work, apart from proving | About 1.7 ms |
| Added to the spend proof's circuit | The room of 525 hash calls, and three more for the tag |

Section H has the details. The circuit is 84% of the size of one that [verifies a whole ML-DSA-87 signature inside the proof](../signing/hidden-stock-signatures.md), with a shared matrix and arithmetic built from adders, and 97% when both use a dedicated argument for the ring arithmetic. That route publishes at most a digest. So the shift saves little proving. What its bytes buy is that the host can prove before the device signs, and that the signature is checked outside the circuit.

The parameters of ML-DSA-65 would take 1,920 + 3,309 + 32 bytes, also under the standard verifier. There our bound on linking is only $2^{-85}$ per attempt, for $2^{30}$ keys, short of our target of $2^{-128}$. That target belongs to [profile P1](../../conventions.md#security-bounds), which has 256-bit digests and seeds. Neither parameter set reaches the $2^{-256}$ of profile P2, which has 384-bit ones.

## Where it stops

Privacy is proved for one signature under each $rk$, and only conjectured for two (Section H). So if the *sighash*, the digest of the transaction that is signed, changes after signing, the host needs new keys and new proofs. Unforgeability has no such limit.

Item 2 covers the shifted key, the signature and the tag. It says nothing of the rest of a transaction, which a holder of the seed can recognize in other ways. Requests and replies do link $rk$ to its owner, so they must stay secret. The argument for item 2 also takes the challenge hash to be ideal on its whole table, which is more than is known of SHAKE256 (Section H).

Item 2 also needs the host's fresh randomness. A host may instead derive its randomness, so as to [rebuild everything from the seed and the chain](../../goals.md#r39). Funds stay safe, and Proposition 7 gives privacy for transactions that one host prepares. With no fresh randomness at all, though, holders of the seed and former hosts of a key can link its actions. Jointly prepared transactions, and rebuilding the key of the secret channel, are open.

We have no test that the network's one matrix lies outside the exceptional fraction. The theorems do not cover threshold signing, faults or timing, nor a batch proof that would strip the signatures from a block.

## Other shifts

Rerandomized spend-authorization keys come from Zcash's Sapling and Orchard protocols. [Fleischhacker et al.](https://eprint.iacr.org/2015/395) define signatures with rerandomizable keys, and pair such a key with a zero-knowledge proof of its origin. [Derler and Slamanig](https://eprint.iacr.org/2016/792) study adapting a finished signature to a related key, much as our host shifts the device's reply, and [Celi et al.](https://eprint.iacr.org/2023/1524) survey the area.

Earlier lattice versions use a *narrow* shift, with $r$ about as small as the secret, which hides the key computationally. The wide shift is what lets us match the curve's statistical hiding. Two of those works are closest to ours. [Zakharov, Kudinov, Balatska and Chopa](https://eprint.iacr.org/2026/1628) give a narrow shift that the standard ML-DSA-65 verifier accepts, at 5.3 kB for key and signature. They build on [Seck and Roux-Langlois](https://doi.org/10.62056/ak5wom2hd), whose two schemes have verifiers of their own and take 5.4 to 8.3 kB, depending on the scheme and its parameters. [Connell et al.](https://eprint.iacr.org/2026/453) rerandomize ML-DSA keys for Signal's private groups, and likewise undo the shift in a forgery by subtracting $cr$.

Narrow shifts have served deterministic wallets ([Alkeilani Alkadri et al.](https://eprint.iacr.org/2020/1149); [Deegan, Fitzwater, Gur and Nugent](https://eprint.iacr.org/2026/380)), key blinding for anonymity networks ([Eaton, Stebila and Stracovsky](https://eprint.iacr.org/2021/963)), remote key generation ([Frymann, Gardham and Manulis](https://eprint.iacr.org/2023/419)), stealth signatures ([Pu, Thyagarajan, Döttling and Hanzlik](https://eprint.iacr.org/2023/1148)) and pseudonymous certificates ([Eaton, Lamontagne and Matsakis](https://eprint.iacr.org/2024/946)). [Pellet-Mary and Seck](https://eprint.iacr.org/2026/895) work out how ML-DSA's rounding behaves under addition, and use that to rerandomize keys.

Note 000001 uses the same identity and the same room under $\zeta$, on ML-DSA-65. With a narrow public shift it sketches [child keys, commitments in a key and adaptor signatures](../../../000001-threshold-ml-dsa/ideas/across/derived-keys.md), and the rules under which a group can sign for them. Those children are linkable. With a wide shift, inside a proof, it makes [one self-target instance serve many keys](../../../000001-threshold-ml-dsa/proofs/many-keys.md). No signature is shifted there, so nothing uses up the shift's entropy.

With a new verifier, and lattices about as strong as ML-DSA-65's, a wide shift can cost less than half of our 7.2 kB. An action takes 3,280 bytes with [Gaussian masks](shift-after-sign-signature.md), and 2,881 with [list rejection](list-rejection-signature.md) as well.

## A. The generic scheme

We now keep only what the idea used: a linear map, a signer that runs trials, and a verifier that checks one linear equation. Section G fills in the details for ML-DSA. Throughout, TV is total variation distance, $\Vert\cdot\Vert_1$ is the $\ell_1$ norm of a signed measure, $|\alpha|$ is the total mass of a measure $\alpha$, $[E]$ is the indicator of $E$, and avg is a uniform average. Letters introduced inside a lemma or proof are local to it.

Let $R$ be a commutative ring, and $X,Y$ be $R$-modules with $Y$ finite. All keys share an $R$-linear map $f:X\to Y$, drawn from a public distribution. A secret $s$ follows a distribution $\mathcal{S}$ on $X$ with support $`\mathcal{S}_0`$, and its public key is $t=f(s)$. For ML-DSA, $f(x_1,x_2)=Ax_1+x_2$, and the second half of the generic shift $r\in X$ accounts for the bits that rounding drops.

Let $\mathcal{M}$, $W$ and $\tilde{\mathcal{C}}$ be finite sets. They hold message digests $\mu$, commitments $w$ (the high bits of $Ay$) and challenge digests $\tilde{c}$. An injective map $\mathrm{rep}:W\to Y$ reads a commitment as an element of $Y$. The random oracle $H:\mathcal{M}\times W\to\tilde{\mathcal{C}}$ takes a pair $(\mu,w)$, which we call a *point*. The map $\mathrm{ch}:\tilde{\mathcal{C}}\to\mathcal{C}\subset R$ turns its output into a challenge, and we always write $c=\mathrm{ch}(\tilde{c})$. It is either fixed or a second oracle that is never programmed.

Three more hashes, $`H_{ak}`$, $`H_{tr}`$ and $`H_{\mu}`$ (into $\mathcal{M}$), need only resist collisions. We write $`\varepsilon_{\mathrm{cr}}`$ for the probability that a run of the game yields a collision in one of them.

### The parties

**Trial.** A *signer version* $ver$ fixes two functions, com and resp. On randomness $y$, a trial under $s$ on $\mu$ computes

```math
w=\mathrm{com}(y),\qquad\tilde{c}=H(\mu,w),\qquad(o,z)=\mathrm{resp}(s,y,\tilde{c}).
```

The *outcome* $`o\in\{0,\ldots,m\}`$ is 0 for success and otherwise gives the reason for rejection, and $z=\bot$ unless $o=0$. The trial returns $(o,\tilde{c},z)$, and its point is $(\mu,w)$.

**Device.** The device holds a seed and nothing else. A key is named by $(\mathrm{seed},pid,id)$, where $pid$ names $f$ and every parameter. The secret is derived from this triple. The device exports $t$ once, and notes name their owner by $`ak=H_{ak}(t)`$.

On a request $\mathrm{Sign}(id,ver,\mathrm{salt},tr,\mathsf{m})$, the device asks the owner to approve $\mathsf{m}$ and puts $`\mu=H_{\mu}(tr,\mathsf{m})`$. It runs trials $j=0,1,\ldots$, deriving the randomness of each from the key's triple and $(ver,\mathrm{salt},\mu,j)$. It replies with the $(\tilde{c},z)$ of the first trial with outcome 0, or with $\bot$ after $L$ trials. It does not check $tr$.

**Host.** The procedure $\mathrm{Rand}(t)$ makes independent *tries* at a shift until one passes or a fixed cap is hit, and outputs $(r,rk)$. (For ML-DSA, a try passes if no coefficient of $t+Ar$ falls near zero or near a boundary of the rounding.) The host sends one request, with $`tr=H_{tr}(rk)`$ and a fresh salt. The procedure Shift then computes the signature $\Sigma$ from $(t,r,rk,\tilde{c},z)$, without calling $H$. Last, a public test $\mathrm{Acc}(rk,\Sigma)$ decides whether to publish $\Sigma$, or to drop $rk$ and start a new attempt with a new $r$. An output action runs the same code under a fresh throwaway key.

**Spend proof.** Fix a map lift from shifted keys into $Y$, and a set $P\subset X$ of permitted shifts. The relation $\mathrm{Rel}(t,rk;r)$ holds if $\mathrm{lift}(rk)=t+f(r)$ and $r\in P$. The spend proof shows Rel, and that $`H_{ak}(t)`$ is the $ak$ of the spent note.

### Six conditions

The first three conditions concern the signer. Its derived randomness must be as good as true randomness, a trial must be simulatable from the public key even when it is rejected, and its commitments must be hard to guess.

- **G0 (randomness).** Take a set of seeds that are never revealed. In the *ideal* game their keys are independent draws from $\mathcal{S}$, and distinct tuples $(\mathrm{key},ver,\mathrm{salt},\mu,j)$ get independent true randomness; a repeated tuple is answered from a cache. For every event $E$ computed in the game, $`\Pr[E]\le\kappa_0\Pr[E\text{ ideal}]+\varepsilon_{\mathrm{coin}}`$. We write $`\varepsilon_{\mathrm{coin}}^1`$ for one seed and $`\varepsilon_{\mathrm{coin}}^{\mathrm{all}}`$ for all honest seeds.
- **G1 (simulation).** Each signer version has an efficient simulator $\mathrm{Sim}(t,\tilde{c})$, defined for all $t\in Y$, and a function pt. For all $f$, $`s\in\mathcal{S}_0`$, $\tilde{c}$ and $(o,z)$, we have $\Pr_y[\mathrm{resp}(s,y,\tilde{c})=(o,z)]\le(1-\delta)^{-1}\Pr[\mathrm{Sim}(f(s),\tilde{c})=(o,z)]$. At outcome 0, pt recovers the commitment: $\mathrm{com}(y)=\mathrm{pt}(t,\tilde{c},z)$.
- **G2 (spread).** For every signer version, $\sum_w\Pr_y[\mathrm{com}(y)=w]^2\le\chi(f)$, and $\mathrm{E}\chi\le\bar{\chi}$. So no commitment has probability above $p=\sqrt{\chi}$.

A pseudorandom function gives G0 with $\kappa_0=1$, and Lemma 13 gives it with $\kappa_0=2$ and an error quadratic in the number of queries. Rejection from a box meets G1 exactly, with $\delta=0$ (Lemma 11), which is why the scheme needs no budget of signatures. Gaussian rejection meets it with $\delta>0$ and pays a factor $(1-\delta)^{-1}$ per trial. So does flooding without aborts, against a simulator slightly wider than the mask. But there $\delta$ falls only in inverse proportion to the mask's width, and Lemma 1 allows only about $1/\delta$ signatures.

The other three concern the verifier Ver. It accepts vectors from a set $V$; undoing a permitted shift must land in a set $\Gamma'$ of vectors that are still short; and honest shifts must work.

- **G3 (verifier).** From $(rk,\Sigma)$ one computes a triple $(\tilde{c},w,x')$. If $\mathrm{Ver}(rk,\mathsf{m},\Sigma)=1$, then $x'\in V$, $`f(x')-c\,\mathrm{lift}(rk)=\mathrm{rep}(w)`$ and $`\tilde{c}=H(H_{\mu}(H_{tr}(rk),\mathsf{m}),w)`$, and $(rk,\tilde{c},w,x')$ determines the bytes of $\Sigma$.
- **G4 (soundness gap).** $V-cP\subset\Gamma'$ for all $c\in\mathcal{C}$.
- **G5 (completeness gap).** Rand outputs pairs in Rel. For every table $H$, if an honest attempt passes Acc, then $\Sigma$ verifies and its $(\tilde{c},w)$ are those of the device's trial.

### Assumptions

These are the usual three problems behind Fiat–Shamir lattice signatures, which for ML-DSA are Module-LWE, SelfTargetMSIS and Module-SIS. Let $t^{\circ}$ be uniform in $Y$.

- $`\varepsilon_{\mathrm{key}}`$ is the advantage in telling $(f,f(s))$ from $(f,t^{\circ})$.
- $`\varepsilon_{\mathrm{ST}}(\Gamma)`$ is the probability of solving the *self-target problem*: given $(f,t^{\circ})$ and the oracles $H$ and ch, find $(\mu,w,x)$ with $x\in\Gamma$ and $`f(x)-\mathrm{ch}(H(\mu,w))\,t^{\circ}=\mathrm{rep}(w)`$.
- $`\varepsilon_{\mathrm{ker}}`$ is the probability of finding $0\ne x\in V-V$ with $f(x)=0$.

Each refers to a reduction that runs the adversary once, runs all trials, runs the extractor if the forger keeps its witness, and may use a random oracle of its own.

So against quantum queries the assumptions are taken relative to such an oracle. Without one, the reduction simulates each oracle that its own challenger does not supply by a $2Q$-wise independent function, at [about $4Q^2$ multiplications](../quantum-proofs/quantum-oracle-kit.md#k6-reductions) in a field that holds the oracle's inputs. The reductions for $`\varepsilon_{\mathrm{key}}`$ and $`\varepsilon_{\mathrm{ST}}`$ also test every query to $H$ against the points that they have programmed. This is a lookup if the table sits in memory that can be read in superposition, and otherwise a pass over the whole table. Against classical queries, lazy sampling and a sorted table keep both costs nearly linear in $Q$. Section H shows what these costs do to the bound.

## B. The games

### Forgery

A host can do more to a device than ask for signatures. It can reset it, restore it or clone it, and it may see how each trial ended. We cover all of this at once by letting the adversary run any single trial that it likes. A trial is a function of the seed and its arguments, so clones, restores, resets and a stuck generator give nothing more. If the device has entropy of its own, we count that as part of $ver$.

**Trial game** $\mathrm{T}(\Gamma')$. There are $N$ keys under $f$, with distinct names, though seeds may repeat. The adversary gets $f$, all $t_i$, and quantum access to all oracles. It has classical access to single trials, with every argument $(i,ver,\mathrm{salt},\mu,j)$ of its choice. It may corrupt seeds, either *adaptively* or *statically*, that is, before the game. Keys under another $pid$ may exist, and are run honestly. The adversary wins with $(i,\mu,w,x)$ if the seed of key $i$ is uncorrupted,

```math
x\in\Gamma',\qquad f(x)-\mathrm{ch}(H(\mu,w))\,t_i=\mathrm{rep}(w),
```

and $(\mu,w)$ is not the point of a trial of key $i$ with outcome 0. We let $R_1$ bound the trials per key, $R_0$ all trials, and $Q\ge R_0$ all oracle queries, honest ones included.

Three kinds of forgery reduce to this game. The first is theft, [a spend without approval](../../goals.md#r3). The other two are forms of strong unforgeability, against the host and against everyone else.

**Host forgery.** The setting is the same, but trials are reached only through Sign, which reveals all outcomes. The adversary outputs $`(i,rk^{*},\mathsf{m}^{*},\Sigma^{*},t^{*},r^{*})`$. It wins if the seed of key $i$ is uncorrupted, Ver accepts, $`\mathrm{Rel}(t^{*},rk^{*};r^{*})`$ holds, $`H_{ak}(t^{*})=ak_i`$, and $`\mathsf{m}^{*}`$ was never approved for key $i$.

The pair $`(t^{*},r^{*})`$ is the witness that the assumed extractor would recover from a spend proof. In a ledger, $\mathsf{m}$ names the sighash and the action's index, and Proposition 8 ties these to notes.

**One-more forgery.** The host outputs $`(i,rk^{*},\mathsf{m}^{*},t^{*},r^{*})`$ as above, whether or not the message was approved. It wins with more distinct valid signatures on $`(rk^{*},\mathsf{m}^{*})`$ than key $i$ had trials with outcome 0 on the matching $\mu$.

**Third-party forgery.** The host is honest, its salts are distinct, and it publishes a signature as soon as it passes Acc. The adversary gets all $t_i$, every $(r,rk)$, all outcomes, and any number of signatures per $rk$ on messages of its choice. It sees no reply that fails Acc. It wins with a valid pair $`(\mathsf{m}^{*},\Sigma^{*})`$ under an $rk$ of an uncorrupted key, other than a pair published for that $rk$. Throwaway keys count in $N$.

### Unlinkability

Here the adversary knows every secret key and has unlimited time. It even learns how often each loop ran. All that it lacks is the randomness of the attempt.

Draw $f$, $H$, ch and keys $s_1,\ldots,s_N$, with $f$, $H$ and the pair (ch, keys) independent. The adversary gets all of these, including the whole table of $H$. The challenger holds a bit $\beta_0$. Up to $q_c$ times, the following happens.

1. The adversary names $`i_0,i_1\in\{0,\ldots,N\}`$. Index 0 means a fresh throwaway key, so there are $N'=N+1$ choices.
2. The challenger runs Rand for key $`i_{\beta_0}`$, and returns $rk$ and the number $n_R$ of failed tries.
3. At any later time the adversary names one message and a signer version. It gets the number $n_T$ of rejected trials, with $\Sigma$, or with $\bot$ if Acc fails.

All signer versions must have the same distribution of $(w,[o=0],z)$ given $\tilde{c}$. The advantage is the difference between the probabilities that the adversary outputs 1 under the two values of $\beta_0$. In the *true-randomness* game, all randomness is truly random. In the *real* game of Section G, it is derived from hidden salts, and the adversary holds all seeds.

Caps on either loop, abandoned attempts and redraws are functions of this view, provided that the rule is the same for all indices. So they need no separate treatment.

A zero-knowledge spend proof adds its simulation error, over all $q_c$ proofs, once for each value of the bit. The adversary's time is unlimited, so that error has to be statistical, or bounded by queries to an oracle of the proof's own. [The BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md#what-a-wallet-proof-hides) hides statistically when its prover draws true randomness, but the proofs that Section H times expand a seed, and hide only computationally.

## C. Unforgeability

The shift itself costs one line. If $`f(x')-c\,(t+f(r))=\mathrm{rep}(w)`$, then $x'-cr$ solves the same equation under $t$. The rest follows the usual argument for Dilithium, as in [Kiltz, Lyubashevsky and Schaffner](https://eprint.iacr.org/2017/916): simulate the signer without its secret, replace the public key by a uniform one, and read the forgery as a solution to the self-target problem. Most proofs of note 000001 follow [the same three steps](../../../000001-threshold-ml-dsa/ideas/ground/proof-recipe.md).

The delicate step is the simulation of rejected trials. [Devevey et al.](https://eprint.iacr.org/2023/245) and [Barbosa et al.](https://eprint.iacr.org/2023/246) found a gap there in earlier proofs, Dilithium's among them, and gave corrected proofs. Our Lemmas 1 and 12 are close relatives of Theorem 2 of Barbosa et al. We leave rejected trials unprogrammed, and they show only their challenge and why they failed. [Note 000007](../../../000007-verified-ml-dsa/README.md#simulating-rejected-attempts) programs them too, and proves in Lean, for the standard's algorithms, that a rejected trial may also show its commitment.

We use two known lemmas on quantum queries to a random oracle. Both say that an adversary does not notice a change at a point that it cannot guess.

- *Reprogramming* ([Grilo, Hövelmanns, Hülsing and Majenz](https://eprint.iacr.org/2020/1361), Theorem 1). Reprogram the oracle $R_0$ times with fresh uniform values. Let each point be drawn, together with side information, from an adaptively chosen distribution that gives no point probability above $p$. With $Q$ quantum queries, this is noticed with advantage at most $\frac{3}{2}R_0\sqrt{Qp}$.
- *One-way to hiding* ([Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904), Theorem 3). Let $(S,\Phi,\Phi',\mathsf{z})$ be jointly random, with the oracles $\Phi$ and $\Phi'$ equal outside the set $S$. Let an algorithm with input $\mathsf{z}$ and $Q$ queries output 1 with probability $P$ under $\Phi$ and $P'$ under $\Phi'$. Then $|P-P'|$ and $|\sqrt{P}-\sqrt{P'}|$ are at most $2Q\sqrt{p_g}$, where $p_g$ is the probability that a random query of the run with $\Phi'$, when measured, lies in $S$.

A *simulated* trial draws $\tilde{c}$ uniformly and $(o,z)\gets\mathrm{Sim}(t,\tilde{c})$. If $o=0$, it programs $H(\mu,\mathrm{pt}(t,\tilde{c},z)):=\tilde{c}$. After a rejection it does not know the point, so it programs nothing. The adversary does not know that point either, and so cannot tell.

**Lemma 1 (simulation).** Assume G1 and G2. Take a game with $Q$ queries to $H$ and $R_0\le Q$ trials, whose key in $`\mathcal{S}_0`$, signer version and $\mu$ are chosen adaptively, and whose randomness is truly random and used nowhere else. For every event $E$ computed in the game,

```math
\Pr[E]\le\big(\tfrac{3}{2}+2\sqrt{m}\big)R_0Q\bar{\chi}^{1/4}+(1-\delta)^{-R_0}\Pr[E\text{ with simulated trials}].
```

*Proof.* Fix $f$. We first program every trial, then stop programming the rejected ones, and then bring in the simulator.

*Step 1.* Reprogram $H$ at the point of every trial before it is read, with $y$ as side information. This costs $\frac{3}{2}R_0\sqrt{Qp}$.

*Step 2.* In game $K_a$, trials $1,\ldots,a$ always program, and later trials program only at outcome 0. We compare $K_a$ with $`K_{a-1}`$ by one-way to hiding. Fix the classical history up to the request for trial $a$, the current table $H_0$, and $\tilde{c}$. The adversary's state is then a fixed operator, which we build into the algorithm. Later programming is a wrapper that makes one query per query.

Let $\mathsf{z}=(o,z)$, and let $\Phi$ be $H_0$ programmed at $(\mu,\mathrm{com}(y))$. If $o=0$, take $\Phi'=\Phi$ and $S=\emptyset$. Otherwise take $\Phi'=H_0$ and $`S=\{(\mu,\mathrm{com}(y))\}`$. For $o\ne 0$ the run with $\Phi'$ depends on $y$ only through $o$, so

```math
p_g=\sum_{o\ne 0}\sum_w\Pr_y[o,\ \mathrm{com}(y)=w]\,\Pr[\text{query}=(\mu,w)\mid o]\le mp.
```

Each of the $R_0$ steps therefore costs $2Q\sqrt{mp}$.

*Step 3.* In $K_0$ a trial draws $\tilde{c}$, then draws $(o,z)$ from the real distribution, and programs a point computed from $(t,\tilde{c},z)$. By G1, the distribution of Sim is $1-\delta$ times the real one plus $\delta$ times some other. Flip in advance the $R_0$ coins that select between the two. Given that all select the real distribution, the simulated game is $K_0$. Finally, average over $f$, using $\mathrm{E}\sqrt{p}=\mathrm{E}\chi^{1/4}\le\bar{\chi}^{1/4}$. ∎

Put $`\varepsilon_{\mathrm{prog}}=(\frac{3}{2}+2\sqrt{m+1})R_0Q\bar{\chi}^{1/4}`$. This allows one more outcome than Lemma 1 needs, for use in Theorem 3(c). Against adaptive corruption we treat each key as the target in turn, and lose a factor $N$.

**Theorem 1 (adaptive corruption).** Under G0 to G2, the probability of winning the trial game satisfies

```math
\mathrm{Adv}_{\mathrm{T}}(\Gamma)\le N\Big(\varepsilon_{\mathrm{coin}}^1+\kappa_0\big(\varepsilon_{\mathrm{prog}}+(1-\delta)^{-R_1}(\varepsilon_{\mathrm{key}}+\varepsilon_{\mathrm{ST}}(\Gamma))\big)\Big).
```

*Proof.* Let $E_i$ be a win with index $i$, and stop the game if the seed of that key is corrupted. Apply G0 to that seed, and run all other keys honestly. Apply Lemma 1 to the trials of key $i$. The event $E_i$ is computed from $t_i$, pt and one query to $H$, so now $s_i$ enters only through $t_i$. Replacing $t_i$ by a uniform $t^{\circ}$ costs $`\varepsilon_{\mathrm{key}}`$. Take the self-target challenger's oracle as the table that the simulated trials program. Under $E_i$ the winning point was never programmed, so $(\mu,w,x)$ is a solution. Sum over $i$. ∎

Against static corruption, the factor $N$ on $`\varepsilon_{\mathrm{ST}}`$ becomes a constant. We plant one self-target instance in a random half of the honest keys, each under a short offset of its own, and hope that the forger picks from that half. This is the argument of [Kiltz, Masny and Pan](https://eprint.iacr.org/2016/191), with pseudorandomness of keys in place of exact rerandomization. [Fukumitsu and Hasegawa](https://eprint.iacr.org/2024/1432) treat adaptive corruption under a shared matrix, for keys of SIS type. Where no key has to be opened, [note 000001](../../../000001-threshold-ml-dsa/proofs/many-keys.md) plants one instance in all keys, at a statistical cost and with no factor.

**Theorem 2 (static corruption).** Under G0 to G2, if corruption is static and $`\Gamma'-c\mathcal{S}_0\subset\Gamma`$ for all $c$, then

```math
\mathrm{Adv}_{\mathrm{T}}(\Gamma')\le\varepsilon_{\mathrm{coin}}^{\mathrm{all}}+\kappa_0\big(R_0^2\sqrt{\bar{\chi}}+4\varepsilon_{\mathrm{prog}}+4(1-\delta)^{-R_0}(2N\varepsilon_{\mathrm{key}}+\varepsilon_{\mathrm{ST}}(\Gamma))\big).
```

*Proof.* Apply G0 to all honest seeds. Each trial's $w$ is fresh, so the probability that two distinct trials of honest keys share a point is at most $`R_0^2\,\mathrm{E}p\le R_0^2\sqrt{\bar{\chi}}`$.

Give each honest key an independent fair bit $b_i$, which the game does not read. Let $E'$ be a win with an index $`i^{*}`$ such that $`b_{i^{*}}=1`$, and such that no key with bit 1 had a trial with outcome 0 at the winning point. In a win without shared points, at most one honest key $J$ had such a trial, and $`J\ne i^{*}`$. The event $`b_{i^{*}}=1`$, $b_J=0$ has probability at least $1/4$. So the probability of a win is at most $R_0^2\sqrt{\bar{\chi}}+4\Pr[E']$.

Simulate the keys with bit 1 by Lemma 1, and run the rest honestly. Replace each simulated $t_i$ by a uniform value, written as $t^{\circ}+u_i$ with one uniform $t^{\circ}$ and uniform $u_i$. Then replace each $u_i$ by $f(a_i)$ with $a_i\gets\mathcal{S}$. These are at most $2N$ hops, and each costs $`\varepsilon_{\mathrm{key}}`$ because $E'$ is computed from the $t_i$. Under $E'$ the winning point is unprogrammed, and $`f(x-ca_{i^{*}})-ct^{\circ}=\mathrm{rep}(w)`$ with $`x-ca_{i^{*}}\in\Gamma`$. ∎

**Theorem 3 (the three forgeries).** Assume G0 to G5. Let $\mathcal{A}$ be the bound of Theorem 1 with $\Gamma=\Gamma'$ or, under its hypotheses, the bound of Theorem 2. Then (a) host forgery has probability at most $`\varepsilon_{\mathrm{cr}}+\mathcal{A}`$, while (b) one-more forgery and (c) third-party forgery each have probability at most $`\varepsilon_{\mathrm{cr}}+\mathcal{A}+\varepsilon_{\mathrm{ker}}`$.

*Proof.* If Ver accepts and $\mathrm{Rel}(t_i,rk;r)$ holds, then by G3 and G4 the vector $x=x'-cr$ lies in $\Gamma'$ and satisfies $f(x)-ct_i=\mathrm{rep}(w)$. Sign is computed from trials.

(a) Without collisions, $`t^{*}=t_i`$. Also $`\mu^{*}`$ differs from every $\mu$ used by key $i$, since the messages differ. So $`(i,\mu^{*},w,x)`$ wins the trial game.

(b) Unless some signature wins the trial game, each has the point of a trial of key $i$ with outcome 0. There are more signatures than such trials, so two distinct ones share a point, and hence share $\tilde{c}$. By G3 their vectors $x'$ differ, and the difference is a kernel vector in $V-V$. The reduction finds it by running the real game with its own $f$ embedded.

(c) A reply that fails Acc is never published, so we treat it as one more kind of rejection. A *composite* trial runs a trial, then Shift and Acc. If Acc fails, it turns outcome 0 into a new outcome $m+1$, with no reply. Its signer version is $(ver,r,rk)$. It meets G1, because the filter reads only $(t,r,rk,\tilde{c},z)$ and a pointwise bound survives any map. G2 is unchanged, and distinct salts give independent randomness. The game is computed from composite trials, and Theorems 1 and 2 hold for them with $m+1$ in place of $m$. The reduction runs Rand, with the same cap, on whatever $t_i$ it holds.

If the forgery's point is not that of a published signature of key $i$, the forgery wins the composite trial game. Otherwise, by G5, it shares its point with a published valid $`(rk_2,\mathsf{m}_2,\Sigma_2)`$. Without collisions, $`(rk_2,\mathsf{m}_2)=(rk,\mathsf{m}^{*})`$. So $`\Sigma^{*}\ne\Sigma_2`$, and the two give a kernel vector as in (b). ∎

Part (a) holds for any number of signatures per $rk$, any $tr$ and any salt. It does not say that $rk$ belongs to only one $ak$, and that would be false: anyone can pick $`r^{*}`$ and adopt $`t^{*}=\mathrm{lift}(rk)-f(r^{*})`$ as their public key. It says that no message is signed for an honest $ak$ without approval.

## D. Unlinkability reduces to three distances

Unlinkability follows if what the adversary sees of an attempt is close to one reference distribution that involves no key. It sees three things: the host's loop, which ends in $rk$; the length of the device's loop; and the signature. We measure one distance for each, on a single try and a single trial with a fresh uniform challenge. This section shows that those suffice, although the real procedure loops and the adversary knows all of $H$ before it picks its message.

Fix $f$ and ch. For a key $s$ and true randomness, define three quantities.

- $`\mathsf{U}_s(rk)`$ is the probability that one try of Rand passes and gives $rk$.
- $p_s$ is the probability that one trial with a fresh uniform $\tilde{c}$ has outcome 0.
- $`\mathsf{P}_s(D)`$, for $D=(rk,\Sigma)$, is the probability that one try passes, one such trial has outcome 0, Acc passes, and the output is $D$.

The reference must be spread over many commitments, as the real signer is by G2. Call a weight $a\ge 0$ on $W\times\tilde{\mathcal{C}}$ *$`\theta`$-spread* if $(\sum_wa(w,\tilde{c})^2)^{1/2}\le\theta\sqrt{\chi}/|\tilde{\mathcal{C}}|$ for all $\tilde{c}$.

- **G6 (reference).** There are constants $p_U,p_D\in(0,1]$, a measure $`\mathsf{U}_0`$ on the $rk$ with mass $p_U$, and a measure $\mathsf{Q}$ on the $D$, none of which depends on the key or on $H$. For each $rk$, the push-forward of $\mathsf{Q}(rk,\cdot)$ to $(w,\tilde{c})$ is $`\mathsf{U}_0(rk)`$-spread.

For ML-DSA, the reference is what one would see if $t+Ar$ were uniform and independent of $r$. The three distances are

```math
e_1(s)=\frac{\Vert\mathsf{P}_s-\mathsf{Q}\Vert_1}{p_Up_D},\qquad e_U(s)=\frac{\Vert\mathsf{U}_s-\mathsf{U}_0\Vert_1}{p_U},\qquad e_X(s)=\frac{|p_s-p_D|}{p_D}.
```

The adversary may choose the worst key. So a bar, as in $`\bar{e}_1`$, denotes the maximum over the $N'$ keys $s_0,\ldots,s_N$, averaged over ch and the keys. Here $s_0$ is the throwaway key.

A fixed table $H$ does not give fresh challenges. But there are vastly more commitments than messages: for ML-DSA-87, $|\mathcal{M}|=2^{512}$ and $`\bar{\chi}<2^{-6143}`$. A sum over all commitments therefore behaves as if the challenges were fresh, for every message at once.

**Lemma 2 (oracle concentration).** Put $`S_{\mu}(a)=|\tilde{\mathcal{C}}|\sum_wa(w,H(\mu,w))`$. If $a$ is $\theta$-spread and independent of $H$, then

```math
\mathrm{E}_H\max_{\mu}\big|S_{\mu}(a)-|a|\big|\le\theta\sqrt{|\mathcal{M}|\chi}.
```

*Proof.* For fixed $\mu$ the terms are independent, the mean is $|a|$, and the variance is at most $`\sum_w\mathrm{avg}_{\tilde{c}}|\tilde{\mathcal{C}}|^2a(w,\tilde{c})^2\le\theta^2\chi`$. Sum the variances over $\mu$ and use Jensen's inequality. ∎

**Theorem 4 (three distances).** Under G2, G3, G5 and G6, for every fixed $f$, the advantage in the true-randomness game is at most

```math
q_c(2\bar{e}_1+2\bar{e}_U+3\bar{e}_X+\varepsilon_H),\qquad\varepsilon_H=\frac{7N'\sqrt{|\mathcal{M}|\chi}}{p_Up_D}.
```

*Proof.* Switch the attempts from bit 0 to bit 1, one at a time. In one switch, draw a throwaway key $s_0$ for this attempt on both sides. Fix $H$, ch, $s_0,\ldots,s_N$ and all randomness except that of this attempt. Then $i_0,i_1$ are fixed, and $\mu$ is a function of $(n_R,rk)$. We bound the distance for all indices and all such functions at once, with uncapped loops.

*The distribution of one attempt.* Let $`a=|\mathsf{U}_s|`$ be the rate at which tries pass, and $`b=b_{\mu}`$ the rate of outcome 0 under the true $H$. Let $`I(D)=|\tilde{\mathcal{C}}|\,[H(\mu,w)=\tilde{c}]`$, with $(\tilde{c},w)$ read from $D$ by G3 and G5. This factor turns a uniform challenge into the one that $H$ gives. Put $g_x(j)=(1-x)^j$. Tries and trials are independent given $H$, so the view has the distribution $g_a(n_R)g_b(n_T)\nu_s$, where

```math
\nu_s(D)=\mathsf{P}_s(D)I(D),\qquad\nu_s(rk,\bot)=b\,\mathsf{U}_s(rk)-\sum_{\Sigma}\mathsf{P}_sI.
```

We compare it with the signed measure $`g_{p_U}(n_R)g_{p_D}(n_T)\nu_0`$, which involves no key, where

```math
\nu_0(D)=\mathsf{Q}(D)I(D),\qquad\nu_0(rk,\bot)=p_D\mathsf{U}_0(rk)-\sum_{\Sigma}\mathsf{Q}I.
```

*The distance for a fixed table.* Let $`e'_X=\max_{\mu}|b_{\mu}-p_D|/p_D`$, and let $`e'_1`$ be the maximum of $`\Vert\mathsf{P}_sI-\mathsf{Q}I\Vert_1/(p_Up_D)`$ over functions $\mu(rk)$. We claim that the TV between the views under two keys is at most the maximum over keys of $`2e'_1+2e_U+3e'_X`$. This is trivial unless $`e_U<\frac{1}{2}`$ and $`e'_X<\frac{1}{3}`$ for both keys, and then $a,b>0$ and $a/p_U\le\frac{3}{2}$.

Replace the three factors in turn, using $`\sum_j|g_x(j)-g_{x'}(j)|=|1/x-1/x'|`$ and $`|\nu_s(rk,\cdot)|=b\,\mathsf{U}_s(rk)`$. In the $\ell_1$ norm, replacing $g_a$ by $`g_{p_U}`$ costs $a|1/a-1/p_U|\le e_U$. Replacing $g_b$ by $`g_{p_D}`$ costs at most $`(a/p_U)e'_X`$, which is at most $`\frac{3}{2}e'_X`$. Replacing $\nu_s$ by $\nu_0$ costs at most

```math
\frac{2\Vert\mathsf{P}_sI-\mathsf{Q}I\Vert_1+\sum_{rk}|b\,\mathsf{U}_s-p_D\mathsf{U}_0|}{p_Up_D}\le 2e'_1+\tfrac{3}{2}e'_X+e_U.
```

So each view is within $`2e'_1+2e_U+3e'_X`$ of the reference. The TV is at most half the sum of two such distances, which proves the claim.

*Averaging over the table.* We have $`b_{\mu}=S_{\mu}(a_0)`$ for $`a_0(w,\tilde{c})=\Pr_y[\mathrm{com}(y)=w,\ o=0]/|\tilde{\mathcal{C}}|`$, which is 1-spread by G2 and has mass $p_s$. Likewise $`\Vert\mathsf{P}_sI-\mathsf{Q}I\Vert_1=\sum_{rk}S_{\mu(rk)}(a_{rk})`$, where $`a_{rk}`$ is the push-forward of $`|\mathsf{P}_s-\mathsf{Q}|(rk,\cdot)`$. A try and a trial are independent, so the push-forward of $`\mathsf{P}_s(rk,\cdot)`$ is at most $`\mathsf{U}_s(rk)\,a_0`$, which is $`\mathsf{U}_s(rk)`$-spread. Since $`|\mathsf{P}_s-\mathsf{Q}|\le\mathsf{P}_s+\mathsf{Q}`$, the weight $`a_{rk}`$ is $`(\mathsf{U}_s+\mathsf{U}_0)(rk)`$-spread, and these constants sum to at most 2. By Lemma 2, $`e'_X-e_X`$ and $`e'_1-e_1`$ are bounded by deviations of mean at most $\sqrt{|\mathcal{M}|\chi}/p_D$ and $2\sqrt{|\mathcal{M}|\chi}/(p_Up_D)$ per key. Sum them over the $N'$ keys. ∎

## E. Counting tools for a split ring

The leftover hash lemma would have $A(r-r')$ be uniform whenever $r\ne r'$. In a ring that splits into small fields, this fails: if $r-r'$ vanishes in one of those fields, then so does $A(r-r')$, whatever $A$ is. So we need to know how evenly short vectors spread when they are read in only some of the fields. This section gives the bounds that Theorem 5 needs, both for a box and for the part of a box that is consistent with a signature. It has its own notation.

Let $n$ be a power of two, $R=\mathbb{Z}[x]/(x^n+1)$, and $q\equiv 1\pmod{2n}$ a prime. The roots $`\zeta_1,\ldots,\zeta_n\in\mathbb{F}_q`$ of $x^n+1$ are called *slots*, and evaluation at them identifies $R_q=R/qR$ with $`\mathbb{F}_q^n`$. For a set $S$ of $d$ slots, $I_S$ is the ideal of those $v\in R$ with $v(\zeta_j)=0$ for all $j\in S$. It has index $q^d$. We write $\mathrm{Box}(G)$ for a product of intervals of $G$ consecutive integers.

We measure evenness by Fourier analysis on $R/I_S$. Put $\mathrm{e}(x)=e^{2\pi ix}$. The characters are $v\mapsto\mathrm{e}(\langle a,v\rangle/q)$, where $a$ runs over the *codewords* of

```math
C_S=\Big\{\Big(\sum_{j\in S}\hat{a}_j\zeta_j^i\Big)_{i<n}:\hat{a}_j\in\mathbb{F}_q\Big\},
```

since then $`\langle a,v\rangle=\sum_j\hat{a}_jv(\zeta_j)`$. The *support* of $a$ is the set of $j$ with $`\hat{a}_j\ne 0`$. For $y\in R_q$, we write $ay$ for the codeword with entries $`\hat{a}_jy(\zeta_j)`$, so that $\langle a,yv\rangle=\langle ay,v\rangle$. A hat on a function on $\mathbb{Z}^n$ denotes its *transform*, its sum against a character. Finally, put $x_i=a_i/q$, let $\Vert x\Vert$ be the distance from $x$ to $\mathbb{Z}$, and put $\mu_d^2=q^{-2d/n}$.

### Few codewords are close to zero

Take the smallest case, a vector of $n$ fair bits. Its transform at $a$ has modulus $\prod_i|\cos\pi x_i|$, which is tiny unless most of the $x_i$ are near integers. So the codewords that matter are those close to zero modulo $q$. Lemma 3 says that a nonzero codeword cannot be too close, and Lemma 4 counts those that are somewhat close. The first is a relative of Theorem 1.1 of [Lyubashevsky and Seiler](https://eprint.iacr.org/2017/523).

**Lemma 3 (norms).** If $0\ne v\in I_S$, then $\Vert v\Vert_2\ge q^{d/n}$. If $0\ne a\in C_S$, then $\sum_i\Vert x_i\Vert^2\ge\mu_d^2$.

*Proof.* The algebraic norm of $v$ is the index of $vR\subset I_S$, so it is at least $q^d$. Its power $2/n$ is at most the mean of $|v|^2$ over the complex roots of $x^n+1$, which is $\Vert v\Vert_2^2$.

Now read the centered lift of $a$ as a polynomial. It takes the value $`n\hat{a}_j`$ at $\zeta_j^{-1}$, because for $j'\ne j$ the ratio $`\zeta_{j'}/\zeta_j`$ is an $n$-th root of unity other than 1. So it vanishes on $n-d$ slots, and by the first claim has length at least $q^{1-d/n}$. ∎

**Lemma 4 (aligned codewords).** For a codeword on one slot, the multiset of the $\cos 2\pi x_i$ depends only on the coset of $`\hat{a}_j`$ modulo the $2n$-th roots of unity. Let $M(m)$ be the largest sum of $m$ such cosines over nonzero one-slot codewords. For even $p$, let $m_p$ be the average of $`(\sum_{i<n}\cos 2\pi x_i)^p`$ over a one-slot code. For a set $J$ of $m$ coordinates and $\theta>0$, the number of $0\ne a\in C_S$ with $`\sum_{i\in J}\cos 2\pi x_i>\theta`$ is at most $\mathrm{cnt}(d,m,\theta)$, defined as the least of $q^d$ and the following:

- (i) for $d=1$, $2n$ times the number of cosets whose $m$ largest cosines sum to more than $\theta$;
- (ii) $q^{d-1}\lfloor(m-M)/(\theta^2/m-M)\rfloor$, if $\theta^2>mM$, where $M=M(m)$;
- (iii) $q^dm_p/\theta^p$.

ML-DSA's ring has only 16,368 such cosets, so the case of one slot can be tabulated. Parts (ii) and (iii) carry that table over to several slots.

*Proof.* The elements $\pm\zeta_j^i$ for $`i<n`$ are all the $2n$-th roots of unity, and the cosine is even. This gives the first claim and (i).

(ii) This is a Johnson bound. Split $C_S$ into $q^{d-1}$ cosets of a one-slot code. Within a coset, the vectors $`v_a=(\mathrm{e}(x_i))_{i\in J}\in\mathbb{C}^m=\mathbb{R}^{2m}`$ have squared length $m$ and pairwise real inner products at most $M$. The inner product of $v_a$ with $(1,\ldots,1)\in\mathbb{C}^m$, which also has squared length $m$, is the sum of cosines. If it exceeds $\theta$ for $j$ of them, then $(j\theta)^2\le m\Vert\sum v_a\Vert^2\le m(jm+j(j-1)M)$.

(iii) Expand $`(\sum_{i\in J}\cos 2\pi x_i)^p`$ in the characters $\mathrm{e}(\langle a,v\rangle/q)$, for $v\in\mathbb{Z}^n$. The coefficients lie between 0 and those of the sum over all coordinates. Averaging over $C_S$ keeps only the $`v\in I_S\subset I_{\{j\}}`$, so the average is at most $m_p$. Apply Markov's inequality. ∎

These counts bound sums of products of cosines, of the kind used by [Attema, Lyubashevsky and Seiler](https://eprint.iacr.org/2020/517). We apply them to *offsets*, uniform points of a coarse grid. In Section F the offsets are the rounded key and the commitment $w$.

**Lemma 5 (cosine products, offsets).** (a) Let $\mathsf{w}>0$ and $`0<\theta_1<\ldots<\theta_h`$, and put $k_0=q^d$ and $k_i=\mathrm{cnt}(d,n,\theta_i)$. Then

```math
\sum_{0\ne a\in C_S}\prod_i|\cos\pi x_i|^{\mathsf{w}}\le\mathrm{cs}(d,\mathsf{w}):=\sum_{i=1}^hk_{i-1}\Big(\frac{1+\theta_i/n}{2}\Big)^{\mathsf{w}n/2}+k_he^{-\mathsf{w}\pi^2\mu_d^2/2}.
```

(b) Call an interval $T$ *good* if the transform of its uniform distribution has modulus at most $`|\cos\pi x|\prod_{j=1}^3e^{-\pi^2\Vert 2^jx\Vert^2/2}`$. (An interval of 16 points is good, being four fair bits.) Put

```math
\mathrm{dl}(d)=e^{-2\pi^2\mu_d^2},\qquad\kappa(d)=\max_{1\le x\le d}q^{-x}\mathrm{cs}(x,1)\mathrm{dl}(x)^{3/4},\qquad\mathrm{Mo}(z)=1+\sum_{x=1}^z\binom{z}{x}q^x\kappa(x).
```

Let $O$ be uniform on $\Delta T^n$, where $T$ is good and $\Delta$ is a unit of $`\mathbb{Z}_q`$, and let $\hat{O}$ be its transform. Then $|\hat{O}(a)|\le\mathrm{dl}(d)$ for $0\ne a\in C_S$. If $y$ is nonzero in some slot of $S$, then the sum of $|\hat{O}(ay)|$ over the $a$ with support exactly $S$ is at most $q^d\kappa(d)$.

(c) Let $O_1,O_2$ be independent offsets of this kind, and let $(y_1,y_2)\ne 0$ in every slot of a set $Z$. Then $y_1O_1+y_2O_2$ modulo $I_Z$ has density at most $\mathrm{Mo}(|Z|)$ against the uniform distribution.

*Proof.* (a) Sort the codewords into layers by $\sum_i\cos 2\pi x_i$. If this sum is at most $\theta$, the inequality of arithmetic and geometric means gives $\prod_i\cos^2\pi x_i\le((1+\theta/n)/2)^n$. In the last layer, use $|\cos\pi x|\le e^{-\pi^2\Vert x\Vert^2/2}$ and Lemma 3.

(b) Lemma 3, applied to the codewords $2^j\Delta a\in C_S$, gives $|\hat{O}(a)|\le\mathrm{dl}(d)^{3/4}\prod_i|\cos\pi\Delta x_i|\le\mathrm{dl}(d)$. The codeword $ay$ has a nonempty support $S''$, of size $d''$, and each such codeword arises at most $q^{d-d''}$ times. So the sum is at most $q^{d-d''}\mathrm{cs}(d'',1)\mathrm{dl}(d'')^{3/4}$.

(c) The density is at most $`\sum_{a\in C_Z}|\hat{O}_1(ay_1)\hat{O}_2(ay_2)|`$. For each support $S\ne\emptyset$, pick a $y_i$ that is nonzero somewhere on $S$, and use (b). ∎

### The shifts that fit a signature

Suppose that we have seen $z'=z+cr$. Which shifts are still possible? They are the $r$ in their own box for which $z'-cr$ lies in the box of $z$. This set is a box intersected with a second, skewed box, and we call it a body. We will also need its faces, on which some of the constraints hold with equality.

Fix $`\nu\in\{0,1\}`$, the number of signatures seen, and $c\in R$ with $\tau$ coefficients $\pm 1$ and the rest zero. A *body* of type $(\mathsf{a},\mathsf{b})$ and lengths $(N,G)$ is a family of sets

```math
\mathcal{K}(\rho)=\{v\in\mathbb{Z}^n:v_i\in I_i\text{ for all }i,\ \rho_j-(cv)_j\in I'_j\text{ for all }j\},\qquad\rho\in\mathbb{Z}^n.
```

Of the intervals $I_i$, exactly $\mathsf{a}$ are *frozen* to a single point, and the others are *free* and hold $N$ consecutive integers. Likewise $\mathsf{b}$ of the $`I'_j`$ are frozen, and the others hold $G$. For $\nu=0$ there is no $\rho$ and there are no $`I'_j`$. The *mass* $`\sum_{\rho}|\mathcal{K}(\rho)|`$ of a body is the product of all its lengths.

If a body were spread perfectly evenly, each coset of $I_S$ would hold a fraction $q^{-d}$ of it. The next lemma bounds the excess by a factor $\xi$, on average over $\rho$. The idea is to blur each point by a small vector that is itself well spread modulo $I_S$. The blurred points stay inside a slightly larger body, and so cannot be too many. Part (b) is close to the way that [Postlethwaite and Trenkić](https://eprint.iacr.org/2026/1208) count lattice points in a polytope.

**Lemma 6 (coset counts).** For each body and each $d$ there is a function $Y(\rho)$, depending on $S$ only through $d$, such that

```math
q^d|\mathcal{K}(\rho)\cap(v+I_S)|\le Y(\rho)\text{ for all }v,\qquad\sum_{\rho}Y(\rho)\le\xi\cdot\mathrm{mass},
```

and $Y\le\xi N^n$ at type $(0,0)$. The same $Y$ serves all smaller $d$. One may take $\xi=1$ for $d=0$, or either of the following.

(a) For an integer $\mathsf{w}\ge 1$, with $h(u)=\frac{1}{2}\log_2(2\pi e(u+\frac{1}{12}))$,

```math
\xi=(1+\mathsf{w}/N)^n(1+\tau\mathsf{w}/G)^{n\nu}(1+\mathrm{cs}(d,\mathsf{w}))\,2^{\mathsf{a}h(\mathsf{w}/4)+\mathsf{b}h(\tau\mathsf{w}/4)}.
```

(b) At type $(0,0)$, take $\vartheta>0$ and $`0<\mathsf{f}<1`$, and let $V_n$ be the volume of the unit ball. With $`\mathsf{R}=2V_n^{-1/n}\sqrt{1+\nu\vartheta}\,q^{d/n}`$, $\mathsf{p}=\mathsf{R}\sqrt{\ln(2n(1+\nu)/\mathsf{f})/6}$ and $\mathsf{p}'=\mathsf{p}\sqrt{\tau/\vartheta}$,

```math
\xi=(1-\mathsf{f})^{-1}(1+2\mathsf{p}/N)^n(1+2\mathsf{p}'/G)^{n\nu}.
```

*Proof.* For $S_0\subset S$, a coset of $`I_{S_0}`$ is a union of $q^{d-|S_0|}$ cosets of $I_S$. So the same $Y$ serves smaller $d$.

(a) We blur by a vector $\varpi$ with independent binomial $(\mathsf{w},\frac{1}{2})$ coordinates. Its transform has modulus $\prod_i|\cos\pi x_i|^{\mathsf{w}}$, so each class modulo $I_S$ has probability at most $(1+\mathrm{cs})/q^d$.

The blur must move all points of a face to one parallel face. The frozen linear forms $\varpi_i$ and $`(c\varpi)_j`$ are integers of variance $\mathsf{w}/4$ and $\tau\mathsf{w}/4$. An integer of variance $u$ has entropy at most $h(u)$, as one sees by adding a uniform variable on $[0,1)$ and comparing with the Gaussian. So the forms take some joint value, an event $E$, with $\Pr[E]\ge 2^{-\mathsf{a}h(\mathsf{w}/4)-\mathsf{b}h(\tau\mathsf{w}/4)}$.

For $v'\in\mathcal{K}(\rho)$ and $\varpi\in E$, the sum $v'+\varpi$ lies in a body $\mathcal{K}^{+}(\rho)$ whose free intervals are longer by $\mathsf{w}$ and $\tau\mathsf{w}$, and whose frozen points are translated. Sum $\Pr[\varpi]$ over the pairs $(v',\varpi)$ with $v'$ in the coset, grouped by $v'+\varpi$. This gives $|\mathcal{K}\cap\mathrm{coset}|\Pr[E]\le|\mathcal{K}^{+}|(1+\mathrm{cs})/q^d$. Put $Y=|\mathcal{K}^{+}|(1+\mathrm{cs})/\Pr[E]$.

(b) We blur by a cell spanned by the rotations of one short vector of $I_S$. The quadratic form $\Vert u\Vert_2^2+\nu(\vartheta/\tau)\Vert cu\Vert_2^2$ has mean eigenvalue $1+\nu\vartheta$. So its determinant is at most $(1+\nu\vartheta)^n$, and its ball of radius $\mathsf{R}$ has volume at least $2^nq^d$. By Minkowski's theorem the ball contains some $0\ne u\in I_S$. Let $m_0$ be the index of $uR$ in $I_S$. The cell $u[-\frac{1}{2},\frac{1}{2})^n$ is a fundamental domain of $uR$, and has volume $m_0q^d$.

A uniform variable on $[-\frac{1}{2},\frac{1}{2}]$ has moment generating function at most $e^{\lambda^2/24}$. So for a uniform point $y$ of the cell, each of the events $|y_i|>\mathsf{p}$ and $`|(cy)_j|>\mathsf{p}'`$ has probability at most $2e^{-6\mathsf{p}^2/\mathsf{R}^2}=\mathsf{f}/(n(1+\nu))$; for $\nu=0$ only the first kind is needed. Removing them leaves at least a fraction $1-\mathsf{f}$ of the cell.

Translate what remains by the points of $\mathcal{K}\cap\mathrm{coset}$. The translates overlap at most $m_0$ times, and lie in the real body $\mathcal{K}^{+}(\rho)$ with intervals of length $N-1+2\mathsf{p}$ and $G-1+2\mathsf{p}'$. Put $`Y=\mathrm{vol}\,\mathcal{K}^{+}/(1-\mathsf{f})`$. The bound on $`\sum_{\rho}Y`$ follows because at most $G+2\mathsf{p}'$ integers $\rho_j$ fit each point. ∎

For a plain box there is also a packing bound, which helps when $d$ is large.

**Lemma 7 (boxes).** Under the uniform distribution on $\mathrm{Box}(N)$, each class modulo $I_S$ has probability at most $\mathrm{Mx}(N,d)$. This is defined as the least of $(1/N+\sqrt{n}q^{-d/n})^n$ and the values $`\xi_{\nu=0}(x)q^{-x}`$ for $0\le x\le d$, where $`\xi_{\nu=0}(x)`$ is the factor of Lemma 6 for this box and $x$ slots.

*Proof.* A class modulo $I_S$ lies in a class for any subset of $S$, to which Lemma 6 applies. For the packing bound, a cube with $\lceil q^{d/n}/\sqrt{n}\rceil$ integers per side has diameter below $q^{d/n}$, so by Lemma 3 it holds at most one point of a class. At most $1+N\sqrt{n}q^{-d/n}$ such cubes per axis are needed to cover the box. ∎

### The transform of a body

Last, we need a bound on the transform of a body, summed over all nonzero codewords. For an interval, the geometric series gives one. Translating the interval by one step multiplies its transform by $\mathrm{e}(x)$, but changes the set only at its two ends. So the transform is at most $2/|1-\mathrm{e}(x)|$, however long the interval is.

A body is not a product of intervals, but the same trick works. Translating it by one step changes it only along some faces, which have far less mass, and each face is again a body. So we can *step* down to faces repeatedly, and *stop* at any depth with Parseval's identity and Cauchy–Schwarz. [Debris-Alazard, Ducas, Resch and Tillich](https://eprint.iacr.org/2022/615) combine those last two in the same way in their smoothing bounds.

**Lemma 8 (face recursion).** Fix $S$ and the lengths $(N,G)$. Let $F(\mathsf{a},\mathsf{b},m)$ be the supremum of

```math
\sum_{\rho}\sum_{a\in\mathcal{A}}|\hat{1}_{\mathcal{K}(\rho)}(a)|\,/\,\mathrm{mass}
```

over bodies of type $(\mathsf{a},\mathsf{b})$, and over sets $\mathcal{A}\subset C_S\setminus 0$ of at most $m$ codewords that do not depend on $\rho$. Let $\xi$ be the factor of Lemma 6 for that type.

*Stop.* $F(\mathsf{a},\mathsf{b},m)\le\sqrt{m\xi}$.

*Step.* Suppose that $m_J=n-\mathsf{a}-\tau\mathsf{b}>0$, and put $\mathrm{St}(m)=\frac{2}{N}F(\mathsf{a}+1,\mathsf{b},m)+\frac{2\tau\nu}{G}F(\mathsf{a},\mathsf{b}+1,m)$. For $`0<y_1<\ldots<y_h<1`$, put $k_0=m$ and $k_i=\min(m,\mathrm{cnt}(d,m_J,y_im_J))$. Then

```math
F(\mathsf{a},\mathsf{b},m)\le\sum_{i=1}^h\frac{\mathrm{St}(k_{i-1})}{1-y_i}+\sqrt{k_h\xi}.
```

At type $(0,0)$, the last term may be replaced by $`7n\,\mathrm{St}(k_h)/(80\mu_d^2)`$.

*Proof.* For Stop, Parseval's identity on $R/I_S$ gives $`\sum_{a\in C_S}|\hat{1}_{\mathcal{K}}(a)|^2=q^d\sum(\text{coset counts})^2\le|\mathcal{K}|Y`$. Apply Cauchy–Schwarz over $\mathcal{A}$, and then over $\rho$.

For Step, choose a set $J$ of $m_J$ coordinates that are free and occur in no frozen form. For $i\in J$, translating $\mathcal{K}(\rho)$ by the $i$-th unit vector moves $I_i$, and $\tau\nu$ of the free intervals $`I'_j`$, by one. Move them one at a time. Each move changes the indicator by a difference of two bodies in which that interval is frozen, each with $1/N$ or $1/G$ of the mass. Hence for any set $\mathcal{A}'$ of at most $k$ nonzero codewords,

```math
\sum_{\rho}\sum_{a\in\mathcal{A}'}|\hat{1}_{\mathcal{K}(\rho)}(a)|\sum_{i\in J}|1-\mathrm{e}(x_i)|\le m_J\,\mathrm{St}(k)\cdot\mathrm{mass}.
```

Sort the codewords into layers, where the $i$-th layer has its sum of cosines over $J$ in $`(y_{i-1}m_J,y_im_J]`$, with $y_0=-\infty$. That layer has at most $`k_{i-1}`$ codewords. Since $|1-\mathrm{e}(x)|=2|\sin\pi x|\ge 1-\cos 2\pi x$, the inner sum there is at least $m_J(1-y_i)$. At most $k_h$ codewords remain, and Stop covers them.

For the last claim, we use $2\sin\pi x\ge 8x^2+\frac{24}{7}\Vert 2x\Vert^2$ on $[0,\frac{1}{2}]$. On each of $[0,\frac{1}{4}]$ and $[\frac{1}{4},\frac{1}{2}]$ the left side is concave and the right side convex, and the ends satisfy $0\ge 0$, $\sqrt{2}\ge 19/14$ and $2\ge 2$. Lemma 3 for $a$ and $2a$ then gives an inner sum of at least $\frac{80}{7}\mu_d^2$. ∎

From here on, $\lambda(d)$ is any bound on $F(0,0,q^d)$ that holds for all $c$ and all $S$ of size $d$, as those of Lemma 8 do. It bounds the transform of a whole body summed over all nonzero codewords. We put $\Lambda(d)=1+\lambda(d)$ and $\Lambda(0)=1$, and $\xi(d)$ refers to type $(0,0)$.

## F. The masking theorem for box schemes

The vector $t+Ar$ is far from uniform, since there are far fewer shifts than points of $R_q^k$. But the adversary never sees it. The shifted key places it in one small box, and the signature cuts that box down to a smaller set, which we call its *cell*. Theorem 5 bounds how much the adversary's view changes if a uniform vector takes the place of $t+Ar$.

This is a regularity lemma with leakage. [Lyubashevsky, Peikert and Regev](https://eprint.iacr.org/2013/293) prove regularity over cyclotomic rings for Gaussian inputs, and [Dachman-Soled, Gong, Kulkarni and Shahverdi](https://eprint.iacr.org/2017/1127) extend their proof to inputs that partly leak. [Lin, Wang, Zhuang and Wang](https://eprint.iacr.org/2020/1238) give a leftover hash lemma with leakage, for inputs that have enough entropy modulo each prime ideal dividing $q$. [Boudgoust and Lapiha](https://eprint.iacr.org/2025/1080) also study leftover hashing over cyclotomic rings. Here the input is uniform on a box, and part of the leak depends on the matrix. Notes [000007](../../../000007-verified-ml-dsa/README.md#simulating-rejected-attempts) and [000001](../../../000001-threshold-ml-dsa/proofs/exact-tests.md) prove Fourier bounds of this kind in Lean, for the boxes of ML-DSA's own masks.

### The setting

We keep the notation of Section E, and let $A\in R_q^{k\times l}$ be uniform. Fix good intervals $T$ and $W_0$, which hold the coefficients of the shifted key $t_1$ and of the commitment $w$. Fix units $\Delta$ and $\gamma$ of $`\mathbb{Z}_q`$, the steps of those two roundings, and lengths $N_2$ and $G_2$ for the parts that they drop. The shift $r$ is uniform on $\mathrm{Box}(N_1)^l$, and the device's response $z$ is uniform on $\mathrm{Box}(G_1)^l$. We assume $N_1\le q$ and $2N_2-1\le q$.

With one signature ($\nu=1$) on the challenge $c$, the adversary sees $D=(t_1,z',w)\in T^{kn}\times R^l\times W_0^{kn}$. The values of $t+Ar$ that fit this view are

```math
\mathrm{cell}(D)=\{u=\Delta t_1+e:\ e\in\mathrm{Box}(N_2)^k,\ Az'-cu-\gamma w\in\mathrm{Box}(G_2)^k\bmod q\}.
```

We ask that rounding be unambiguous, that nothing wrap around, and that there not be too many signatures.

- **(B1)** The intervals $\Delta t_1+\mathrm{Box}(N_2)$, for $t_1\in T$, are disjoint in $`\mathbb{Z}_q`$. So are the intervals $\gamma w+\mathrm{Box}(G_2)$, for $w\in W_0$.
- **(B2)** For $\nu=1$, every coefficient of $x+ce$ is below $q/2$ in size, for all $x\in\mathrm{Box}(G_2)$ and $e\in\mathrm{Box}(N_2)$.
- **(B3)** The test Acc reads only $(A,c,D)$. It refuses any $z'$ that vanishes in some slot, as a vector in $`\mathbb{F}_q^l`$. For each $(A,c,t_1)$, it passes at most $`L_{\mathrm{A}}G_1^{ln}`$ pairs $(z',w)$ whose cell is nonempty.

There are $G_1^{ln}$ responses, so $`\log_2L_{\mathrm{A}}`$ bounds the bits that $(z',w)$ can carry beyond those of $z$.

For a key $s=(s_1,s_2)$, put $u_r=A(r+s_1)+s_2$, which is $t+Ar$. The real view has the measure

```math
\mathsf{P}_s^c(D)=\mathrm{Acc}(D)\Pr[z+cr=z',\ u_r\in\mathrm{cell}(D)].
```

The reference $\mathsf{Q}^c(D)$ is the same with a uniform $u^{\circ}\in R_q^k$ in place of $u_r$, and involves no key. With no signature ($\nu=0$), the view is $D=t_1$, the cell is $\Delta t_1+\mathrm{Box}(N_2)^k$, and there is no $z$ and no Acc. A uniform vector lands in the intervals of the first rounding with probability $p_U=(|T|N_2/q)^{kn}$, and in those of the second with probability $p_X=(|W_0|G_2/q)^{kn}$. Put $\hat{p}=p_Up_X^{\nu}$.

### Four parts

Let $\varphi$ be the density of the uniform distribution on the cell, against the uniform distribution on $R_q^k$. The ratio of the real measure to the reference is the mean of $\varphi(u_r)$ over the shifts that fit $z'$, and we want it to be near 1. Expand $\varphi$ in characters. The constant term is 1, and every other frequency involves some set of slots. No single argument handles all sizes of that set, so we split the error in four, at thresholds $d_0$, $d_1$ and $d_2$.

*Low.* Take a frequency $a$ on at most $d_1$ slots. It contributes the transform of the cell at $a$ times the transform of the shift at $A^Ta$. In the worst case $A^Ta=0$, which has probability $q^{-l}$ for a frequency on one slot. The shift then does not move this frequency at all, and only the smallness of the cell's transform hides the key. We add up the absolute values of all these terms with Lemma 8. The key changes only their phases, so one bound serves every key at once.

*Cut.* The cell depends on $Az'$. In a slot where $r+s_1$ is a multiple of $z'$, $Az'$ already fixes $u_r$, and the rest of $A$ adds no randomness. Before turning to the higher frequencies, we cut out the rare shifts for which this happens in more than $d_0$ slots.

*Middle.* For frequencies on more than $d_1$ slots and at most $d_2$, we bound a second moment over $A$. Two shifts $r$ and $r'$ are correlated only through the slots in which $r+s_1$, $r'+s_1$ and $z'$ are linearly dependent, and by Lemma 6 each such slot is unlikely.

*Top.* For the rest we argue as in the ordinary leftover hash lemma, multiplying the number of views by a collision probability. This is where the entropy count of the opening appears.

Here are the four bounds. The subscript $\mathcal{K}$ refers to bodies of shifts, with lengths $(N_1,G_1)$, and $\mathcal{L}$ to the bodies that make up cells, with lengths $(N_2,G_2)$. The summation indices $z$ and $b$ count slots. For integers $`0\le d_1\le d_2<n`$ and $`0\le d_0<n`$, and with $C(d)=\binom{n}{d}$, define

```math
\mathrm{low}=\sum_{d=1}^{d_1}C(d)q^{-ld}\Lambda_{\mathcal{K}}(d)^l\Big[\Lambda_{\mathcal{L}}(d)^k-1+\nu\sum_{x=1}^d\sum_{j=1}^k\binom{d}{x}\binom{k}{j}\lambda_{\mathcal{L}}(d)^j\Lambda_{\mathcal{L}}(d-x)^{k-j}q^x\kappa(x)\mathrm{dl}(x)^{j-1}\Big],
```

```math
\mathrm{cut}=\sum_{z=d_0+1}^{\max(d_1,d_0+1)}C(z)\xi_{\mathcal{K}}(z)^lq^{-(l-\nu)z}\Big[\frac{1}{\hat{p}}+1+\sum_{d=1}^{d_1}C(d)\big(\xi_{\mathcal{L}}(d)\mathrm{Mo}(\min(z,d))\big)^{k/2}\Big],
```

```math
\mathrm{mid}=p_X^{-\nu}\sum_bC(b)\Big[\sum_{z\le d_0,\ d_1<b+z\le d_2}C(z)\big(\xi_{\mathcal{K}}(b+z)^l\xi_{\mathcal{L}}(b+z)^k\mathrm{Mo}(z)^kq^{-(l-\nu)z-(l-\nu-1)b}\big)^{1/2}\Big]^2,
```

```math
\mathrm{top}=\frac{|T|^{kn}L_{\mathrm{A}}^{\nu}}{\hat{p}^2}\Big[N_1^{-ln}+\sum_{d=0}^{d_{\mathrm{max}}}\min\big(\pi_2,C(d)\mathrm{Mx}(N_1,d)^l\big)\big(\mathrm{Mx}(N_3,d)N_3^nq^{d-n}\big)^k+3\pi_2\Xi^2(N_2/q)^{kn}\Big].
```

In the last, $N_3=2N_2-1$, $`d_{\mathrm{max}}=\min(n-1,\lfloor n\log_q(\sqrt{n}(N_1-1))\rfloor)`$, and

```math
\pi_2=C(d_2+1)q^{(\nu+1)(d_2+1)}\mathrm{Mx}(N_1,d_2+1)^l,\qquad\Xi=\xi_{\mathcal{L}}(d_2)^k\sum_{d\le d_2}C(d)2^d.
```

The theorem lets the distribution of challenges be random itself, because ch may be an oracle. It also lets a key depend on the challenge, for use in Lemma 15.

**Theorem 5 (masking).** Let $`\nu\in\{0,1\}`$, and assume (B1) to (B3). Draw a distribution on challenges $c$ with $\tau$ coefficients $\pm 1$, together with $N'$ keys $s_i=s_i(c)\in R^{l+k}$, in any way that is independent of $A$. Let $`\mathrm{avg}_c`$ be the mean under that distribution. For positive $\alpha_1,\ldots,\alpha_4$, and all but a fraction $\alpha_1+\ldots+\alpha_4$ of matrices $A$,

```math
\mathrm{E}\max_i\mathrm{avg}_c\Vert\mathsf{P}_{s_i}^c-\mathsf{Q}^c\Vert_1/\hat{p}\le\mathrm{low}/\alpha_1+N'\mathrm{cut}/\alpha_2+\sqrt{N'\mathrm{mid}/\alpha_3}+\sqrt{N'\mathrm{top}/\alpha_4}.
```

With all $\alpha_j=1$, the right side bounds the mean over $A$.

*Proof.* We write the proof for $\nu=1$. For $\nu=0$, delete $z'$, $w$, $v$ and $\rho$, and read $\mathrm{span}(z')$ as 0. Fix $c$ and a key. By (B3), all sums may run over the $z'$ that vanish in no slot. Once a bound is nonnegative and reads only $(z',r,r')$, we sum it over all $z'$.

*A product measure.* We first arrange for the pieces of the view to be independent. Let $\pi(z')$ be the distribution of $z+cr$. Given $z'$, the shift is uniform on a product $\mathcal{K}(z')$ of $l$ bodies of type $(0,0)$, and $\pi(z')=|\mathcal{K}(z')|/\mathrm{mass}$. Put $v=Az'$, and let $\rho$ be the centered lift of $v-c\Delta t_1-\gamma w$. By (B2) the cell is $\Delta t_1+\mathcal{L}(\rho)$, where $\mathcal{L}(\rho)$ is a product of $k$ bodies. Without the test Acc, the reference would be

```math
\bar{\mathsf{Q}}(D)=\pi(z')|\mathcal{L}(\rho)|q^{-kn}\ge\mathsf{Q}(D),
```

and (B1) gives $|\bar{\mathsf{Q}}|\le p_U$ for every $A$. Let $\mathbb{E}$ denote the sum against $\Pr[A]\bar{\mathsf{Q}}(D)/\hat{p}$. Since $v$ is uniform and in bijection with $\rho$, this weight equals

```math
\pi(z')\cdot|T|^{-kn}\cdot|W_0|^{-kn}\cdot\frac{|\mathcal{L}(\rho)|}{\mathrm{mass}}\cdot\Pr[A\mid v].
```

So under $\mathbb{E}$ the values $z'$, $t_1$, $w$ and $\rho$ are independent, the total mass is at most 1, and $A$ is uniform given $Az'=v$.

*Splitting.* Write $\varphi=\sum_S\varphi_S$, where $\varphi_S$ collects the frequencies $a\in C_S^k$ whose rows have joint support exactly $S$. This function is real, reads only the slots in $S$, and averages to 0 over any one of them. Let $`\varphi_{\mathrm{low}}`$, $`\varphi_{\mathrm{mid}}`$ and $`\varphi_{\mathrm{top}}`$ be the sums over $1\le|S|\le d_1$, over $`d_1<|S|\le d_2`$ and over $|S|>d_2$. Put $x=r+s_1$, and let $Z=Z(r)$ be the set of slots in which $`x\in\mathrm{span}(z')\subset\mathbb{F}_q^l`$. Then $`\mathsf{P}-\mathsf{Q}=\mathsf{Q}\,\mathrm{E}_r(\varphi-1)(u_r)`$, with $r$ uniform on $\mathcal{K}(z')$, and

```math
\varphi-1=\varphi_{\mathrm{low}}+[|Z|>d_0]\,(\varphi-1-\varphi_{\mathrm{low}})+[|Z|\le d_0]\,\varphi_{\mathrm{mid}}+[|Z|\le d_0]\,\varphi_{\mathrm{top}}.
```

These are the four parts. We sum the first three against $\bar{\mathsf{Q}}$, and the last against $\mathsf{Q}$.

*The low part.* Let $\hat{\mathcal{K}}$ and $\hat{\mathcal{L}}$ be the transforms of the uniform distributions on the two sets. For every key,

```math
|\mathrm{E}_r\varphi_{\mathrm{low}}(u_r)|\le\sum_a|\hat{\mathcal{L}}(a)|\,|\hat{\mathcal{K}}(A^Ta)|,
```

where $a$ runs over the low frequencies. Let $a$ have support $S$, of size $d$. For $\nu=0$, the vector $A^Ta$ is uniform on $C_S^l$. For $\nu=1$ we have conditioned on $v$, so in each slot of $S$ it is uniform on a hyperplane:

```math
\Pr[A^Ta=a'\mid v]=q^{-(l-1)d}\,[a'\cdot z'=a\cdot v\text{ on }S].
```

The commitment wins back the lost factor of $q^{-d}$. Given $z'$, $t_1$ and $\rho$, the condition fixes $\sum_ia_i\gamma w_i$ in each slot of $S$. By Fourier inversion on $`\mathbb{F}_q^S`$, a uniform $w$ meets it with probability at most

```math
q^{-d}\Big(1+\sum_{\emptyset\ne S'\subset S}q^{|S'|}\kappa(|S'|)\,\mathrm{dl}(|S'|)^{j-1}\Big),
```

where $j\ge 1$ is the number of rows of $a$ that meet $S'$. Here we use the second bound of Lemma 5(b) for one such row, and the first for the others.

This bound does not depend on $a'$, so the sums separate. The ring components of $z'$ and of $\rho$ are independent, and by Lemma 8 the transform of each one's body, summed over $C_S\setminus 0$, has mean at most $\lambda(d)$. So the sum over $a'\in C_S^l$ gives $`\Lambda_{\mathcal{K}}(d)^l`$, and the sum over $a\ne 0$ gives $`\Lambda_{\mathcal{L}}(d)^k-1`$. In a term with $S'$, the rows that meet $S'$ are nonzero and the others lie in $`C_{S\setminus S'}`$, which gives the double sum. Hence $\mathbb{E}$ of our bound is at most low.

*Two facts.* The next two parts need a bound on the size of $\varphi_S$, and one on the probability that a shift falls in given classes. Let $|S|=d$.

(F1) Given $(z',r)$, we have $`\mathbb{E}\,\varphi_S(u_r)^2\le(\mathrm{Mo}(|S\cap Z|)\,\xi_{\mathcal{L}}(d))^k`$. To see this, write $\varphi_S(u)=\psi_S(u-\Delta t_1)$, where $\psi_S$ depends only on $\rho$. Given $v$, the vector $u_r$ is uniform in the slots outside $Z$. In those of $Z$ we have $x=yz'$ for some scalar $y$, so

```math
u_r-\Delta t_1=(yc-1)\Delta t_1+y\gamma w+y\rho+s_2.
```

The factors $yc-1$ and $y$ cannot both vanish. So by Lemma 5(c), given $\rho$, each row has density at most $\mathrm{Mo}(|S\cap Z|)$ on $S$. By Parseval's identity and Lemma 6, the mean square of $\psi_S$ is at most $`\prod_{\mathrm{rows}}\sum_{C_S}|\hat{1}_{\mathcal{L}}|^2/|\mathcal{L}|^2\le\prod_{\mathrm{rows}}Y/|\mathcal{L}|`$, whose mean over $\rho$ is at most $`\xi_{\mathcal{L}}(d)^k`$.

(F2) Take a union of $m$ classes of $R^l$ modulo $I_S^l$, chosen from $z'$ and from data that are independent of $r$ given $z'$. By Lemma 6, it contains $r$ with probability at most $`mq^{-ld}\,\mathrm{E}\prod Y/|\mathcal{K}|\le m\,\xi_{\mathcal{K}}(d)^lq^{-ld}`$.

*The cut part.* A set of $z$ slots lies in $Z$ only if $r$ falls in one of $q^{\nu z}$ classes. So (F2) gives

```math
\Pr[|Z|\ge z]\le C(z)\xi_{\mathcal{K}}(z)^lq^{-(l-\nu)z}.
```

Now use $`|\varphi-1-\varphi_{\mathrm{low}}|\le\varphi+1+\sum_{1\le|S|\le d_1}|\varphi_S|`$. By (B1) the cells of different $(t_1,w)$ are disjoint, so $\varphi$ contributes at most $\Pr[|Z|>d_0]/\hat{p}$. For the other terms, apply (F1) and Cauchy–Schwarz on each event $|Z|=z$ with $z$ below $\max(d_1,d_0+1)$, and on the event $|Z|\ge z$ at that value. Mo is increasing, and on the last event $\min(|Z|,d)=d$. The total is at most cut.

*A rule for pairs.* Fix $(D,v,r,r')$, and define $x'$ and $Z'$ from $r'$. Let $\mathcal{B}$ be the set of slots outside $Z\cup Z'$ in which $x'\in\mathrm{span}(x,z')$; there this relation is symmetric in $x$ and $x'$. We claim that

```math
\mathrm{E}_A\,\varphi_S(u_r)\varphi_{S'}(u_{r'})=0\quad\text{unless}\quad S\setminus Z=S'\setminus Z'\subset\mathcal{B}.
```

The slots of $A$ are independent. Take $j\in S\setminus Z$, so that $u_r$ is uniform in slot $j$. If $j\notin\mathcal{B}$, then in that slot $`u_{r'}`$ is fixed or independent of $u_r$. If $j\notin S'$, then $`\varphi_{S'}`$ does not read it. Either way, averaging over slot $j$ gives 0. So a nonzero term has $S\setminus Z\subset\mathcal{B}\cap S'\subset S'\setminus Z'$, and the reverse inclusion holds by symmetry.

*The middle part.* Put $`X=\mathrm{E}_r[|Z|\le d_0]\,\varphi_{\mathrm{mid}}(u_r)`$, and expand $\mathbb{E}X^2$ over two shifts $r,r'$ that are independent given $z'$. A term that survives the rule has $S=B_0\cup Z_0$ and $`S'=B_0\cup Z'_0`$, with $Z_0=S\cap Z$, $`Z'_0=S'\cap Z'`$ and $B_0\subset\mathcal{B}$. Let these three sets have sizes $z_1,z_2\le d_0$ and $b$.

This pattern reads only $(z',r,r')$. Given those, the term is at most the geometric mean of its two bounds from (F1). Given $r$, the pattern puts $r'$ in at most $q^{\nu z_2+(\nu+1)b}$ classes modulo $`I_{S'}^l`$, and likewise with the roles exchanged. So its probability is at most each of two bounds from (F2), and hence at most their geometric mean. For fixed $B_0$, the sum over $`(Z_0,Z'_0)`$ is then a square, and $`\mathbb{E}X^2\le p_X^{\nu}\,\mathrm{mid}`$. For fixed $A$, Cauchy–Schwarz gives

```math
\Big(\sum_D\bar{\mathsf{Q}}|X|/\hat{p}\Big)^2\le p_X^{-\nu}\sum_D\bar{\mathsf{Q}}X^2/\hat{p},
```

so the square of the middle part has mean at most mid.

*The top part.* Let $F$ be the indicator of the cell, with components $F_S=\varphi_S|\mathcal{L}|q^{-kn}$. Put $`F_0=\sum_{|S|\le d_2}F_S`$ and $`F_{\mathrm{top}}=F-F_0`$. Let $\mathrm{wt}(z',r)\le N_1^{-ln}G_1^{-ln\nu}$ be the joint distribution of $z'$ and $r$, and put

```math
V(D)=\sum_r\mathrm{wt}(z',r)\,[|Z|\le d_0]\,F_{\mathrm{top}}(u_r).
```

The top part is $`\sum_D\mathrm{Acc}\,|V|/\hat{p}`$. Condition (B3) counts the views, so $`(\sum_D\mathrm{Acc}\,|V|)^2\le|T|^{kn}(L_{\mathrm{A}}G_1^{ln})^{\nu}\sum_DV^2`$.

By the rule for pairs, $(r,r')$ contributes to $`\mathrm{E}_A\sum_DV^2`$ only if $x'\in\mathrm{span}(x,z')$ in more than $d_2$ slots. Call this event $\mathcal{E}$; it does not read $A$. Bounding $\mathrm{wt}(z',r')$ by its maximum gives

```math
\mathrm{E}_A\sum_DV^2\le G_1^{-ln\nu}\,\mathrm{E}\Big([\mathcal{E}]\,\mathrm{E}_A\sum_{t_1,w}|F_{\mathrm{top}}(u_r)F_{\mathrm{top}}(u_{r'})|\Big),
```

where $r'$ is now uniform and independent of $(z',r)$. So $\Pr[\mathcal{E}]\le\pi_2$ by Lemma 7. Expanding $`F_{\mathrm{top}}=F-F_0`$ leaves four products.

Three of them involve $F_0$. By Möbius inversion, $F_S$ is a signed sum of $2^{|S|}$ averages of $F$, over cosets of $`I_{S_0}^k`$ with $S_0\subset S$. By Lemma 6 each average is at most $`\mathsf{y}(\rho)=q^{-kn}\prod_{\mathrm{rows}}Y`$, with $Y$ taken at $d_2$. We have $`\mathsf{y}\le\xi_{\mathcal{L}}(d_2)^k(N_2/q)^{kn}`$. Also $`\mathrm{E}_v\sum_{t_1,w}\mathsf{y}\le\xi_{\mathcal{L}}(d_2)^k\hat{p}\le\xi_{\mathcal{L}}(d_2)^k`$, because $\rho$ is uniform modulo $q$ for each $(t_1,w)$. Since $`\sum_{t_1,w}F\le 1`$ and $\Xi\ge 1$, each of the three products contributes at most $\Xi^2(N_2/q)^{kn}$ for a given pair.

The fourth is the collision term, $`\sum_{t_1,w}F(u_r)F(u_{r'})\le[A(r-r')\in\mathrm{Box}(N_3)^k]`$. The case $r=r'$ has probability $N_1^{-ln}$. Otherwise let $r-r'$ vanish exactly on a set $S$ of $d$ slots. Then $`d\le d_{\mathrm{max}}`$, by Lemma 3 and $N_1\le q$. This size occurs together with $\mathcal{E}$ with probability at most $\min(\pi_2,C(d)\mathrm{Mx}(N_1,d)^l)$. The rows of $A(r-r')$ are independent and uniform on $I_S/qR$, which meets the box in at most $\mathrm{Mx}(N_3,d)N_3^n$ of its $q^{n-d}$ points. So the square of the top part has mean at most top.

*Assembly.* All four bounds are uniform in $c$ and the key. The maximum over keys is at most the bound on the low part, which involves no key, plus the sum of the cut parts, plus the root of the sum of squares for each of the other two. Move the averages over $c$ and the keys under the roots, and apply Markov's inequality over $A$ to the four averaged quantities. ∎

## G. The ML-DSA instance

We work with ML-DSA-65 and ML-DSA-87. (ML-DSA-44 has other ranges, and is not treated here.) Both round in two places. For the key, $\mathrm{Power2Round}$ writes each coefficient as $2^{13}t_1+e$ with $e\in(-2^{12},2^{12}]$, and only the ten bits of $t_1$ are published. For the commitment, they cut the circle $`\mathbb{Z}_q`$ into 16 arcs. HighBits, which we write Hi, names the arc, and LowBits, or Lo, is the offset from its center.

A verifier with only $t_1$ computes a value that is off by $ce$. Since this is under half an arc, each coefficient falls in the correct arc or in an adjacent one. A single hint bit per coefficient indicates which. $\mathrm{UseHint}(h,v)$ takes the bit $h$ and the value $v$, and when $h=0$ it returns the arc of $v$. When $h=1$, it returns the following arc if $\mathrm{Lo}(v)>0$, and the preceding one otherwise.

### Parameters and oracles

We use the names of FIPS 204. Both parameter sets have $n=256$, $q=2^{23}-2^{13}+1$, the mask range $\gamma_1=2^{19}$, and half an arc of $\gamma_2=(q-1)/32$. On vectors, $|\cdot|$ is now the largest absolute value of a centered coefficient. *Set 87* and *set 65* are our scheme on the parameters of ML-DSA-87 and ML-DSA-65.

| | Set 87 | Set 65 |
| --- | --- | --- |
| Rows $k$ and columns $l$ of $A$ | 8, 7 | 6, 5 |
| Bound $\eta$ on the secret | 2 | 4 |
| Nonzero coefficients $\tau$ of a challenge | 60 | 49 |
| Bound $\beta=\tau\eta$ on $cs$ | 120 | 196 |
| Most hints $\omega$ | 75 | 55 |
| Bits $\lambda_c$ of a challenge digest | 512 | 384 |

The Dilithium proofs cited in Section C use the norm bound $\zeta=2\gamma_2+1+2^{12}\tau$ for SelfTargetMSIS, and $\zeta'=2(\gamma_1-\beta)$ for Module-SIS. We add five parameters: the halved mask range $g=2^{18}$, a range $B$ for the shift, a range $E_0=2^{12}-\eta$ for $e$, a cap $`Z_{\mathrm{max}}=\gamma_1-2\beta-1-\tau B`$ on honest signatures, and a limit of $L=\lfloor 2^{16}/l\rfloor$ trials. Set 87 takes $B=3456$, so $E_0=4094$, $`Z_{\mathrm{max}}=316{,}687`$ and $L=9362$. Set 65 takes $B=4080$.

In the terms of Section A, $X=R^{l+k}$, $Y=R_q^k$ and $f(x)=Ax_1+x_2$, and $\mathcal{S}$ has uniform coefficients in $[-\eta,\eta]$. Also $W=[0,15]^{kn}$, $\mathrm{rep}(w)=2\gamma_2w$, $`\mathcal{M}=\{0,1\}^{512}`$ and $`\tilde{\mathcal{C}}=\{0,1\}^{\lambda_c}`$. The map ch is SampleInBall, into the set $`B_{\tau}`$ of challenges with $\tau$ coefficients $\pm 1$.

The matrix is $`A=\mathrm{ExpandA}(\rho^{*})`$ for a network constant $`\rho^{*}`$, and we model it as uniform. A reduction embeds its own matrix by sampling the SHAKE128 streams at $`\rho^{*}`$, given their output.

FIPS 204 uses SHAKE256 for six jobs that concern us. Our messages have a fixed length, so each job has its own input length, and we may treat the six as independent oracles.

| Oracle | Input bytes, set 87 | Set 65, if different |
| --- | --- | --- |
| $`H_{tr}`$, the digest of the key | 2592 | 1952 |
| $`H_{\mu}`$, the digest of the message | 114, or 130 in P2 | |
| $H$, the challenge digest | 1088 | 832 |
| ch, the challenge | 64 | 48 |
| $`H_{\rho}`$, the seed of the masks | 128 | |
| $H_E$, for ExpandS and ExpandMask | 66 | |

We derive randomness with a further oracle $F$, which has separate domains and at least 512 bits of state, and we digest messages with a hash $H_m$. The digest $ak$ has 32 bytes (48 in P2). None of $F$, $`H_{ak}`$ and $H_m$ may be SHAKE256 at the lengths above. Seeds have $\lambda_s$ bits, 256 in P1 and 384 in P2.

### The scheme

**Key.** The digest $pid$ covers the parameter set, $`\rho^{*}`$, $g$, the ranges and the network, and $id$ names a purpose and an index. The device derives two 64-byte strings $(\rho',K_0)=F(\mathrm{key};\mathrm{seed},pid,id)$. The secret is $s=\mathrm{ExpandS}(\rho')$, and the host gets $t=f(s)$ in full, without rounding.

**Message.** What ML-DSA signs is $M=\mathrm{dom}\Vert H_m(\mathsf{m})$, with an empty context, so $\mu=\mathrm{SHAKE256}(tr\Vert 0\Vert 0\Vert M)$. Here dom is a 16-byte constant. The digest has 32 bytes (48 in P2), and its collisions count as those of $`H_{\mu}`$. A further digest of $rk$ may enter $H_m$, and then counts as part of $tr$.

**Trial $j$**, for $`0\le j<L`$. From the request's 64-byte salt, derive the 64 bytes $K\Vert rnd=F(\mathrm{coin};K_0,ver,\mathrm{salt})$, and put $`\rho''=H_{\rho}(K\Vert rnd\Vert\mu)`$. Take ML-DSA's mask $y^0=\mathrm{ExpandMask}(\rho'',jl)$ and halve it, so that

```math
y=\lceil y^0/2\rceil,\qquad w=\mathrm{Hi}(Ay),\qquad\tilde{c}=H(\mu,w),\qquad z=y+cs_1.
```

The outcome is 1 if $|z|\ge g-\beta$. Otherwise it is 2 if $|\mathrm{Lo}(Ay-cs_2)|\ge\gamma_2-\beta$, and 0 if not. So there are $m=2$ reasons for rejection.

**Rand.** The host's randomness is $F(\mathrm{rand};\theta)$, for 512 fresh bits $\theta$. A try draws $r$ uniformly from $[-B,B-1]^{ln}$, and puts $(t_1,e)=\mathrm{Power2Round}(t+Ar)$. It passes if $t_1\in[1,1022]^{kn}$ and $e\in[-E_0,E_0-1]^{kn}$. Then $rk=t_1$ and $`tr=\mathrm{SHAKE256}(\rho^{*}\Vert t_1)`$.

**Shift and Acc.** The host computes $z'=z+cr$, the verifier's value $`v^{*}=Az'-2^{13}ct_1`$, and $w=\mathrm{Hi}(Az-ct)$. The hints are $`h=[\mathrm{Hi}(v^{*})\ne w]`$, coefficient by coefficient, and the signature is $\Sigma=(\tilde{c},z',h)$. Acc requires that $`|z'|\le Z_{\mathrm{max}}`$, that $h$ have at most $\omega$ ones, and that $z'$ be a nonzero vector of $`\mathbb{F}_q^l`$ in every slot. The host may also check the reply by recomputing $\tilde{c}$. Honest replies pass, so the games omit this check.

**Rel.** The spend proof shows that $2^{13}t_1+e=t+Ar\bmod q$, for integer vectors $r$ and $e$ in the ranges of Rand. So $\mathrm{lift}(rk)=2^{13}t_1$, and the generic shift of Section A is $(r,-e)$.

**Ver.** The verifier is ML-DSA.Verify on the key $`(\rho^{*},t_1)`$, the message $M$ and the empty context.

### Rules

The proofs rely on a few rules around these algorithms.

- **All wallets behave alike.** They share every parameter, Rand, Acc and the rule for redrawing, since a wallet that differs can be recognized. Validators can enforce $t_1\in[1,1022]^{kn}$ and the cap outside the circuit, though Theorem 6 needs neither test.
- **Each shifted key gets one request.** The values $r$, $\theta$ and the salt are fresh, or derived as in Proposition 7. Each attempt of an output uses a new throwaway key.
- **Requests, replies and shifts stay secret.** A request names $rk$ through $tr$. A reply and the published signature give $r=(z'-z)/c$, and hence $t$ to within $2^{12}$. So all three travel on an authenticated secret channel, whose key does not follow from the seeds.
- **A signer version fixes the signer.** The string $ver$ is a hash of a text that specifies the signer bit for bit, so two different signers never share it. The network names one text at a time.
- **A key serves one scheme.** The device checks lengths and dom, offers no other signing call for these keys, tests $z$ first, and wipes rejected values. Since $pid$ covers $g$, signers with different mask ranges share no key.
- **A secret meets one matrix.** Exports of one secret under $A$ and $A'$ would differ by $(A-A')s_1$, which gives $s_1$ by linear algebra. So $pid$ covers $`\rho^{*}`$. ML-DSA itself needs no such rule, since it derives the matrix and the secret from one seed.

The secret channel is a real demand on a device that stores only its seed, since such a device has no key that a holder of the seed lacks. Against that adversary, its traffic must simply go unrecorded. A stored channel key or nonce counter would be state that the seed cannot rebuild. A channel keyed by an ephemeral exchange lies outside the theorems, because the adversary of item 2 has unlimited time.

### Checking the conditions

We now check G0 to G6, beginning with the facts about rounding that the verifier's conditions need.

**Lemma 9 (rounding).** The fibers of Hi on $`\mathbb{Z}_q`$ are the cyclically consecutive intervals $[-\gamma_2,\gamma_2]$ for 0, and $2\gamma_2j+(-\gamma_2,\gamma_2]$ for $1\le j\le 15$. On fiber $j$, Lo is the offset from $2\gamma_2j$. Hence:

- (a) if $`|\mathrm{Lo}(a)|<\gamma_2-b`$ and $|x|\le b$, then $\mathrm{Hi}(a+x)=\mathrm{Hi}(a)$;
- (b) if $\mathrm{Hi}(a)=\mathrm{Hi}(a')$, then $|a-a'|\le 2\gamma_2$;
- (c) $|v-2\gamma_2\mathrm{UseHint}(h,v)|$ is at most $\gamma_2$ for $h=0$, and at most $2\gamma_2+1$ for $h=1$;
- (d) $\mathrm{UseHint}(0,v)\ne\mathrm{UseHint}(1,v)$;
- (e) if $`|x|<\gamma_2`$, then $\mathrm{UseHint}([\mathrm{Hi}(v)\ne\mathrm{Hi}(v-x)],v)=\mathrm{Hi}(v-x)$.

*Proof.* The algorithm Decompose writes $a\in[0,q)$ as $2\gamma_2j+a_0$ with $a_0\in(-\gamma_2,\gamma_2]$. For $j=16$ it returns $(0,a_0-1)$, and then $a=q+(a_0-1)$ with $a_0-1\in[-\gamma_2,-1]$. Fiber 15 ends at $31\gamma_2\equiv-\gamma_2-1$. This gives the fibers, (a) and (b).

With $h=1$, UseHint returns $j+1$ modulo 16 if $\mathrm{Lo}(v)>0$, and $j-1$ otherwise, which gives (d). In the first case the residual is $\mathrm{Lo}(v)-2\gamma_2$, or one less at $j=15$. In the second it is $\mathrm{Lo}(v)+2\gamma_2$, or one more at $j=0$. This gives (c).

For (e), if $\mathrm{Lo}(v)>0$ then $\mathrm{Lo}(v)-x\in(-\gamma_2,2\gamma_2)$, so $v-x$ lies in the same fiber or the next. Otherwise $\mathrm{Lo}(v)-x\in(-2\gamma_2,\gamma_2)$, and it lies in the same fiber or the previous one. ∎

The next lemma shows that any valid signature, with the shift undone, is still a short solution.

**Lemma 10 (G3 to G5).** Let $Z_V=\gamma_1-\beta-1$, the verifier's bound on $|z'|$. Put $`w=\mathrm{UseHint}(h,v^{*})`$, and let $u$ be the centered lift of $`v^{*}-2\gamma_2w`$. Then G3 holds with

```math
x'=(z',-u),\qquad V=\{x:|x_1|\le Z_V,\ |x_2|\le 2\gamma_2+1\}.
```

The extracted vector $`x=(z'-cr,\ ce-u)`$ has $|x_1|\le Z_V+\tau B$ and $|x_2|\le\zeta-\beta$. Outside the at most $\omega$ positions with a hint, $|x_2|\le\gamma_2+\tau E_0$. If $Z_V+\tau B\le\zeta$, then G4 holds with $\Gamma'$ the cube of radius $\zeta$. If $Z_V+\tau B\le\zeta-\beta$, then G4 and the inclusion in Theorem 2 hold, with $\Gamma'$ and $\Gamma$ the cubes of radius $\zeta-\beta$ and $\zeta$. Also $V-V$ lies in the cube of radius $\zeta'$, and G5 holds.

*Proof.* We have $`f(x')-2^{13}ct_1=v^{*}-u=2\gamma_2w`$, and Lemma 9(c) bounds $u$. The values $(t_1,\tilde{c},z',w)$ fix $h$, by Lemma 9(d). They then fix the bytes of $\Sigma$, because the 20-bit packing of $z'$ is a bijection and the hint decoder refuses all but one encoding (FIPS 204, Algorithm 21).

Each coefficient of $cr$ is a signed sum of $\tau$ coefficients of $r$, so $|cr|\le\tau B$. In the same way $`|ce|\le\tau E_0=2^{12}\tau-\beta<\gamma_2`$ and $|cs|\le\beta$. Both $2Z_V$ and $4\gamma_2+2$ are at most $\zeta'$.

For G5, observe that $`Az-ct=Ay-cs_2=v^{*}-ce`$. At outcome 0, Lemma 9(a) gives $\mathrm{Hi}(Az-ct)=\mathrm{Hi}(Ay)$, and by Lemma 9(e) the hints return this value to the verifier. ∎

Rejection from a box is exact. Adding $cs_1$ moves the mask's box by at most $\beta$, so it always covers the same smaller box, and the signer keeps only what lands there.

**Lemma 11 (G1 with $\delta=0$).** Put $G_1=2(g-\beta)-1$, $G_2=2(\gamma_2-\beta)-1$ and $p_z=(G_1/2g)^{ln}$. Let Sim return outcome 1 with probability $1-p_z$. Otherwise let it draw $z$ uniformly with $`|z|<g-\beta`$, and return outcome 2 or $(0,z)$ according to the test on $\mathrm{Lo}(Az-ct)$. Its output has exactly the real distribution, and $\mathrm{pt}=\mathrm{Hi}(Az-ct)$. The same holds with $m=256(k+l)$ reasons for rejection that name the first failing coefficient, but not its sign, when $z$ is tested first.

*Proof.* Each coefficient of $y^0$ is uniform on $(-2g,2g]$, which halving maps two-to-one onto $(-g,g]$. Since $|cs_1|\le\beta$, each value with $`|z_i|<g-\beta`$ comes from exactly one $y_i$ in range. So the coefficients pass independently with probability $G_1/2g$, and $z$ is uniform if all pass. The rest of the trial reads only $Ay-cs_2=Az-ct$, and pt is as in Lemma 10. ∎

So a device may abandon a trial at the first coefficient that fails. For the standard masks, [note 000007](../../../000007-verified-ml-dsa/README.md#simulating-rejected-attempts) allows the whole set of failing positions. The rejected values themselves must stay secret: [Zhou, Wang, Sun and Yu](https://eprint.iacr.org/2025/214) recover Dilithium keys when a side channel leaks rejected responses and their challenges.

**Lemma 12 (G2).** Let $\chi(A)=\Pr[|A(y-y')|\le 2\gamma_2]$, for independent masks $y$ and $y'$. Then $\sum_w\Pr[\mathrm{Hi}(Ay+u_0)=w]^2\le\chi(A)$ for all $u_0$, and

```math
\mathrm{E}\chi\le\bar{\chi}=\Big((2g)^{-l}+\big((4\gamma_2+1)/q\big)^k\Big)^n.
```

*Proof.* The first claim is Lemma 9(b). Let $y-y'$ vanish exactly on a set $S$ of $d$ slots. The rows of $A(y-y')$ are then independent and uniform on $I_S/qR$. This space has dimension $n-d$, so it projects bijectively onto some $n-d$ coefficients, and each of those is in range with probability $(4\gamma_2+1)/q$. Membership in $I_S$ fixes some $d$ coefficients modulo $q$, given the others. Since $`2g<q`$, each component of $y-y'$ lies in $I_S$ with probability at most $(2g)^{-d}$. Sum over $S$ by the binomial theorem. ∎

Next, derived randomness is as good as true randomness unless the adversary queries one of the secrets that it comes from. Those secrets form a short chain from the seed to the masks, and we apply one-way to hiding once for each link.

**Lemma 13 (derived randomness).** (a) Take $N_s$ uniform seeds, and let $q_t\le Q$ count their keys and their distinct requests $(\mathrm{key},ver,\mathrm{salt},\mu)$ together. Then G0 holds with $\kappa_0=2$ and

```math
\varepsilon_{\mathrm{coin}}=17Q^2(N_s2^{-\lambda_s}+9q_t2^{-512}).
```

(b) In the *real* unlinkability game, the adversary holds all seeds and makes quantum queries to $F$, $`H_{\rho}`$ and $H_E$. Let $q_F\ge q_c$ count those queries together with the honest ones, and let $q_c\le 2^{500}$. The advantage exceeds the true-randomness bound of Theorem 4 by at most $`\varepsilon_F=13q_F\sqrt{q_c}\,2^{-256}`$.

*Proof.* *One hop.* Let the challenger hold $h$ uniform $\lambda$-bit strings, drawn in advance and used only as a fixed field of classical queries to a random oracle $\Phi$. Build $\Phi$ from an independent oracle $\Phi'$ and one private random function for each distinct string. The private functions answer on the set $S$ of inputs that carry one of the strings. Let $\mathsf{z}$ hold those functions and the pattern of equalities among the strings, which is all that the challenger needs. Given the pattern, the run with $\Phi'$ is independent of the strings, and each string is still uniform. So $p_g\le h2^{-\lambda}$.

After the hop, the private functions are queried only classically. Their values at new inputs are therefore uniform strings, which can be drawn in advance in order of first use, ready for the next hop.

(a) Hop over the seeds; then over the $\rho'$ and $K_0$ together, since they sit in different oracles; then over the $K\Vert rnd$; and then over the $\rho''$. The square-root form of one-way to hiding gives

```math
\sqrt{P}\le\sqrt{P'}+2Q\big(\sqrt{N_s2^{-\lambda_s}}+3\sqrt{q_t}\,2^{-256}\big),
```

so $P\le 2P'+16Q^2(N_s2^{-\lambda_s}+9q_t2^{-512})$. The last game is the ideal one unless two strings of one kind are equal. That has probability at most $N_s^22^{-\lambda_s-1}+4q_t^22^{-513}$, and raising 16 to 17 absorbs twice this. ExpandS is exactly uniform on a random stream, and the mask counters $jl+i$ stay below $2^{16}$, so they are distinct.

(b) For each value of the challenger's bit, hop over the salts and the $\theta$ together, since they sit in different domains of $F$; then over the $K\Vert rnd$; and then over the $\rho''$. The six hops cost $`2q_F\sqrt{q_c}\,2^{-256}`$ each, and equal strings cost $4q_c^22^{-512}$ in all. Now give the adversary the three tables. All keys, throwaway keys included, are functions of seeds and tables that are independent of $A$ and $H$, and the proof of Theorem 4 fixes all such data. ∎

With 32 secret bytes per request in place of 64, the same proof would give only $2^{-128}$ for the $2^{-256}$ in (b). And some bound on $q_F$ is needed, since an adversary with unlimited queries would try every salt.

For classical queries the terms are linear in their number. The two runs of a hop agree until a query lies in $S$, which has probability at most $Qh2^{-\lambda}$. So (a) holds with $\kappa_0=1$ and $`\varepsilon_{\mathrm{coin}}=2Q(N_s2^{-\lambda_s}+3q_t2^{-512})`$, where the factor 2 absorbs the equal strings, since $N_s\le q_t\le Q$. Part (b) holds with $11q_Fq_c2^{-512}$, which leaves room for the tags of Proposition 8. For $2^{30}$ keys in P1, the seed term of item 1 is then [$2^{-97}$](../../code/keys/stock-verifier-key-shift/bounds/costs.py) at $Q=2^{128}$, so collisions of 256-bit digests come first. Likewise the added term of Proposition 7(c) becomes $5q_FN2^{-\lambda_s}$ for $N\le q_F$, which is below $2^{-95}$ at $q_F=2^{128}$.

SelfTargetMSIS is usually stated with one oracle whose outputs are challenges, while FIPS 204 hashes to a digest and then samples the challenge from it. For classical queries this makes almost no difference.

**Lemma 14 (one hash layer, classical queries).** A solution $(\mu,w,x)$ of the self-target problem of Section A gives the solution $(x_2,x_1,c)$ of SelfTargetMSIS for the matrix $[I\mid A\mid-t^{\circ}]$, with access to both layers of a hash that sends $(\mu,2\gamma_2w)$ to $\mathrm{ch}(H(\mu,w))$. For $Q$ classical queries, $`\varepsilon_{\mathrm{ST}}`$ exceeds the advantage for a single oracle $G$ onto $`B_{\tau}`$ by at most $Q^22^{-\lambda_c}$.

*Proof.* On a random stream, SampleInBall is a shuffle. For $i=256-\tau,\ldots,255$, it draws $j$ uniformly from $[0,i]$, moves coefficient $j$ to position $i$, and puts a fresh sign at $j$. Suppose that the support $U$ is a uniform $a$-subset of $[0,i-1]$. Every $(a+1)$-subset of $[0,i]$ arises from exactly $a+1$ pairs $(U,j)$, so the new support is uniform too. Hence the output is uniform on $`B_{\tau}`$, and a stream can be sampled backwards from its output.

At a new input $(\mu,w)$ of $H$, the reduction draws $\tilde{c}$, and samples its stream given the output $G(\mu,2\gamma_2w)$. This is exact unless that stream was already fixed, which has probability at most $Q2^{-\lambda_c}$ for each input. ∎

Lemma 10 of [note 000001](../../../000001-threshold-ml-dsa/proofs/ladder-lemmas.md#bridges-to-the-published-problems-and-to-the-standard) and [note 000007](../../../000007-verified-ml-dsa/README.md#the-hash-assumptions) prove this step in Lean. Note 000007 also proves a step by a shuffle that admits quantum queries, at a factor of 2.025 for ML-DSA-87, with a solver that is efficient relative to a further random oracle. The main theorem assumes the two-layer form.

It remains to fit ML-DSA to Section F. One theorem bounds all three distances, because the device's test on $\mathrm{Lo}(Az-ct)$ has the same shape as the host's test on $t+Ar$, with $z$ in the role of the shift.

**Lemma 15 (box conditions and G6).** Take $T=[1,1022]$, $\Delta=2^{13}$, $N_1=2B$, $N_2=2E_0$, $W_0=[0,15]$ and $\gamma=2\gamma_2$, with $G_1$ and $G_2$ from Lemma 11, and

```math
L_{\mathrm{A}}=\Big(\frac{2Z_{\mathrm{max}}+1}{G_1}\Big)^{ln}\sum_{i\le\omega}\binom{kn}{i}.
```

Then $T$ and $W_0$ are good, (B1) to (B3) hold, and G6 holds with $p_D=p_zp_X$. Theorem 5 bounds $`\bar{e}_1`$ at $\nu=1$, and $`\bar{e}_U`$ at $\nu=0$. It bounds $`\bar{e}_X`$ at $\nu=0$ with $(G_1,G_2,W_0,\gamma)$ in place of $(N_1,N_2,T,\Delta)$.

*Proof.* *Good intervals.* The transform for 16 points has modulus $`\prod_{j=0}^3|\cos 2^j\pi x|`$. That for 1022 points has modulus $`|\cos\pi x|\,\mathrm{Dk}(2x)`$, where $\mathrm{Dk}(y)=|\sin 511\pi y/(511\sin\pi y)|$. For $`0<y\le\frac{1}{2}`$ we need

```math
\mathrm{Dk}(y)\le e^{-\pi^2\Theta/2},\qquad\text{where }\Theta=\Vert y\Vert^2+\Vert 2y\Vert^2+\Vert 4y\Vert^2\le\min(21y^2,\tfrac{3}{4}).
```

We have $\mathrm{Dk}(y)\le 1/(1022y)$. For $y\ge 0.04$ this is below $`0.0245<e^{-3\pi^2/8}`$, and for $1/511\le y\le 0.04$ it is at most $`\frac{1}{2}<e^{-0.17}`$. For $y\le 1/511$, use $`\mathrm{Dk}(y)=\mathrm{avg}_{|j|\le 255}\cos 2\pi jy\le 1-8\cdot 21760y^2\le e^{-104y^2}`$.

*Box conditions.* The first intervals of (B1) lie in $[0,q)$, inside the fibers of $\mathrm{Power2Round}$, and the others lie inside the fibers of Hi. Condition (B2) follows from $`\gamma_2+\tau E_0<q/2`$. If the cell of $D$ is nonempty, then $`w=\mathrm{Hi}(v^{*}-ce)`$ for some $e$ in range, so $`w=\mathrm{UseHint}(h,v^{*})`$ by Lemma 9(e). Hence $(\tilde{c},D)$ and $(rk,\Sigma)$ determine each other, and (B3) follows by counting pairs $(z',h)$.

*The reference.* Since $Az-ct=Az'-c(t+Ar)$, Lemma 11 gives $`\mathsf{P}_s(\tilde{c},D)=p_z\mathsf{P}_s^c(D)/|\tilde{\mathcal{C}}|`$. Put $\mathsf{Q}=p_z\mathsf{Q}^c/|\tilde{\mathcal{C}}|$ and $`\mathsf{U}_0(t_1)=(N_2/q)^{kn}`$. We have $p_zG_1^{-ln}=(2g)^{-ln}$, and the box of $z$ lies in that of $y$. So the push-forward of $\mathsf{Q}(t_1,\cdot)$ is at most $`\mathsf{U}_0(t_1)/|\tilde{\mathcal{C}}|`$ times a mixture, over $(r,u^{\circ})$, of the distributions of $\mathrm{Hi}(Ay+c(Ar-u^{\circ}))$. Lemma 12 and the triangle inequality show that it is spread.

*The device's loop.* The ratio $p_s/p_z$ is the mean over $c$ of the probability that $A(z-cs_1)-cs_2$ passes the test on Lo. That probability is the mass of the $\nu=0$ measure for the key $-cs$, whose reference has mass $p_X$. ∎

**Theorem 6 (items 1 and 2).** Items 1 and 2 of the main theorem hold for set 87 with the standard verifier and $Q\le 2^{256}$. Here $q_s$ counts keys and requests per seed, $`\varepsilon_{\mathrm{key}}=\varepsilon_{\mathrm{LWE}}`$ is the advantage against Module-LWE with $(k,l,\eta)=(8,7,2)$, and $`\varepsilon_{\mathrm{ker}}`$ is that against Module-SIS with the bound $\zeta'$.

*Proof.* We have $Z_V+\tau B=731{,}527\le\zeta-\beta=769{,}417$, so all of Lemma 10 applies. Lemma 12 gives $`\bar{\chi}<2^{-6143}`$, so $`\varepsilon_{\mathrm{prog}}\le 5Q^2\bar{\chi}^{1/4}<2^{-1021}`$ and $`R_0^2\sqrt{\bar{\chi}}<2^{-2559}`$. For a device that names the first failing coefficient (Lemma 11), the factor 5 becomes 126, and $`\varepsilon_{\mathrm{prog}}<2^{-1016}`$. Item 1 is then Theorems 1 to 3, with Lemmas 10 to 13.

Item 2 is Theorems 4 and 5, with Lemmas 13(b) and 15. Each of the three distances has four exceptional fractions of matrices. Take $\alpha_1=2^{-21}$ for $`\bar{e}_1`$, and $2^{-25}$ for the other eleven. Outside a further fraction $2^{-100}$, we have $\chi\le 2^{100}\bar{\chi}$. These fractions sum to less than $2^{-20}$, and Section H evaluates the bound numerically. ∎

### A host that forgets

A host that is restored from a backup may not know that it has already used a shifted key, and may ask for a second signature under it. The cure is the one that deterministic signatures use for their nonces: derive the shift from everything that the message will cover. A rerun then either repeats the same bytes or uses an unrelated shift.

A *draft* is a transaction that the host prepares. The host derives a draft's randomness from three values.

- The *host secret* $x_h=F(\mathrm{host};\mathrm{seed},pid,id)$ is a 64-byte string that the device exports with each $t$. A draft uses that of its first spend key. A draft with only outputs uses that of a dedicated $id$, which counts in $N$.
- The string $\kappa_h$ is fixed for each draft. It may be random, or even empty.
- The string In is an injective encoding of $pid$, dom, the $ak$ of all spend keys, which actions are outputs, the versions of the signer and of the host, and everything that the messages cover except the $rk$.

For action $a$ and a counter ctr, the host takes $\theta$, the salt and any throwaway seed as disjoint parts of

```math
F(\mathrm{draft};x_h,\kappa_h,\mathrm{In},a,\mathrm{ctr}).
```

We call these five arguments a *tuple*. The counter starts at 0. It advances only when Rand hits its cap, or when a reply that the host has checked fails Acc or is $\bot$ after $L$ trials. A lost or garbled reply leaves it where it is.

**Proposition 7 (rollback-safe host).** Let the host work as above. Let devices add no entropy, and answer exactly the request sent, under the signer version named in it. Let distinct keys have distinct $ak$, and let each message be a fixed function of In, $a$ and the $rk$ of the same $(x_h,\kappa_h,\mathrm{In},\mathrm{ctr})$. For (b) and (c), let repeated tuples occur in the same pattern under both values of the challenger's bit.

(a) Under any loss, rollback or cloning of host and devices, each tuple's $r$ meets one reply, equal $(x_h,\kappa_h,\mathrm{In})$ give equal published keys and signatures, and the bound on host forgery is unchanged.

(b) If each new $\kappa_h$ is 512 truly random bits, then item 2 holds with 17 in place of 13.

(c) If $\kappa_h$ is arbitrary (known, repeated or empty), then item 2 holds with the added term $`5q_F\sqrt{N}\,2^{-\lambda_s/2}`$, against an adversary that holds every $(\rho',K_0)$, but no seed and no $x_h$ of a challenged draft.

*Proof.* (a) The values $r$, $rk$, $tr$, the salt and the message are functions of the tuple. The reply is a function of the seed and the request, and the path of ctr is a function of the tuples and replies. After the first hop of Lemma 13(a), the $x_h$ of distinct keys are uniform strings, independent of each other and of all keys and masks, so they are no help to a forger.

In (b) and (c), a repeated tuple returns known bytes and can be dropped. So it suffices to make the values of distinct tuples independent and uniform. In (b), one more hop of Lemma 13 for each bit does this, over the at most $q_c$ strings $\kappa_h$. In (c), hop over the at most $N$ seeds, and then over the at most $N$ strings $x_h$. For both bits this costs $4q_F\sqrt{N}(2^{-\lambda_s/2}+2^{-256})$, and equal strings cost $2N^22^{-\lambda_s}$. The sum is below the stated term for $`N<2^{64}`$ and $256\le\lambda_s\le 384$. ∎

The device really must answer the request that was sent, because $\tilde{c}$ binds neither the salt nor the signer version. If a bit of the salt flips in transit, the reply still passes the host's check, and a rerun gives a second signature under the same $rk$. A 16-byte echo in the reply catches this: a hash of $(ver,\mathrm{request},\tilde{c})$, keyed by an exported secret. The host can compute the echo itself, so a forger gains nothing from it.

The two choices of $\kappa_h$ have different merits. With a random one, losing it only starts a new draft, and a failed generator falls back to case (c). Two runs of one draft then reveal one bit, whether their keys and signatures repeat. With an empty one, the keys and signatures are a function of the seed and In, so nothing is stored and that bit is gone. But anyone who holds In, and either the seed or $x_h$, can recompute $r$ and link the action. That includes a former host of the key, who cannot be revoked. The added term of (c) also becomes vacuous near $q_F=2^{110.7}$, for $2^{30}$ keys in P1. Two runs of one draft can tell the choices apart, so the network fixes one.

The spend proof still uses its own fresh randomness. Running one draft twice produces two proofs, each contributing its own simulation error. If a host derives this randomness as well, it has to derive it from the proof's full statement and witness along with the tuple, so that the same randomness is never used for two witnesses.

If each message covers the $rk$ of all actions, as a shared sighash does, then one failure redraws them all. If each covers only its own $rk$, each action can have its own counter. Either way, deriving the shift means that $rk$ is fixed only after the rest of the draft, though still before signing. The proposition does not cover two hosts whose messages cover each other's $rk$, since one host's redraw then changes the other's message under an unchanged tuple.

### Binding an action to its note

The shifted key commits to no note. So if the sighash does not list the notes, a host could have an action approved for one note and then prove another behind it. A tag supplies the binding. (A ledger needs no tag if its sighash lists the notes and enters the statement of the proof. The sighash is public, so that list must hide the notes as the tags do.)

**Proposition 8 (note tag).** Let each action publish $\mathrm{tag}=H_g(\mathrm{type},cm,\theta_g)$, of 32 bytes (48 in P2). The type is spend or output, $cm$ is the note commitment, and $\theta_g$ is 512 fresh bits that are hashed last. Let the sighash cover the ordered list of tags and of digests of the $rk$. Let each action's proof open its tag to its own type and note, and open a spent note to the $ak$ of Section A. Let the device recompute the sighash, show the tags that are opened to it, and approve $(\mathrm{sighash},a)$ only if tag $a$ was opened as a spend under its own $ak$.

(a) Barring host forgery and collisions in $H_g$, $cm$ or the sighash, an accepted action that spends a note of an uncorrupted key spends the note shown. Every action opened in that approval has the type and note shown.

(b) If $H_g$ is a further domain of $F$, and the challenger returns the tag with $rk$, then item 2 is unchanged.

*Proof.* (a) Extract the witnesses. By Theorem 3(a), the pair $(\mathrm{sighash},a)$ was approved for that key. The sighash fixes the list of tags, and an extracted opening that differs from a shown one is a collision.

(b) The $\theta_g$ join the hop over the salts in Lemma 13(b), in a domain of their own, and the tags become uniform strings. The probability of equal strings grows by $q_c^22^{-512}$, which the constant absorbs. ∎

The circuit evaluates $H_g$. So once the proofs are simulated, (b) amounts to assuming that the concrete hash hides its input. We leave aside how a device should display change, values and unopened actions.

The tag fits with Proposition 7. If $\theta_g$ is fresh, the tags are simply part of In. To derive it instead, replace the tags in In by the ordered list of pairs $(\mathrm{type},cm)$, take $\theta_g$ as a further disjoint part of $F(\mathrm{draft};x_h,\kappa_h,\mathrm{In},a,\mathrm{ctr})$, and let messages also read the tags of the same $(x_h,\kappa_h,\mathrm{In},\mathrm{ctr})$. Tags are then functions of the tuple, so Proposition 7(a) holds as proved. The hops of 7(b) and 7(c) make the $\theta_g$ of distinct tuples independent and uniform, so 8(b) applies.

It is not enough to derive $\theta_g$ from $(x_h,\kappa_h,\mathrm{type},cm)$ alone. With a repeated or empty $\kappa_h$, two different drafts that spend one note would show the same tag, and a holder of $x_h$ could match tags from $cm$ alone.

## H. Parameters, costs and code

### The window for the shift

Undoing the shift needs $Z_V+\tau B\le\zeta$, which means $B\le 4089$ in both sets. Theorem 2 needs room for a secret as well, and lowers this to 4087 in set 87 and 4085 in set 65. From the other side, the first summand of top needs $N_1^{ln}$ to exceed $`|T|^{kn}L_{\mathrm{A}}`$. At $B=3456$ there are 2,382 bits to spare, against $`\log_2L_{\mathrm{A}}=949.5`$: about 490 bits for the wider range of $z'$, and 460 for the hints. Since $2B=27\cdot 2^8$, the range check on $r$ reads only the top five of 13 bits.

The table shows how far the extracted vector can reach in set 87.

| Part of the vector | ML-DSA's own reduction | Theorem 1 | Theorem 2 |
| --- | --- | --- | --- |
| $x_1$ | 524,167 | 731,527 | 731,647 |
| $x_2$, without a hint | 507,648 | 507,528 | 507,648 |
| $x_2$, with a hint | 769,537 | 769,417 | 769,537 |

All entries are within $\zeta$. So the lattice problems are those of ML-DSA-87, whose [core-SVP estimates](../../conventions.md#lattices) have BKZ block sizes 863 for LWE, 909 for SIS at the bound $\zeta$, and 868 for SIS at the bound $\zeta'$ that strong unforgeability needs. For ML-DSA-65 they are 624, 638 and 602.

We pick the cap $`Z_{\mathrm{max}}`$ to make $`Z_{\mathrm{max}}+\tau B+\beta=\gamma_1-\beta-1`$ hold. Suppose a validator additionally checks $`|z'|\le Z_{\mathrm{max}}`$, a test that honest signatures pass. Then the first row drops to 524,047 and 524,167, and the extracted vector lies inside ML-DSA's own box. Even then there is no reduction to ML-DSA itself, because the forger chooses $e$ among many witnesses and may make it depend on $c$.

### The bound on forgery

The terms of item 1 are evaluated by [a script](../../code/keys/stock-verifier-key-shift/bounds/costs.py). Profile P2 moves its first two limits, from collisions and from seeds, further out. For $Q=2^{128}$, $2^{30}$ keys and $q_s=2^{64}$, the 384-bit seeds of P2 yield a seed term of $2^{-93}$, while the term in $q_s$ is $2^{-154}$.

The next limit is the number of challenges, $`|B_{\tau}|\approx 2^{257}`$. Grover's search for a fixed challenge makes $`\varepsilon_{\mathrm{ST}}`$ at least of order $`Q^2/|B_{\tau}|`$. With the factor $N=2^{30}$, Theorem 1 is then vacuous near $Q=2^{113}$. So P2 needs Theorem 2, whose factor of 8 moves this limit to about $2^{127}$.

It is open whether Theorem 2 has an adaptive form with a constant loss, and whether the factor $N$ on $`\varepsilon_{\mathrm{LWE}}`$ can be removed. For a closely related signer, Appendix E of [signing and proving in either order](either-order-signing.md) gives an adaptive form whose loss is linear in the number of keys that the corrupted devices can hold.

The limits above take the reductions to run in time about $Q$, as they do with an oracle of their own and with memory that can be read in superposition (Section A). To see what rests on that, model $`\varepsilon_{\mathrm{LWE}}`$ as running time divided by $2^{229}$, the quantum core-SVP cost at block size 863, and keep $N=2^{30}$. Under static corruption, the LWE term of item 1 is then $2^{-68}$ at $Q=2^{127}$. If the reduction simulates the oracles by $4Q^2$ multiplications, each counted as one operation, that term reaches 1 at $Q=2^{96.5}$, or at $2^{98}$ under adaptive corruption. If it passes over all programmed points at every query, with $2^{64}$ signatures per key, the static term reaches 1 at $2^{101}$. These figures lie beyond the $2^{85}$ of P1, but short of the aim of P2.

P2 also needs 48 bytes for $ak$, the tag and the circuit's digest of $rk$, from hashes whose inner state is no narrower. Our circuit computes them by BLAKE3 chains with 32-byte chaining values, in a proof sized for P1. So the costs below are for P1 only.

The theorems can also be read for one fixed matrix, with the assumptions made for that matrix. Outside a fraction $2^{-256}$ of matrices we have $\chi(A)\le 2^{256}\bar{\chi}$, and $`\varepsilon_{\mathrm{prog}}`$ in set 87 is then still below $2^{-957}$, for $Q\le 2^{256}$.

### The bound on linking

[A script](../../code/keys/stock-verifier-key-shift/bounds/bounds.py) evaluates Theorem 5 in double precision. It tabulates all 16,368 cosets of Lemma 4, which gives $M(256)=38.7$ and $M(196)=91.9$. It uses moments up to $p=12$, the thresholds 64, 128, 160 and 200 in Lemma 5, and at most seven steps in Lemma 8. The table gives $\log_2$ of each part for set 87, and of the whole bound for $N'=2^{64}$ with the fractions of Theorem 6.

| Distance | $d_1,d_2,d_0$ | low | cut | mid | top | Bound |
| --- | --- | --- | --- | --- | --- | --- |
| $`\bar{e}_1`$ | 3, 32, 2 | −162.4 | −254.3 | −407.1 | −581.6 | −141.4 |
| $`\bar{e}_U`$ | 3, 20, 2 | −193.5 | −328.4 | −511.3 | −705.0 | −168.5 |
| $`\bar{e}_X`$ | 4, 20, 2 | −258.1 | −328.5 | −656.6 | −742.4 | −233.1 |

Since $`\varepsilon_H<2^{-2690}`$, Theorem 4 bounds the advantage per attempt by about $`2\bar{e}_1`$, or $2^{-140.4}$. Item 2 rounds this up to $2^{-140}$.

So the figure is set by frequencies on just a few slots, and the entropy count has room to spare. The low part does not grow with the number of keys, and the bound is the same for $2^{30}$ keys as for $2^{64}$. By $2^{128}$ keys the other parts have taken over, and it is $2^{-100}$.

Averaged over the matrix, the bound for $2^{30}$ keys is $2^{-161}$. Markov's inequality trades this against the exceptional fraction. With the thresholds $d_0,d_1,d_2$ chosen afresh for each case, outside fractions $2^{-40}$, $2^{-64}$ and $2^{-90}$, the bound is $2^{-120}$, $2^{-102}$ and $2^{-77}$. Choosing $`\rho^{*}`$ from among $2^x$ candidates multiplies the fraction by up to $2^x$. Likewise, if someone searches for a key that suits $A$, every key tried counts in $N$.

The bound is still a mean over $H$, ch and the keys, while a network has one $H$ and one ch. In the oracle model that costs little. The part due to $H$ has mean at most $\varepsilon_H$. The keys of Section G are independent of ch, and for each key $e_1$ and $e_X$ come from averages, over the $2^{512}$ digests $\tilde{c}$, of independent values below $2^7$. As in Lemma 2, the bound for $2^{64}$ keys then exceeds its value for uniform challenges by less than $2^{-215}$ in the mean. So by Markov's inequality, the figure $2^{-140}$ stands, as a mean over the keys, for all but a fraction $2^{-64}$ of pairs $(H,\mathrm{ch})$.

Theorem 4 asks more of the oracle model than usual. The adversary reads the whole table of $H$, at $2^{8704}$ points, and Lemma 2 needs the values under each $\mu$ to be pairwise independent. SHAKE256 is a sponge with a capacity of 512 bits. Its indifferentiability from a random oracle says nothing beyond $2^{256}$ queries, and we have no form of Lemma 2 for a sponge.

The bound grows linearly with the number of attempts, to $2^{-100}$ for $2^{40}$ and $2^{-76}$ for $2^{64}$. At $2^{64}$ attempts and $q_F=2^{128}$, the term $\varepsilon_F$ is $2^{-92}$.

Set 65, at $B=4080$, has entropy enough as well, with 1,277 bits to spare against 730. But its matrix has five columns rather than seven, so the factor $q^{-l}$ per slot is far larger, in the low, cut and middle parts alike. Outside a fraction $2^{-20}$ of matrices, our bound per attempt is only $2^{-85}$ for $2^{30}$ keys. For $2^{64}$ keys the cut part has already taken over, and it is $2^{-56}$.

### Two replies

Theorem 5 covers at most one signature, but its form suggests how much further the same shift could go.

**Conjecture (two replies).** A bound of the same form as Theorem 5 holds at $\nu=2$, that is, for a single action with two replies under its $rk$.

The evidence is the factor $`L_{\mathrm{A}}^{\nu}`$ in top. In its first summand, each reply uses about 950 of the 2,382 spare bits of set 87. Two replies leave a margin, and three do not. We expect that after a few replies an adversary with unlimited computation can link.

### Costs

The sizes and rates given below come from [two scripts](../../code/keys/stock-verifier-key-shift/bounds/). Each host time is a median, taken on one core of a Xeon 8375C.

**Bytes.** In the encodings of FIPS 204, $rk$ takes 2,560 bytes and $\Sigma$ takes 4,627. There is little to compress. Treating the coefficients as independent, we estimate the entropy of the pair at 6.9 kB, and the theorems do not cover an entropy coder. An export of $t$ takes 5,888 bytes and a reply 4,320, which is more than the 1–2 kB that we would expect to suit a QR link. A request in [our implementation](../../code/keys/stock-verifier-key-shift/reference/src/shift.rs) takes 165 bytes, of which $tr$ and the salt take 64 each.

**Loops.** On average an attempt needs 20.2 tries and 5.85 trials. In set 65 the average is 8.3 trials. In set 87, one reply in a hundred needs at least 25 trials, and an honest device hits the limit of $L$ trials with probability $2^{-2531}$. In that set we estimate that 1.2% of attempts are redrawn: 0.8% for too many hints and the remainder for a response above $`Z_{\mathrm{max}}`$. A run of [20,000 actions](../../code/keys/stock-verifier-key-shift/reference/test.out) produced 247 redraws. It follows that when one sighash covers all the $rk$, about 5% of drafts with four actions are redrawn, as are nearly half of those with fifty. An offline device is able to answer two attempts together, and for one action this lowers the probability of a second trip to about $1.5\cdot 10^{-4}$.

**Time.** [Our portable implementation](../../code/keys/stock-verifier-key-shift/reference/time.out) spends 71 µs on a try and 0.22 ms on Shift plus the check of the reply, for a host total of about 1.7 ms per attempt. The Rust crates `fips204` and `ml-dsa` need 0.29 and 0.35 ms to verify, with the key given as bytes. On [an emulated Cortex-M4](../../code/keys/stock-verifier-key-shift/device/emulate.out) with $A$ in flash, our signer takes 13.3 million cycles on average, 10 kB of RAM and 62 kB of flash. At the 99th percentile it takes 3.7 times as long.

**Faults.** Our signer is deterministic, so a fault during a repeated request can reveal its key, by the differential attack of [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355). Signing twice, comparing the results and checking a hash of $A$ takes 32 million cycles, or 62 million if $A$ is regenerated instead. This is not a complete defense. In our emulated signer, [19 of 8,000 single bit flips](../../code/keys/stock-verifier-key-shift/device/flips.out), over both sets, still gave a wrong reply after two passes, against 1,297 after one. All but one of the 19 were in RAM.

**The circuit.** [Our circuit](../../code/keys/stock-verifier-key-shift/circuit/) targets [the BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md), which measures size in units of the room of one BLAKE3 call. The circuit range-checks $r$ and $e$, applies the transform to $r$ and to $2^{13}t_1+e$, and verifies Rel's equation in each slot. Hashing the key in transformed form spares $t$ a transform. With adders, Rel needs 393 calls, $`H_{ak}(t)`$ 92 and a digest of $rk$ for the statement 40, a total of 525. Any collision in that digest counts toward $`\varepsilon_{\mathrm{cr}}`$. Two calls go to the tag, and a third places the tag and the digest in the statement. [The product lane](../signing/product-lane-signature-proof.md) is a dedicated argument for the ring arithmetic. On it, Rel is 117 calls and the total 249.

The table starts from a filler statement of 503 calls, the size of a payment with two inputs and two outputs and no signature. Each keyed row adds one shifted key and its tag. Every row has a round error of at most $2^{-132}$.

| Proof | Size (calls) | Proving (ms) | Proof (kB) | Verifying (ms) | Hash calls to verify |
| --- | --: | --: | --: | --: | --: |
| No key | 503 | 145 | 66 | 2.3 | 1,131 |
| Adders | 1,031 | 229 | 77 | 7.2 | 1,317 |
| Product lane | 755 | 229 | 77 | 7.5 | 1,300 |

For reference, [verifying an ML-DSA-87 signature inside the proof](../signing/hidden-stock-signatures.md) costs 625 calls with a shared matrix and adders and 256 on the product lane. The first figure is 1,128 minus 503 unsigned, from Section G of that page, which calls the same unit a block. Checking signatures built on [AES](../signing/aes-line-signatures.md), on [a proof of a hash preimage](../signing/one-call-device-signatures.md) or on [a hypertree](../signing/ladder-hypertree-signatures.md) inside the proof costs 168–640 calls. These schemes too publish at most a digest.

### What the scheme leaves out

The scheme offers no [threshold custody](../../goals.md#r12). A shared account could sign with a fixed number of independent shifted keys, but then every action, shared or not, would have to carry that many keys so that all look alike; with two keys that amounts to 14.4 kB and a circuit twice as large. An open question is whether a threshold signer, for instance one of those in [note 000001](../../../000001-threshold-ml-dsa/README.md), can meet G1 with the halved mask.

A batch proof could strip the signatures from a block, but it would evaluate $H$ in a circuit. Theorems 1 to 3 program that oracle, so they would no longer apply.

The device [recomputes what it signs](../../goals.md#r5) only in part, since it checks tags but not $rk$. And a corrupt device has a covert channel to the chain in $z'$.

### Lean and code

The games, the probability bounds, the encodings and every numbered theorem are argued on paper. The [Lean proofs](../../lean/keys/stock-verifier-key-shift/) cover the arithmetic under them, for the Decompose, UseHint and $\mathrm{Power2Round}$ of [note 000014](../../../000014-standards/), which are tested against the code on all residues. They prove Lemma 9; the equation and the norm bounds of Lemma 10 for the vector $(z'-cr,\ ce-u)$, in general and in $R_q$ at the parameters of set 87; the limits on $B$ and the identity for the cap; the two facts under Lemma 11, that halved masks are uniform and that rejection from the box is exact for a fixed challenge; and the inequality in Lemma 4(ii).

The [code](../../code/keys/stock-verifier-key-shift/) has a device and a host written in Rust, a signer for small devices written in C, and the circuit. No component runs in constant time. For each parameter set, 20,000 out of 20,000 actions pass two unmodified ML-DSA verifiers, the ones in the Rust crates `fips204` and `ml-dsa`. The host derives its randomness per action, not per draft, and its tests check that the witness satisfies Rel. The circuit, with the tag, is proved separately. The README records the smaller deviations from Section G.
