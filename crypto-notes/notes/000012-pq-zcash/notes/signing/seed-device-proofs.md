# Spend authority from a small device proof and a one-byte tag

In [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, a *device* that holds the seed approves a spend with a 64-byte curve signature, and an untrusted *host* computer does the proving. Can a device that stores nothing but its seed [do that job](../../04-signing.md) with a hash function alone?

Here the device signs with a small zero-knowledge proof of its own, which shows that it correctly computed four BLAKE3 compressions, or *hash calls*. The host verifies this *device proof* inside the *wallet proof*, which it makes for the whole payment. The device proof is 27 kB long and takes 474 calls to verify, and it never goes on chain.

The interesting part is the security argument. The usual one for such a signature stops working once a circuit verifies it. With two small additions, one of which puts a single byte on chain, we reduce theft to much plainer properties of the two proofs, and the reduction holds for every hash function.

## The idea

The simplest signature of this kind proves "I know the secret keys that hash to this account key", with the message mixed into the Fiat–Shamir challenges. Its usual reduction answers signing queries with simulated proofs, and then extracts the keys from a forgery.

Inside a circuit, both steps are in trouble. Simulating means programming the challenge hash, and a hash that a circuit computes cannot be programmed. And the forgery now has to be extracted from a wallet proof, made by a thief who has been talking to the device. As [Fiore and Nitulescu](https://eprint.iacr.org/2016/112) show, knowledge soundness does not in general extend to provers that have such a signing oracle.

**A second witness removes the programming.** The device proves "I know the keys, *or* I know a preimage of $T$", where the *target* $T$ is a random public constant. Such a preimage is a simulation trapdoor, in the technique of Feige, Lapidot and Shamir. Nobody generates it, though whoever found one could forge proofs. A reduction is free to choose a $T$ whose preimage it knows. It then answers signing queries by running the real prover, on the real hash, with that preimage as its witness. For this the device proof need only be *witness indistinguishable*, meaning that it does not show which witness was used.

**A tag removes the signing oracle.** A reduction that draws the keys itself can play the device, so that it and the thief together form an ordinary algorithm with no oracle. But it gains nothing by extracting keys that it already has, so we give it something else to catch. The statement includes a *tag*, a pseudorandom function (PRF) of the *sighash*, the digest of what the user approved. The first byte of the tag goes on chain. If the device never approved that sighash, a thief can only guess the byte, and is wrong 255 times in 256. An accepted spend with the wrong byte shows anyone who holds the keys that one of the proofs, or the hash, has failed.

One byte is enough, because a thief who guesses it still has to make the proofs. The byte's only job is to turn thefts into visible failures. It misses about one theft in 256, which costs the bound a factor of $256/255$. The tag follows [Bellare and Goldwasser](https://doi.org/10.1007/0-387-34805-0_19), who made a signature from a PRF value and a proof that it is correct. [Zerocash](https://eprint.iacr.org/2014/349), by Ben-Sasson et al., publishes such a value with each spend.

The account key and the tag are two of the four proved calls. The other two derive a *note key* for each of the two notes being spent. From these the host computes the notes' *nullifiers*, the values that mark them as spent.

**The prover must be safe without state.** A device can be reset, cloned or updated, and if our prover uses the same random masks under different challenges, it gives away its keys. So the masks are derived from a secret key, the whole statement, the firmware and fresh randomness. Against faults, the device makes the proof twice and releases it piece by piece, for as long as the two runs agree.

## What we prove

Theorem 1 says that, with $c$ bits of the tag on chain, a note is spent or *burned* (made unspendable) without approval with probability at most

```math
\frac{\mathrm{INT}+\mathrm{WI}+3\,\mathrm{PRF}}{1-2^{-c}}.
```

Here PRF bounds the advantage against a keyed call, and WI is the advantage against witness indistinguishability. INT is the probability of winning an *integrity* game, which has no oracle and no secret. The winner gets a spend accepted with the wrong tag, or of a note that the signed data do not list. The theorem holds for every hash and a uniform $T$, against classical or quantum attackers whose requests to the device are classical. It allows any aggregation of transactions that keeps each one's nullifiers, sighash and tag together.

Proposition 2 then bounds INT by three things: the error in extracting from the wallet proof, hash collisions, and failures of the device proof's *uniqueness*, that is, accepted proofs of wrong tags or note keys.

That leaves two properties of the device proof, uniqueness and witness indistinguishability. We prove them in the classical random-oracle model (Theorem 5 and Lemma 7). With the default parameters, $q$ queries including the verifier's, and $S$ signing sessions, the two advantages sum to at most

```math
\frac{q}{2^{135.5}}+\frac{q^2}{2^{257}}+\frac{7qS+6078S^2}{2^{256}}+\frac{17S}{2^{192}},
```

plus collision and preimage terms. The attacker may reset the device, clone it, and swap its firmware for any other that follows the rules of Section A. The device need not count its signatures. At $2^{64}$ sessions the terms without $q$ come to about $2^{-115}$, and for $q\le 2^{128}$ and $S\le 2^{104}$ the displayed sum stays below $(q+S)/2^{128}$ (Section F).

Both properties also hold against quantum queries to the oracle, with classical requests for sessions (Theorem 7 and Lemma 9). With the default parameters and $2^{64}$ sessions, and again apart from collision and preimage terms, that bound is about $2^{-5}$ at $2^{64}$ queries and reaches 1/2 just short of $2^{66}$. It is vacuous beyond about $2^{75}$ sessions over all accounts.

So with a random oracle, and under the assumptions of Section A, the device proof is an unforgeable signature for a verifier outside a circuit. Inside a circuit the hash is concrete, so uniqueness and witness indistinguishability become assumptions, with these bounds as evidence. Extraction from the wallet proof is [an assumption too](../../07-recursion.md) when proofs are merged recursively.

[Lean](../../lean/signing/seed-device-proofs) checks three steps of the analysis. The first is the counting bound of Lemma 3, with its value for the default set (`mca_sharp`, `mca_std`). The second is the error of a plain round, of a round of Step 2 and of a round of Step 6 in Lemma 4, each by itself (`round_sound_const`, `lane_round`, `pair_round`). The third is the passage from fixed to adaptive challenges in Lemma 7, which takes Lemma 6 as its hypothesis (`adaptive_same`). Lemma 6 itself, and all that concerns the hash, are on paper.

## What it costs

The table compares the device proof with our [ladder hypertree](ladder-hypertree-signatures.md), a stateless hash-based signature that is designed to be verified in a circuit and sized for $2^{64}$ signatures. The payment has two inputs and two outputs. Both schemes put on chain, in the signed data, a 32-byte *input digest*. This is a salted hash of the notes being spent, and it ties the approval to those notes.

The figures come from [our prototype](../../code/signing/seed-device-proofs/), with the device an emulated Cortex-M4 that does not display the payment (Section G). The wallet circuit compares nullifiers on at most 192 bits. At that width, a birthday search with about $2^{96}$ work can burn a note, if the attacker chooses the note and holds the key behind its nullifiers (Section B).

| | Device proof | Ladder hypertree |
| --- | --- | --- |
| On chain, fee data aside | 1-byte tag and a 32-byte input digest | A 32-byte input digest |
| Verifying in the wallet circuit | 474 calls, 2,378 field products and 566 sums of eight products | 640 calls, or 630 with shared roots, as in the next two lines |
| Wallet proof, with error at most $2^{-132}$ per round | 77 kB, in 0.16 s | 78 kB, in 0.19 s |
| Verifying the wallet proof in a circuit | 1,315 calls | 1,345 calls |
| Device time, two runs | 128 million cycles | 249 million, or 295 million with its fingerprint and padding against faults |
| Device RAM | 63 kB | 8.8 kB |
| Reply to the host | 27 kB, in one message | 38 kB |
| Setup on the device | None | 231,000 calls per run |

The two cost the host about the same. The device proof is quicker to make and has no setup, while the hypertree needs a seventh of the memory. Our 63 kB is too much for a secure element, and takes most of a 100 kB microcontroller.

A device proof of a single call, without the tag or the second witness, is cheaper. That is our [preimage-proof signature](one-call-device-signatures.md), which verifies in 258 calls, and signs in 61 million cycles with 19.5 kB of RAM. Theorem 1 does not apply to it.

## Where it stops

The device proof vouches for the note keys, so a forged one could give a note a second nullifier. Thus supply integrity (that no value is created) rests, along with spend authority, on the device proof's soundness and on nobody finding a preimage of $T$. A ledger can instead use only the variant of Section A in which the host derives the note keys. For two more calls in the wallet circuit, supply integrity then no longer depends on the device proof.

The wallet proof can be made only after approval, so we lose [signing and proving in either order](../../goals.md#r6). A payment has at most two inputs, both from one account, and there is no threshold version. Privacy from the host is only computational (Theorem 1(3)).

Barring a collision, a fault in one of the two runs releases only a prefix of the correct proof, provided that it spares the seed, the stored request, the check that compares the runs and, in the second run, the digests that the first one stored (Proposition 3). A single fault on that check can release the seed or a key (Section G). With 256 bits of fresh randomness, the classical random-oracle bound also survives, almost unchanged, a fault that is repeated in both runs and strikes the Merkle tree's digests, the proof-of-work nonce or the choice of openings (Proposition 6). Other repeated faults, faults whose effect depends on a secret, and leaks through power or timing can lose the keys.

## A. The scheme and its games

### The hash

A *call* is one BLAKE3 compression $`H_{\mathsf{t}}(k;M)`$, with a 256-bit key $k$, a 512-bit block $M$ and a 64-bit *tweak* $\mathsf{t}$ in the counter words. The length is 64, and the flags are those of a one-block keyed hash. The value of a call is its first 256 output bits, and $`H_{\mathsf{t}}^{+}`$ denotes all 512. So $`H_{\mathsf{t}}^{+}(k;M)`$ is output block $\mathsf{t}$ of keyed BLAKE3 on the message $M$.

The tweaks fall into disjoint classes.

- The *role tweaks* $\mathsf{ak},\mathsf{tag},\mathsf{mk}$ name the three functions that the device proves.
- *Ledger tweaks* name the host's functions $`H_{\mathsf{pk}}`$, $`H_{\mathsf{nf},e}`$, $`H_{\mathsf{dum}}`$, $\mathrm{Id}$, $\mathrm{Pin}$ and $\mathrm{Sighash}$, and the device's digests of its firmware and its output. A function with a long input chains several calls.
- *Proof tweaks* serve the device proof's Merkle leaves, Merkle nodes and transcript chain. They carry the identifier of a parameter set.
- *Mask tweaks* derive the prover's masks. One more class derives keys from the seed.

We make three assumptions about the fixed function.

- **Pseudorandomness.** $`\mathrm{Adv}_{\mathsf{t}}^{\mathrm{prf}}(U)`$ is the advantage in telling $U$ oracles $`H_{\mathsf{t}}(k_j;\cdot)`$, with independent uniform keys, from $U$ random functions. It is taken at the adversary's query count, up to $2^{64}$ per key.
- **Collision resistance.** $\mathrm{Adv}^{\mathrm{cr}}$ is the probability of finding two different triples $(\mathsf{t},k,M)$, with role or ledger tweaks, that have equal values. The two tweaks may differ. Two inputs with equal values under one of the chained ledger functions also count.
- **Preimage resistance.** $\mathrm{Adv}^{\mathrm{pre}}$ is the probability of finding $(k,M)$ with $`H_{\mathsf{ak}}(k;M)=T`$, for uniform $T$.

The last two let the adversary choose $k$, so they are assumptions on the compression function itself and not on the hash mode. [Luykx, Mennink and Neves](https://eprint.iacr.org/2016/827) study the corresponding function of BLAKE2. Sections D and E further treat the calls at proof and mask tweaks as a random oracle, an assumption that we discuss with the other [hash modes](../systems/hash-modes.md).

### Keys and statement

Account $j$ has four 256-bit keys $(zk,ask,nk,cs)$. The *tag key* $ask$ makes tags, and the *nullifier key* $nk$ makes note keys. The key $zk$ hides these two inside the *account key* $`ak=H_{\mathsf{ak}}(zk;ask\Vert nk)`$, and we put $sk=(zk,ask,nk)$. The *mask key* $cs$ is used only for the prover's masks.

The device reads the four keys from two $H^{+}$ calls, keyed by the seed, on the network and the account index. All our games draw them uniformly and independently. Deriving them from 256-bit seeds adds one PRF advantage, $\mathrm{Adv}^{\mathrm{kdf}}$.

The target $T$ is a uniform public 256-bit string, fixed once for the system and wired into every verifier. So the games are in the common random string model. To avoid a ceremony, take $T=\mathcal{G}(\text{label})$ for a hash $\mathcal{G}$ that no circuit evaluates. If $\mathcal{G}$ is a random oracle independent of $H$, every bound carries over, since a reduction can answer $\mathcal{G}$ itself and put its own $T$ at the label.

A statement is $\mathsf{x}=(ak,m,T,tg,\rho_1,mk_1,\rho_2,mk_2)$. Here $m$ is the sighash and $tg$ its tag, while $\rho_i$ names a note and $mk_i$ is that note's key. Each $\rho_i$ has 512 bits, and every other field has 256. The statement is *true for $sk$* if

```math
ak=H_{\mathsf{ak}}(zk;ask\Vert nk),\quad tg=H_{\mathsf{tag}}(ask;m\Vert T),\quad mk_i=H_{\mathsf{mk}}(nk;\rho_i).
```

The prover's witness is a *trace*, a bit array $x$ that records four calls. Section C defines when a trace is *valid* for $\mathsf{x}$, and it defines the verifier $V(\mathsf{x},\pi)$. Until then we need only three facts from Lemma 1.

- A valid trace contains an $sk$ for which $\mathsf{x}$ is true, or else a preimage of $T$.
- Every $sk$ for which $\mathsf{x}$ is true gives a valid trace $x(sk,\mathsf{x})$.
- A $u$ with $`H_{\mathsf{ak}}(u;0^{512})=T`$ gives one trace $`x^{*}(u)`$ that is valid for every statement.

### Masks and builds

A seed outlives any one program. Programs that derived the same masks but went on to different challenges could reveal the keys between them (Proposition 4), so the masks depend on the program too.

A *build* is a prover program with a 256-bit identifier $\beta_0$. Its inputs are $(\mathsf{x},x,cs,rnd)$, where $rnd$ is 256 bits from the device's generator. It first computes the *mask seeds*

```math
s_0=H(cs;\beta_0\Vert rnd),\qquad s_i=H(s_{i-1};\text{block }i\text{ of }\mathsf{x})
```

over the five blocks of $\mathsf{x}$, each level at its own mask tweak. It reads every mask from disjoint bits of $H^{+}(s_5;0^{512})$, under mask tweaks that act as a counter. Then it runs the prover of Section C. We write $`P_{\beta_0}(\mathsf{x},x;cs,rnd)`$ for its output.

Builds may differ in their parameter set, in how they lay out the masks, and in how they search for the proof's nonce, a small proof of work. A build is *conforming* if it meets two conditions. It uses $cs$ and the $s_i$ nowhere else. And it picks its nonce, or gives up, by a rule that reads only the transcript and the results of trying nonces (in the terms of Section C, the cells at the nonce tweak under the current chain state).

The **build rule** is that two builds with the same $\beta_0$ compute the same function. The verifier never sees $\beta_0$, and the device enforces the rule itself. In each run it recomputes $\beta_0$ as a chain of calls over the 512-bit blocks of its firmware, with the block number in a ledger tweak. The firmware holds all code, tables and parameters. Two different firmwares with one $\beta_0$ give a collision, across two tweaks if their lengths differ and at the last differing input otherwise. The rule then needs only that the firmware determines the function.

The string $rnd$ is latched before the first run. Our games let the adversary choose it, which covers any generator that reads no key, even one whose values repeat or are known. Proposition 6 says what fresh randomness adds.

The signing oracle $\mathrm{Sign}(j,\beta_0,rnd,m,\rho_1,\rho_2)$ forms the statement $\mathsf{x}$ that is true for $sk_j$, and returns $\mathsf{x}$ and $`P_{\beta_0}(\mathsf{x},x(sk_j,\mathsf{x});cs_j,rnd)`$. It is a fixed function of the keys and its arguments. So a reset, clone, restore, rollback or replay is just a repeated query, and a firmware update or another vendor's device is just another $\beta_0$. A *session* is a distinct query, and $S$ is the number of sessions over all $U$ accounts.

### Games on the device proof

In these games $T$ is uniform unless we say otherwise.

**Forgery.** In $\mathrm{FORGE}$, the adversary is given all $ak_j$ and $nk_j$, and Sign. It wins with an account $j$ and an accepted pair $(\mathsf{x},\pi)$ in which $ak=ak_j$ and $m$ is in no query to $j$.

**Uniqueness.** $\mathrm{UNIQ}$ has no oracle and no secret. It asks that accepted statements behave like values of the real functions. The adversary wins with any of the following.

- (a) A wrong value: a key $sk$ and an accepted pair, such that $ak$ is the account key of $sk$ and $\mathsf{x}$ is not true for $sk$.
- (b) Two values for one input: two accepted pairs with equal $ak$, which either have equal $m$ and different tags, or have $`\rho_i=\rho'_{i'}`$ and $`mk_i\ne mk'_{i'}`$.
- (c) Another note's key: an accepted pair and some $(k,\rho)$, with $`mk_i=H_{\mathsf{mk}}(k;\rho)`$ and $\rho\ne\rho_i$.
- (d) One key for two notes: two accepted pairs with $`mk_i=mk'_{i'}`$ and $`\rho_i\ne\rho'_{i'}`$.

In (b) and (d) the two pairs may be equal.

**Witness indistinguishability.** In $\mathrm{WI}$, the adversary chooses $T$, and the keys $cs_j$ and a bit $b$ are hidden. A query $(j,\beta_0,rnd,\mathsf{x},x_0,x_1)$, with both traces valid, returns $`P_{\beta_0}(\mathsf{x},x_b;cs_j,rnd)`$. Queries with equal $(j,\mathsf{x})$ must carry equal traces. The advantage is the difference between the probabilities of output 1 under the two values of $b$.

**Pseudorandom note keys.** In $\mathrm{PR}$, the adversary is given all $ak_j$, Sign and the oracles $`H_{\mathsf{mk}}(nk_j;\cdot)`$. It names $`(j,\rho^{*})`$, with $`\rho^{*}`$ in no query for $j$ to either oracle, and tries to tell $`H_{\mathsf{mk}}(nk_j;\rho^{*})`$ from uniform. A wallet needs those oracles before any spend, in order to sync, detect spends and restore. If the device answers them without approval, PR protects only against parties that cannot reach the device, such as a remote prover.

### The ledger

A *note* under $ak$ is $n=(r,\psi,rest)$, where $rest$ stands for the fields that do not concern us. It has an address, an identifier and a name for the device:

```math
pk=H_{\mathsf{pk}}(r;ak\Vert 0^{256}),\qquad\ell=\mathrm{Id}(pk,\psi,rest),\qquad\rho(n)=\psi\Vert\ell.
```

The identifier $\ell$ is the note commitment, or a hash of the commitment and its position. Time is divided into [epochs](../../05-sets.md), and a note has a different nullifier in each:

```math
nf_e(n)=H_{\mathsf{nf},e}(H_{\mathsf{mk}}(nk;\rho(n));0^{512}).
```

A transaction shows four things. First come the signed data $d$, and we put $m=\mathrm{Sighash}(d)$. They contain the *input digest* $pin$, a salted hash of the identifiers of the notes being spent. Next are a list $\mathcal{E}$ of epochs, and values $`nf_{i,e}`$ for the two inputs $i$ and each $e\in\mathcal{E}$. Last is a $c$-bit string $tg_c$, which lies outside $d$ and outside the transaction identifier.

Consensus is any efficient public predicate $\mathrm{Acc}(L,tx)$ on a ledger $L$ and a transaction. It may involve any aggregation, as long as $d$, $\mathcal{E}$, the nullifiers and $tg_c$ of one transaction can be read together.

Write $`[\cdot]_c`$ for the first $c$ bits, and let the ledger compare nullifiers on their first $\mathsf{w}\le 256$ bits. A transaction *hits* $n$ if $`[nf_{i,e}]_{\mathsf{w}}=[nf_e(n)]_{\mathsf{w}}`$ for some $i$ and $e$. Short nullifiers can collide, so we let $`\mathrm{Adv}_{\mathsf{w}}^{\mathrm{cr}}`$ be the probability of either winning the game of $\mathrm{Adv}^{\mathrm{cr}}$ or finding $e$ and $k\ne k'$ with $`[H_{\mathsf{nf},e}(k;0^{512})]_{\mathsf{w}}=[H_{\mathsf{nf},e}(k';0^{512})]_{\mathsf{w}}`$. For $\mathsf{w}=256$ it is $\mathrm{Adv}^{\mathrm{cr}}$.

A hit compares nullifiers of one epoch. A ledger may instead check a nullifier against those of another epoch, or against note commitments kept in the same set, as [Tachyon](../../01-tachyon.md) does. There any such value that a transaction publishes can burn a note, so agreement with it must count as a hit. Theorem 1 is unchanged. Proposition 2 holds if the wallet proof opens each such value as the output of a ledger function, and if $`\mathrm{Adv}_{\mathsf{w}}^{\mathrm{cr}}`$ also counts agreement on $\mathsf{w}$ bits between a nullifier and an output at another ledger tweak.

The oracle $\mathrm{Approve}(j,\beta_0,rnd,d,\vartheta,n_1,n_2)$ models the user's approval of a payment, with $\vartheta$ the salt. The device computes $\ell_1,\ell_2$ under its own $ak_j$, and refuses unless $pin=\mathrm{Pin}(\vartheta;\ell_1,\ell_2)$. It returns $\mathrm{Sign}(j,\beta_0,rnd,\mathrm{Sighash}(d),\rho(n_1),\rho(n_2))$. If $n_2$ is absent, it takes $\ell_2=0$ and repeats $\rho(n_1)$.

**Theft.** In $\mathrm{THEFT}$, the adversary is given all $ak_j$ and $nk_j$, and Approve. It outputs $(L,tx,j,n)$ such that $\mathrm{Acc}(L,tx)$ holds and $tx$ hits $n$, a note under $ak_j$ with $\ell\ne 0$. It wins if no answered query to $j$ had both the sighash of $tx$ and $`\ell\in\{\ell_1,\ell_2\}`$. This covers spending a note, and also *burning* it, which is publishing its nullifier so that its owner cannot spend it. It covers redirecting a payment as far as $d$ fixes the outputs.

**Integrity.** $\mathrm{INT}$ has no oracle and no secret. The adversary outputs $(L,tx,sk,n)$ such that $\mathrm{Acc}(L,tx)$ holds and $tx$ hits $n$, a note under the account key of $sk$ with $\ell\ne 0$. It wins in either of two cases.

- (a) The tag is wrong: $`tg_c\ne[H_{\mathsf{tag}}(ask;m\Vert T)]_c`$.
- (b) The note is not listed: the adversary also outputs $(d',\vartheta,\ell_1,\ell_2)$ such that $\mathrm{Sighash}(d')=m$, the input digest of $d'$ is $\mathrm{Pin}(\vartheta;\ell_1,\ell_2)$, and $`\ell\notin\{\ell_1,\ell_2\}`$.

### The wallet relation

This is the part of the wallet proof that concerns spend authority. Its public inputs are $\mathcal{E}$, the $`nf_{i,e}`$, $pin$, $m$ and $tg_c$, all read from the transaction, with $pin$ taken from $d$ and $m=\mathrm{Sighash}(d)$. Its witness is $\mathsf{x}$, $\pi$, two notes $n_1,n_2$ under the $ak$ of $\mathsf{x}$, the salt $\vartheta$, and bits $real_i$ that tell real inputs from dummies. It requires that:

- $V(\mathsf{x},\pi)=1$, where $\mathsf{x}$ has the system's $T$, the public $m$ and $\rho_i=\rho(n_i)$;
- $`tg_c=[tg]_c`$;
- $`nf_{i,e}=H_{\mathsf{nf},e}(k_i;0^{512})`$, where $k_i$ is $mk_i$ for a real input, and an output of $`H_{\mathsf{dum}}`$ on witness data for a dummy;
- $pin=\mathrm{Pin}(\vartheta;real_1\ell_1,real_2\ell_2)$.

A transaction with no real input uses throwaway keys. Other kinds of address may share the ledger under the **address rule**: each kind has its own tweak in place of $\mathsf{pk}$, and its relation derives the note key as $`H_{\mathsf{mk}}(\cdot;\rho(n))`$.

**The host-key variant.** In this variant the host holds $nk$, so we give up PR. The address is $`pk=H_{\mathsf{pk}}(r;ak\Vert nk)`$, and the witness also holds $nk$. A real input has $`k_i=H_{\mathsf{mk}}(nk;\rho(n_i))`$, and the fields $\rho_i,mk_i$ of $\mathsf{x}$ are unconstrained. Approve computes addresses with the device's own $nk_j$, and the device proof is unchanged. If the variant shares a ledger with the *main scheme* above, each has its own address tweak.

## B. Theft and faults

### From theft to integrity

The proof uses the thief twice. Run by a reduction that knows every key, it wins INT unless it guesses the tag. Run in a game where the proofs come from the trapdoor and the tags from a random function, it plainly cannot guess better than by luck. The cost of reaching that game is

```math
\delta=\mathrm{Adv}_{\mathsf{ak}}^{\mathrm{prf}}(1)+\mathrm{Adv}^{\mathrm{WI}}+\mathrm{Adv}_{\mathsf{ak}}^{\mathrm{prf}}(U)+\mathrm{Adv}_{\mathsf{tag}}^{\mathrm{prf}}(U),
```

where each advantage is for an adversary that runs the given one, its sessions and the winning test.

**Theorem 1 (common random string, no random oracle).** The following hold for every $H$ and every adversary, classical or quantum, whose signing queries are classical.

- (1) $\mathrm{Adv}^{\mathrm{THEFT}}\le(\mathrm{Adv}^{\mathrm{INT}}+\delta)/(1-2^{-c})$. This holds for the host-key variant too.
- (2) $\mathrm{Adv}^{\mathrm{FORGE}}\le(\mathrm{Adv}^{\mathrm{UNIQ}(a)}+\delta)/(1-2^{-256})$.
- (3) $\mathrm{Adv}^{\mathrm{PR}}\le 2\delta'$, where $\delta'$ is $\delta$ with $\mathsf{mk}$ in place of $\mathsf{tag}$. Also, the adversary has advantage at most $\delta$ in telling its view in FORGE or THEFT from a view that uses no $ask_j$ and has independent uniform tags for distinct pairs $(j,m)$.

*Proof.* (1) Let $p$ be the winning probability, and $`m^{*}`$ the sighash of $tx$. Split the win into two events: $B$, in which some answered query to $j$ has the sighash $`m^{*}`$, and $A$, in which none has. Put $`\phi_j=H_{\mathsf{tag}}(ask_j;\cdot)`$, and let $E$ be the event that the tag is right, $`tg_c=[\phi_j(m^{*}\Vert T)]_c`$.

The INT adversary draws all keys, answers Approve honestly and outputs $(L,tx,sk_j,n)$. On $A$ without $E$, it wins by (a). On $B$ it adds the data of that query, whose list omits $\ell$, and wins by (b). Hence

```math
p\le\mathrm{Adv}^{\mathrm{INT}}+\Pr[A\wedge E].
```

We want to show that $\Pr[A\wedge E]$ is about $2^{-c}\Pr[A]$, so we design a test that measures the difference. Let $\mathcal{D}$ output 1 on $A\wedge E$, output 0 on $A$ without $E$, and otherwise output 1 with probability $2^{-c}$. Then

```math
\Pr[\mathcal{D}]=\Pr[A\wedge E]+2^{-c}(1-\Pr[A]).
```

The test needs only $ak_j$, $nk_j$, the list of queries and one value of $\phi_j$. Now change the real game $`\mathsf{G}_0`$ in four steps, one for each term of $\delta$.

- In $`\mathsf{G}_1`$, $`T=H_{\mathsf{ak}}(u;0^{512})`$ for a uniform $u$ that is used nowhere else. This is one PRF query.
- In $`\mathsf{G}_2`$, every proof is made from $`x^{*}(u)`$. Both traces are valid and determined by $(j,\mathsf{x})$, and only the prover uses $cs_j$, so this is the WI game.
- In $`\mathsf{G}_3`$, each $ak_j$ is uniform, since $zk_j$ now keys just one call.
- In $`\mathsf{G}_4`$, each $\phi_j$ is a random function, since $ask_j$ now appears only as its key.

In $`\mathsf{G}_4`$, on $A$, the test is the first to read $`\phi_j(m^{*}\Vert T)`$, so $\Pr[\mathcal{D}]=2^{-c}$. Therefore $\Pr[A\wedge E]\le 2^{-c}\Pr[A]+\delta$ in the real game, and $p\le\mathrm{Adv}^{\mathrm{INT}}+2^{-c}p+\delta$.

(2) Use the same argument with $c=256$, with no event $B$, and with $(sk_j,(\mathsf{x},\pi))$ as the output for UNIQ(a).

(3) For either challenge bit, move to $`\mathsf{G}_3`$ and then replace each $`H_{\mathsf{mk}}(nk_j;\cdot)`$ by a random function. We may, since $nk_j$ is not revealed and keys nothing else. There the two cases coincide. The last claim is the passage from $`\mathsf{G}_0`$ to $`\mathsf{G}_4`$. $\square$

In every game, every proof is an output of the real prover for the real $H$. Nothing is programmed, so any circuit may verify it. No reduction rewinds the adversary, which may therefore be quantum.

The step to $`\mathsf{G}_1`$ needs a uniform $T$, so the theorem does not cover an arbitrary fixed one. If an adversary can pick $T$ among $n_T$ uniform candidates, each winning probability grows by at most a factor $n_T$, since a reduction can guess the index.

Corruption is static: the adversary makes the keys of corrupt accounts itself. Suppose instead that it may ask for $sk_j$ and $cs_j$ at any time, and must win on an account that it has not opened. The step to $`\mathsf{G}_2`$ then fails, since opened keys do not explain proofs made from the trapdoor. So keep the step to $`\mathsf{G}_1`$, and let $`\mathcal{D}_j`$ be the test that counts $A$ only for wins on account $j$, and that stops and tosses its coin when the adversary asks to open $j$. The excess $\Pr[\mathcal{D}]-2^{-c}$ is the sum over $j$ of the excesses of the $`\mathcal{D}_j`$, and for $`\mathcal{D}_j`$ the last three steps change account $j$ alone. Hence (1) and (2) hold if the last three terms of $\delta$ are taken for one account and multiplied by $U$, for adversaries that run the other accounts' sessions themselves. If opening gives a seed, and so all its accounts, the same split runs over seeds, with $\mathrm{Adv}^{\mathrm{kdf}}$ among the terms that are multiplied. Sections E and F price this split in the random-oracle model.

### From integrity to uniqueness

INT is a game of its own, and double-spend safety and balance do not imply it. But it has no signing oracle, so an ordinary extractor for the wallet proof can be applied to it. The same argument bounds the *supply event*, in which a note gets two keys or a key serves two notes. Precisely, two extracted real inputs, at least one of them of our address kind, have equal $\ell$ and different keys $k$, or have equal keys and different $\rho$.

**Proposition 2 (what INT needs).** Suppose that an extractor, given an oracle-free adversary that outputs accepted transactions, returns witnesses of the wallet relation for them except with probability $`\varepsilon_{\mathrm{ext}}`$. Then

```math
\mathrm{Adv}^{\mathrm{INT}}\le\varepsilon_{\mathrm{ext}}+\mathrm{Adv}^{\mathrm{UNIQ}}+\mathrm{Adv}_{\mathsf{w}}^{\mathrm{cr}},
```

and the same bound holds for the supply event. In the host-key variant, on a ledger without the main scheme, INT needs only case (a) of UNIQ, and the supply event has probability at most $`\varepsilon_{\mathrm{ext}}+\mathrm{Adv}^{\mathrm{cr}}`$.

*Proof.* We follow the nullifier back to the account key. Mark the values in the witness by a prime, put $`mk=H_{\mathsf{mk}}(nk;\rho(n))`$, and exclude collisions. Some input $i$ hits $n$, so $`k'_i=mk`$. A dummy would give equal values under $\mathsf{dum}$ and $\mathsf{mk}$, so the input is real and $`mk'_i=mk`$. Then $`\rho'_i=\rho(n)`$, or else $(\mathsf{x}',\pi')$ wins UNIQ(c). So $`\ell'_i=\ell`$, and hence $pk'=pk$ and $ak'=ak$. (If the witness belongs to another address kind, then by the address rule $pk'=pk$ is a collision across two tweaks.)

In case (a) of INT, $tg'$ differs from the value for $sk$, which wins UNIQ(a). In case (b), $d'=d$, and its input digest opens both to a list with $\ell$ and to a list without it, which is a collision.

For the supply event, equal $\ell$ gives equal $(pk,\psi)$. So the inputs have one address kind, equal $ak$ and equal $\rho$, and different keys win UNIQ(b). Equal keys with different $\rho$ win UNIQ(d), or UNIQ(c) if one input is of another address kind.

In the variant, both keys are explicit values of $`H_{\mathsf{mk}}`$, so equal keys give equal $\rho$. Equal $pk$ gives equal $(ak,nk)$, so equal $\ell$ gives equal keys. $\square$

The variant keeps only the general bounds when it shares a ledger with the main scheme, whose witnesses have no explicit $`H_{\mathsf{mk}}`$ call.

Nothing here is extracted from $\pi$. The adversary and the extractor together play UNIQ against the concrete hash, so the last two terms are taken at their joint cost. The INT adversary in the proof of Theorem 1 also runs the $S$ sessions, which at $S=2^{64}$ takes the time of about $2^{80}$ calls (Section G). For a quantum thief, the extractor must work for quantum provers. If the wallet proof has a simulation trapdoor of its own, $`\varepsilon_{\mathrm{ext}}`$ includes the probability that the adversary uses it.

On chain, $\pi$ and $ak$ are hidden as far as the wallet proof hides its witness. The host sees $ak$ and the released $mk_i$. It can remake the wallet proof from the same $\pi$ as long as $d$ and the $\ell_i$ stay fixed. Fee fields that are left unsigned lie outside the model.

The width $\mathsf{w}$ matters. Our prototype's circuit shows nullifiers for two epochs. It proves that a nullifier has not appeared before by comparing at most 192 bits. Some lookups take all of them from the nullifier. The others take 160 from the nullifier and 32 from a label, another call under the same note key, as in [routed nullifiers](../sets/routed-nullifiers.md). As stated, the proposition covers these only at $\mathsf{w}=160$, where a birthday search takes $2^{80}$ work. But its proof uses $\mathsf{w}$ only to get equal keys, and the circuit checks the labels under $k_i$ too. So it also holds when hits and collisions are defined on all the compared bits, and we write $\mathsf{w}=192$ for that.

At $\mathsf{w}=192$, a birthday search wins the game of $`\mathrm{Adv}_{\mathsf{w}}^{\mathrm{cr}}`$ with $2^{96}$ work, so for that circuit the proposition guarantees at most 96 bits against burning. The quantum search of [Brassard, Høyer and Tapp](https://arxiv.org/abs/quant-ph/9705002) takes about $2^{64}$ queries. Two keys may also agree at any of the 182 places where the circuit's schedule looks up the nullifier of one epoch, which the page on routed nullifiers calls an *era*. The heuristic count in Section 6 of that page then lowers these figures to about $2^{92}$ and $2^{61.5}$, the second below the $2^{64}$ quantum queries that Section F aims for.

The birthday search also wins THEFT against our scheme, for any fixed choice of the 192 bits. The adversary holds $nk_j$ and chooses the note, so it can compute the nullifiers of $2^{96}$ notes under $ak_j$ and of $2^{96}$ dummies. More likely than not, some note and some dummy agree on the compared bits. The adversary then burns that note by using the dummy in an ordinary transaction of its own. Whether the circuit gives more than 96 bits against an attacker who lacks $nk_j$, or cannot choose the note, is open.

That circuit also lets a note be spent from a *checkpoint*, a tree leaf made from $mk$ alone (compare [flat evolving tags](../sets/flat-evolving-tags.md)). This is where the second half of the supply event is used. We do not model how checkpoints are created.

### Two runs and a gate

The device streams its proof to the host, and a fault partway through could change the challenges and leave the masks as they were. So it runs the prover twice, and the first run keeps only digests of what the second should send.

After approval, the device latches, once, $rnd$ and the inputs that it checked and the user approved. It does not read those inputs from the host again. Each run starts from the seed and the latched inputs, and rebuilds the keys, the statement, $\beta_0$, the masks and all tables. The output is cut into *chunks* $B_i$ of 1,024 bytes, the last padded with zeros.

- Run 1 sends nothing. It stores a table with the number of chunks and a digest $`dg_i=\mathrm{Dig}_i(B_i)`$ of each, computed as a chain of 16 calls.
- Run 2 hands each chunk in turn to the *gate*. The gate hashes the very buffer that it is about to send. It sends the $i$-th buffer if $i$ is in range and the digest equals $dg_i$, and otherwise it stops for good.

Starting run 1 before approval would hide half the time, but it would give the host unapproved runs on secrets, which no game counts.

In our *fault model*, the adversary may replace one of the two runs in each session by an efficient program with access to all secrets. A faulty run 1 writes any table. A faulty run 2 hands over any chunks, but does not alter the table. The seed, the latched inputs and the gate are not faulted. A query counts as answered wherever the gate stops, and we call that point the *stop index*.

**Proposition 3 (one faulty run).** Except with probability $\mathrm{Adv}^{\mathrm{cr}}$, every session releases a prefix of its fault-free output. Suppose also that, except with total probability $\eta$, the stop index of every session is an efficient public function of the fault's description and the fault-free output. Then the advantages in THEFT and FORGE with faults exceed their fault-free values by at most $\mathrm{Adv}^{\mathrm{cr}}+\eta$, and the advantage in PR by at most twice that.

*Proof.* If run 2 is clean, each chunk that it hands over is the fault-free one. If run 1 is clean, a sent chunk $`B'_i\ne B_i`$ has $`\mathrm{Dig}_i(B'_i)=\mathrm{Dig}_i(B_i)`$, and an algorithm that draws all keys finds this collision. For the second claim, a fault-free adversary asks for the whole output, computes the stop index and forwards the prefix. $\square$

The hypothesis on $\eta$ is needed, because the place where the gate stops can itself carry a secret. With 27 chunks, the model allows a fault to signal 4.8 bits per session, so 54 sessions can leak a key. A transient fault whose effect depends on a secret, such as a flipped entry in a table with secret indices, has large $\eta$, and repeated glitches of this kind may give the key. In [our preimage-proof signature](one-call-device-signatures.md), when the randomness repeats, faults also leak through the time that the nonce search takes. Whether they do so here is open.

### Why masks must never be reused

The prover of Section C writes its trace into the coefficients of polynomials of degree below $k'$. A proof opens $t$ *columns*, each holding the values of all the polynomials at one point. Each polynomial has $t+1$ random coefficients whose job is to hide these values, which is enough for one proof.

**Proposition 4 (reused masks).** Suppose that outputs made with one parameter set, from one trace $x(sk,\mathsf{x})$ and the same masks in the same positions, open $k'$ distinct columns in all. Then they determine $sk$ by interpolation.

*Proof.* The rows $`W_0,\ldots,W_{31}`$ of Section C are the same polynomials of degree below $k'$ in all these outputs, and their coefficients contain the trace. $\square$

At $t=33$, three proofs with independent challenges open 96 distinct columns on average, against $k'=78$. With the help of the trace's linear constraints, two were enough to recover the tag key from our prototype (Section G). This is the familiar danger of resetting a prover, studied by [Canetti, Goldreich, Goldwasser and Micali](https://eprint.iacr.org/1999/022) and, for non-interactive proofs, by [Abdolmaleki et al.](https://eprint.iacr.org/2026/1036)

So the device may take no input once its masks are fixed. That rules out a late message, a nonce from the host, a nonce search by the host, and a cached prefix of the proof.

When $rnd$ repeats, the same reuse arises from two builds with one identifier. It also arises from one flipped bit in the digest of an unopened leaf, which changes the challenges and can leave the proof valid. This attack on our prover is the differential fault attack on deterministic signatures, which [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355) carry out on lattice schemes. Since the faulty proof can be valid, verifying it before release is no substitute for the gate. Nor is streaming it encrypted under a key that is derived from the seed and released afterward, because a fault-free replay releases the same key.

A fault that is present in both runs passes the gate. If $rnd$ repeats, one output of our prototype with an altered digest bit and one clean output give the tag key (Section G). A defective device and a retry on its clone could produce such a pair. Mixing fresh randomness into the masks removes this case (Proposition 6). [Aranha, Orlandi, Takahashi and Zaverucha](https://eprint.iacr.org/2019/956) analyze that remedy for Fiat–Shamir signatures.

Proposition 6 does not cover faults in both runs on the trace, the masks, the weights or the challenges. A stuck memory bit is such a fault, since the prototype reuses its buffers. A faulty trace is dangerous because the masking argument of Lemma 6 needs a valid one. In [our preimage-proof signature](one-call-device-signatures.md), a single output from an invalid trace, released without a final check, showed from a few to 115 trace bits, by the size of the fault. The prover here could check the final identity before it sends $Y$ in Step 9. The prototype does not, and what that check would achieve is open.

## C. The device proof

The prover writes the four calls as a trace of $2^{16}$ bits. It packs the bits, 64 at a time, into 32 *rows* of field elements. It encodes each row with a Reed–Solomon code, and commits to the columns of the resulting table. Sumchecks then reduce all the constraints on the trace to one linear claim about one random combination of the rows. The prover sends that combination, masked, and the verifier compares it with a few columns.

In each round of those sumchecks, the messages are hidden by one-time *pads*. Suppose that the prover sends $h+p$ in place of $h$. The verifier cannot remove the pad $p$, and does not need to. It carries on with what it was sent, and ends with a claim that is off by a known multiple of $p$. The pads are committed in the rows, beside the trace, so this is still a linear claim about committed data.

### Fields and parameters

We use the fields $`K=\mathbb{F}_2[\xi]/(\xi^{64}+\xi^4+\xi^3+\xi+1)`$ and $F=K[\zeta]/(\zeta^3+\zeta+1)$. Challenges come from $F$, which has size $\mathsf{q}=2^{192}$. A *long word* is an element of $K$, and a *short word* has 32 bits. $\mathrm{Tr}$ is the field trace from $K$ to $`\mathbb{F}_2`$, and $\kappa=1/(\xi^2+1)$.

Put $\mathrm{eq}(r,z)=\prod_b(1+r_b+z_b)$, reading an integer as its binary digits, lowest first. A tilde marks the multilinear extension of a table, $\tilde{f}(r)=\sum_z\mathrm{eq}(r,z)f[z]$.

A parameter set fixes $t$, the number of columns opened; the default is $t=33$. A row then has $k'=t+45$ entries, the table has $N=32t$ columns, and the proof of work has $g=10$ bits. One column is opened in each *stratum*, where stratum $`s<t`$ is the range of indices $[32s,32s+32)$.

The Reed–Solomon code evaluates polynomials at distinct points $`\omega_0,\ldots,\omega_{N-1}`$ of $K$. Polynomials are written in a basis $`\chi_{\mathsf{c}}\in K[X]`$, where $`\chi_{\mathsf{c}}`$ has degree $\mathsf{c}$ and $\chi_0=1$. The proofs use nothing more. The prototype takes Cantor points and the basis of products of subspace polynomials.

### The trace

A call has seven rounds, or 14 half-rounds, and each half-round applies four quarter-rounds side by side to a state of 16 short words. The trace gives a call 16 *slots* of 32 short words: one for its input, one for each half-round and one spare. Within a half-round's slot, each quarter-round has a *lane* of eight words.

Precisely, $x[i][w]$ is word $`w<32`$ of slot $i=16\iota+h$, where $`\iota<4`$ is the call and $`h<16`$. Its bit $l$ is $`x_{i,l,w}`$. In slot $h=0$, words 0 to 15 are the block, and word $`\mathrm{pos}_j`$ is state word $j$, where

```math
\mathrm{pos}=(16,17,18,19,27,24,25,26,22,23,20,21,29,30,31,28).
```

In slots $h=1,\ldots,14$, lane $`j<4`$ holds $(t_1,a_1,c_1,t_2,a_2,c_2,b_2,d_2)$ at words $j,4+j,\ldots,28+j$. The last four are its outputs. It reads its inputs $(a,c,b,d)$ from the words $(a_2,c_2,b_2,d_2)$ of slot $h-1$, at lanes $j-(0,2,1,3)$ for odd $h$ and $j+(0,2,1,3)$ for even $h$, modulo 4. It reads the message words $m_0,m_1$ from slot 0, by BLAKE3's schedule. Two intermediate words are only abbreviations: $d_1=(d\oplus a_1)\ggg 16$ and $b_1=(b\oplus c_1)\ggg 12$, where $\ggg$ is right rotation.

There are three kinds of constraint.

**Additions.** Each lane has six additions modulo $2^{32}$, numbered $`\alpha<6`$ in this order:

```math
t_1=a+b,\quad t_2=a_1+b_1,\quad a_1=t_1+m_0,\quad a_2=t_2+m_1,\quad c_1=c+d_1,\quad c_2=c_1+d_2.
```

The carries of an addition $w_3=w_1+w_2$ need not be stored, since they are $k=w_1\oplus w_2\oplus w_3$. We write the addition as 32 equations $`\mathsf{A}_{\alpha,l}\mathsf{B}_{\alpha,l}=\mathsf{C}_{\alpha,l}`$ on bits. For $`l<31`$, the three are bit $l$ of $w_3\oplus w_2$, bit $l$ of $w_3\oplus w_1$, and $`k_l\oplus k_{l+1}`$. For $l=31$ they are $0$, $0$ and $k_0$.

**Linear words.** In each lane, two short words that are linear in the trace must be zero:

```math
d_2\oplus((d_1\oplus a_2)\ggg 8)=0,\qquad b_2\oplus((b_1\oplus c_2)\ggg 7)=0.
```

**Unit constraints.** These tie the calls to one another and to the statement. A *unit* is a 256-bit string, and call $\iota$ has five. The units $`\mathrm{key}_{\iota}`$ and $`\mathrm{par}_{\iota}`$ are state words 0 to 7 and 8 to 15 of its slot 0; the second holds BLAKE3's constants, the tweak, the length and the flags. The units $`\mathrm{lo}_{\iota}`$ and $`\mathrm{hi}_{\iota}`$ are the halves of the block. Word $j$ of $`\mathrm{out}_{\iota}`$ is the XOR of words $`\mathrm{pos}_j`$ and $`\mathrm{pos}_{j+8}`$ of slot 14.

The *branch bit* $`\mathsf{b}=x_{15,0,0}`$ says which witness is in use. The 17 unit constraints are $`\mathsf{u}_n+\mathsf{p}_n+\mathsf{b}\,\Delta_n=0`$, with $`\mathsf{u}_n`$ read from the trace and with $`\mathsf{p}_n`$ and $\Delta_n$ public.

| $n$ | $`\mathsf{u}_n`$ | $`\mathsf{p}_n`$ | $\Delta_n$ |
| --- | --- | --- | --- |
| 0 | $`\mathrm{par}_0`$ | The parameter words for $\mathsf{ak}$ | $0$ |
| 1 to 3 | $`\mathrm{par}_1`$, $`\mathrm{par}_2`$, $`\mathrm{par}_3`$ | Those for $\mathsf{tag}$, $\mathsf{mk}$, $\mathsf{mk}$ | $`\mathsf{p}_n`$ |
| 4 to 6 | $`\mathrm{lo}_0+\mathrm{key}_1`$, $`\mathrm{hi}_0+\mathrm{key}_2`$, $`\mathrm{key}_2+\mathrm{key}_3`$ | $0$ | $0$ |
| 7 | $`\mathrm{out}_0`$ | $ak$ | $ak+T$ |
| 8 to 10 | $`\mathrm{lo}_1`$, $`\mathrm{hi}_1`$, $`\mathrm{out}_1`$ | $m$, $T$, $tg$ | $`\mathsf{p}_n`$ |
| 11 to 13 | $`\mathrm{lo}_2`$, $`\mathrm{hi}_2`$, $`\mathrm{out}_2`$ | The halves of $\rho_1$, then $mk_1$ | $`\mathsf{p}_n`$ |
| 14 to 16 | $`\mathrm{lo}_3`$, $`\mathrm{hi}_3`$, $`\mathrm{out}_3`$ | The halves of $\rho_2$, then $mk_2$ | $`\mathsf{p}_n`$ |

The trace is *valid* if all three kinds of constraint hold. Apart from the branch bit, the slots $h=15$ are free, and honest provers set them to zero.

Notice that the second witness needs no call of its own. Setting $\mathsf{b}=1$ asks call 0 for the output $T$ in place of $ak$, and asks the other three calls for zero blocks, parameters and outputs. With even BLAKE3's constants zeroed, a computation that is zero throughout is correct. [Arun and Setty](https://eprint.iacr.org/2024/1605) switch off parts of a circuit in this way with Nebula's switchboard (their Construction 3).

**Lemma 1 (valid traces).** In a valid trace with $\mathsf{b}=0$, the statement $\mathsf{x}$ is true for $`(\mathrm{key}_0,\mathrm{lo}_0,\mathrm{hi}_0)`$. In one with $\mathsf{b}=1$, we have $`H_{\mathsf{ak}}(\mathrm{key}_0;\mathrm{lo}_0\Vert\mathrm{hi}_0)=T`$. The traces $x(sk,\mathsf{x})$ and $`x^{*}(u)`$ of Section A exist.

*Proof.* The addition $w_3=w_1+w_2$ holds exactly when $k_0=0$ and, for $`l<31`$, the carry $`k_{l+1}`$ is the majority of bit $l$ of $w_1$, $w_2$ and $k$. That majority is $`(w_1\oplus k)_l(w_2\oplus k)_l\oplus k_l`$. Since $w_1\oplus k=w_3\oplus w_2$ and $w_2\oplus k=w_3\oplus w_1$, these are our 32 equations. So each lane is one quarter-round.

Odd slots keep the state in column order. Even slots, slot 0 included, keep it in diagonal order: lane $j$ holds state words $j$, $8+(j+2)$, $4+(j+1)$ and $12+(j+3)$, with the brackets modulo 4, which is the table $\mathrm{pos}$. So $`\mathrm{out}_{\iota}`$ is the compression of $`(\mathrm{key}_{\iota},\mathrm{par}_{\iota},\mathrm{lo}_{\iota},\mathrm{hi}_{\iota})`$. For $\mathsf{b}=0$, the unit constraints are then the four equations of the statement. For $\mathsf{b}=1$, constraints 0 and 7 give the second claim.

The honest computation is $x(sk,\mathsf{x})$. For $`x^{*}(u)`$, take call 0 on $(u;0^{512})$, zero throughout calls 1 to 3, and $\mathsf{b}=1$. The additions and linear words have no constant term, and every unit constraint but 0 and 7 reads $`\mathsf{u}_n=0`$. $\square$

### The committed rows

The prover commits to 32 rows $W_l\in K^{k'}$, one for each bit position $l$, and to four masking rows $G,D_1,D_2,D_3\in F^{k'}$. A row $f$ stands for the polynomial $`\sum_{\mathsf{c}}f[\mathsf{c}]\chi_{\mathsf{c}}`$. *Column* $`y<N`$ holds the values of all the rows at $\omega_y$. A row over $F$ counts as three over $K$, so a column is 44 long words.

The positions of a row fall into three ranges.

- Positions $0,\ldots,t$ are *hiding*. Random entries here make any $t+1$ values of the polynomial uniform.
- The next 32 are *data*, indexed by $w$. The entry $W_l[w]$ packs bit $l$ of word $w$ from all 64 slots, by the rule $`\mathrm{Tr}(\kappa\xi^iW_l[w])=x_{i,l,w}`$ for $`i<64`$. This is a bijection between $K$ and 64 bits, because the trace form is nondegenerate.
- The last 12 are the *zone*, indexed by $\langle i\rangle$ for $`i<12`$. The zone of $W_l$ holds four pads in $F$. For $`s<4`$, pad number $`n=4l+s<128`$ is $`p_n=\sum_{i<3}\zeta^iW_l\langle 3s+i\rangle`$.

The *masks* are the hiding entries, $G$, the $D_e$ and all the pads. They are uniform, with two exceptions that serve the protocol's two nonlinear steps. The *pad triple* has $`p_{34}=p_{32}p_{33}`$. For $`b<6`$, a *pad pair* has $`p_{69+2b}=p_{68+2b}^{q_b}`$, where $q_b=2^{2^b}$.

To test the rows together, we group them in threes as rows over $F$. Put $`f_j=\sum_{i<3}\zeta^iW_{3j+i}`$ for $`j<11`$, with $`W_{32}=0`$, and put $`f_{11}=G`$.

### The protocol

The verifier keeps a claim $\Gamma\in F$ and a public coefficient $e_n$ for each pad, all starting at 0. As we go, we say what value $\Phi$ the claim should have, as a function of the committed data. The pads contribute $\Pi=\sum_ne_np_n$ to it. The instructions below are addressed to the prover, both sides track $\Gamma$ and the $e_n$, and every challenge that the prover receives is uniform.

Most of the work is done by one kind of round, which halves the length of an inner product $\langle\mathbf{a},\mathbf{b}\rangle$ in $\Phi$. A *plain round* with pads $p,p'$ pairs entries $2i$ and $2i+1$, and computes

```math
h_0=\sum_i\mathbf{a}_{2i}\mathbf{b}_{2i},\qquad h_2=\sum_i(\mathbf{a}_{2i}+\mathbf{a}_{2i+1})(\mathbf{b}_{2i}+\mathbf{b}_{2i+1}).
```

Send $M=h_0+p$ and $M'=h_2+p'$, and receive $r$. Set $\Gamma:=M+r(\Gamma+M')+r^2M'$. *Fold* both vectors at $r$, so that entry $i$ of $\mathbf{a}$ becomes $`\mathbf{a}_{2i}+r(\mathbf{a}_{2i}+\mathbf{a}_{2i+1})`$. Multiply every term of $\Phi$ outside the inner product by $r$, and give $p$ and $p'$ the coefficients $1$ and $r+r^2$.

The protocol opens by committing to the rows and sending three masked combinations of them. These will show that the columns really come from polynomials of low degree.

**Step 0.** Send the $N$ columns, as an oracle. Receive $\gamma_1,\gamma_2,\gamma_3$.

**Step 1.** For $e=1,2,3$, send $`R_e=D_e+\sum_{j<12}\gamma_e^{12-j}f_j\in F^{k'}`$. Receive $\beta$.

Steps 2 to 4 reduce all the constraints to one linear claim about the bits of the trace. View $\mathsf{A},\mathsf{B},\mathsf{C}$ and the linear words as tables indexed by the lane $`(h,\iota,j)\in\{0,1\}^8`$, with zeros for $`h\in\{0,15\}`$. A lane has $6\cdot 32=192$ bit equations, which exactly fill one element of $F$. With $`\nu_{2i+i'}=\zeta^i\xi^{32i'}`$ for $`i<3`$ and $`i'<2`$, put

```math
Q=\sum_{\alpha,l}\nu_{\alpha}\xi^l(\tilde{\mathsf{A}}_{\alpha,l}\tilde{\mathsf{B}}_{\alpha,l}+\tilde{\mathsf{C}}_{\alpha,l}).
```

The additions hold just when $Q$ vanishes on $`\{0,1\}^8`$. So we put $\tau_b=\beta^{2^b}$ for $`b<8`$, and start from $\Phi=\sum_y\mathrm{eq}(\tau,y)Q(y)$, which should be 0.

**Step 2.** This is a sumcheck over the lanes. For each $`b<8`$ in turn, let

```math
g_0+g_1X+g_2X^2=\sum_{y'}\mathrm{eq}(\tau_{>b},y')Q(z_{<b},X,y').
```

Send $`M=g_1+p_{2b}`$ and $`M'=g_2+p_{2b+1}`$, and receive $z_b$. Set $`e_{2b}=\tau_b+z_b`$ and $`e_{2b+1}=\tau_b+z_b^2`$, and add $`e_{2b}M+e_{2b+1}M'`$ to $\Gamma$.

At the end, $`\Phi=Q(z)+\Pi=\langle\mathbf{a},\mathbf{b}\rangle+\mathsf{C}^{*}+\Pi`$. Here $\mathbf{a}$ and $\mathbf{b}$ have the entries $`\nu_{\alpha}\xi^l\tilde{\mathsf{A}}_{\alpha,l}(z)`$ and $`\tilde{\mathsf{B}}_{\alpha,l}(z)`$ at index $32\alpha+l$, and $`\mathsf{C}^{*}=\sum_{\alpha,l}\nu_{\alpha}\xi^l\tilde{\mathsf{C}}_{\alpha,l}(z)`$.

**Step 3.** Run eight plain rounds on $\langle\mathbf{a},\mathbf{b}\rangle$, with pads $`p_{16},\ldots,p_{31}`$ and challenges $r_0,\ldots,r_7$. After six rounds, three entries remain in each vector. Append $`p_{32}`$ to $\mathbf{a}$ and $`p_{33}`$ to $\mathbf{b}$ as the fourth, and set $`e_{34}=1`$ to cancel their product. These two pads will hide the values that are sent next.

**Step 4.** Send the fully folded values $\bar{a}$ and $\bar{b}$, and receive $\theta$. The verifier can multiply them itself, and everything that remains is linear, so the other constraints join here. Let $\mathsf{L}$ be the multilinear extension of the long word made of a lane's two linear words. For a unit with long words $\mathsf{u}^{(0)},\ldots,\mathsf{u}^{(3)}$, put $\varphi(\mathsf{u})=\mathsf{u}^{(0)}+\zeta\mathsf{u}^{(1)}+\zeta^2\mathsf{u}^{(2)}+\beta\mathsf{u}^{(3)}$. Add

```math
\bar{a}\bar{b}+\theta\bar{a}+\theta^2\bar{b}+\theta^4\sum_n\beta^{2n+1}\varphi(\mathsf{p}_n)
```

to $\Gamma$, and set $`e_{32}=\theta r_6r_7`$ and $`e_{33}=\theta^2r_6r_7`$. Now $\Phi=\langle\Lambda,x\rangle+\Pi$, where the public *weights* $\Lambda\in F^{2^{16}}$ are the coefficients of the trace bits in

```math
\Big(\prod_ir_i\Big)\mathsf{C}^{*}+\theta\tilde{\mathbf{a}}(r)+\theta^2\tilde{\mathbf{b}}(r)+\theta^3\mathsf{L}(z)+\theta^4\sum_n\beta^{2n+1}(\varphi(\mathsf{u}_n)+\mathsf{b}\,\varphi(\Delta_n)).
```

In this formula, $\mathbf{a}$ and $\mathbf{b}$ are the vectors of Step 2, extended with zeros to 256 entries.

Steps 5 and 6 turn this claim about bits into a claim about the packed rows.

**Step 5.** Run sixteen plain rounds on $\langle\Lambda,x\rangle$, over $i$, then $l$, then $w$, with pads $`p_{36},\ldots,p_{67}`$ and challenges $v=(v',v'')\in F^6\times F^{10}$. This leaves $\Phi=\tilde{\Lambda}(v)\tilde{x}(v)+\Pi$. Each bit of $x$ is a field trace, and $`\mathrm{Tr}(a)=\sum_{k<64}a^{2^{-k}}`$. So $`\Phi=\sum_{k<64}y_k+\Pi`$, with

```math
y_k=c_k\sum_{l,w}\mathrm{eq}(v'',(l,w))W_l[w]^{2^{-k}},\qquad c_k=\tilde{\Lambda}(v)\sum_i\mathrm{eq}(v',i)(\kappa\xi^i)^{2^{-k}}.
```

The term $y_k$ is linear in the $2^k$-th roots of the entries, and we want the entries themselves. To see the remedy, suppose that there were only $y_0$ and $y_1$. The prover could send $y_1$, which also tells the verifier $y_0$. Squaring is additive in characteristic two, so $y_1^2$ is linear in the entries, and a random combination $y_0+\sigma y_1^2$ joins the two claims. Six such halvings deal with 64 terms. This use of the Frobenius map comes from Soukhanov's [Hashcaster](https://github.com/morgana-proofs/hashcaster), which [Diamond and Posen](https://eprint.iacr.org/2024/504) describe in their Section 1.3.

**Step 6.** For each $`b<6`$ in turn, send $`M=\sum_{i\text{ odd}}y_i+p_{68+2b}`$, and receive $\sigma_b$. Add $M+\sigma_bM^{q_b}$ to $\Gamma$, and set $`e_{68+2b}=1`$ and $`e_{69+2b}=\sigma_b`$. Replace the list of the $y_i$ by the list of $`y_{2i}+\sigma_by_{2i+1}^{q_b}`$. For each $k$ whose bit $b$ is set, replace $c_k$ by $\sigma_bc_k^{q_b}$.

Term $k$ has then been raised to the power $2^k$. So at the end $\Phi=\sum_l\langle\Omega_l,W_l\rangle$, where the weights $\Omega_l$ are zero on hiding positions, and on data and zone they are

```math
\Omega_l[w]=\sum_kc_k\,\mathrm{eq}(v'',(l,w))^{2^k},\qquad\Omega_l\langle 3s+i\rangle=\zeta^ie_{4l+s}.
```

Note that $e_n=0$ for $n\ge 80$. The masking argument of Lemma 6 uses some of these spare pads.

Steps 7 to 9 fold the 32 rows into one, and send it masked by $G$. Step 10 checks it against the columns.

**Step 7.** Run five plain rounds over $l$, with pads $G\langle 0\rangle,\ldots,G\langle 9\rangle$ and challenges $u_0,\ldots,u_4$. Then $`\Phi=\langle\Omega^{*},W^{*}\rangle+\langle\Xi,G\rangle`$, where $`W^{*}=\sum_l\mathrm{eq}(u,l)W_l`$, likewise $`\Omega^{*}`$, and $\Xi$ holds the coefficients of the ten pads.

**Step 8.** Send the cross terms $`\epsilon_0=\langle\Xi,W^{*}\rangle`$ and $`\epsilon_2=\langle\Omega^{*},G\rangle`$, and receive $\lambda$. Set $\Gamma:=\epsilon_0+\lambda\Gamma+\lambda^2\epsilon_2$. Now $`\Phi=\langle\Xi+\lambda\Omega^{*},W^{*}+\lambda G\rangle`$.

**Step 9.** Send $`Y=W^{*}+\lambda G\in F^{k'}`$. Add the zone part of $`\langle\Xi+\lambda\Omega^{*},Y\rangle`$ to $\Gamma$, which leaves a claim about the data part. Run five plain rounds on that part, without pads, with challenges $u'$. The verifier checks the final identity $\Gamma=\lambda\tilde{\Omega}(u,u')\tilde{Y}(u')$, where both extensions are over the data positions.

**Step 10.** Send a 64-bit nonce. Receive, from disjoint bits, $g$ bits that must be zero, one index $y_s$ in each stratum, and $\mu\in F$. For each $y=y_s$, the verifier reads column $y$. It checks that $Y+\sum_e\mu^eR_e$, evaluated at $\omega_y$, equals

```math
W^{*}+\lambda G+\sum_e\mu^e\Big(D_e+\sum_j\gamma_e^{12-j}f_j\Big)
```

computed from the column.

The prover computes all the weights itself. Of the data weights $\Omega_l[w]$, the verifier needs only the one value $\tilde{\Omega}(u,u')$. It gets this by applying Step 6's rule for lists to the 64 terms

```math
c_k\prod_{b<10}\big(1+v''_b+(u,u')_b^{2^{-k}}\big),
```

with the $c_k$ of Step 5, and with roots taken in $F$, where they are unique. The rule turns term $k$ into $`c_k\,\mathrm{eq}((u,u'),(v'')^{2^k})`$ with the final $c_k$, and these sum to $\tilde{\Omega}(u,u')$.

### Removing the interaction

A call absorbs three 256-bit strings, one as its key and two as its block, so the Merkle tree is ternary.

**Leaves.** The digest of column $y$ is a chain of five calls, at tweaks $(y,0),\ldots,(y,4)$. The first takes long words 0 to 11 as its key and block. Each later one takes the previous value as its key, and the next 8 long words as its block. There is no salt.

**Nodes.** Each group of 8 digests is hashed in the triples $(0,1,4)$, $(2,3,5)$ and $(6,7,0^{256})$, and the three results are hashed to the group's root. Each node has its own tweak. The tree stops there, and the commitment is the *cap*, the list of $N/8$ roots. The verifier takes the third input of the last triple as a sibling like any other, and does not compare it with zero. Two openings of one column still give a collision.

**Challenges.** The *transcript chain* starts from a constant that encodes the parameters. It absorbs $\mathsf{x}$, the cap and each message in zero-padded blocks, with its state as the key and a counter as the tweak. A challenge is the first 192 bits of the state. Step 0 needs more bits, and reads two more calls on the same input at sibling tweaks; Step 10 reads one more. A chain input together with its siblings is one *cell*, and any other call is a cell by itself. The prover tries at most $2^{17}$ nonces.

**Openings.** To open a column, the device sends its 32 entries from the $W_l$ and four sibling digests. The host solves for the entries from $G$ and the $D_e$, using $Y$ and the $R_e$. The verifier treats all 44 long words as data from the prover.

**Lemma 2 (completeness).** For a valid trace, $\Gamma=\Phi$ after every step, and all checks pass once a nonce gives $g$ zero bits. Suppose that $H$ is random at the proof tweaks, that the prover's cells are fresh, and that it tries $2^{17}$ distinct nonces before it gives up, in an order that does not depend on the oracle. Then the probability that no nonce works, or that $\beta\lambda=0$, is

```math
\varepsilon_{\mathrm{c}}\le(1-2^{-10})^{2^{17}}+2/\mathsf{q}<2^{-184}.
```

We count $\beta\lambda=0$ as a failure, so that an implementation may divide by either. The host divides by $\lambda$ when it completes the opened columns.

*Proof.* $Q$ vanishes on Boolean points, so $\Phi$ starts at 0. In Step 2, the sum before round $b$ is $g_0+\tau_b(g_1+g_2)$, and adding $(\tau_b+z_b)g_1+(\tau_b+z_b^2)g_2$ gives the value at $z_b$. In a plain round, the folded product is $h_0+h_1r+h_2r^2$, where $h_1+h_2=\langle\mathbf{a},\mathbf{b}\rangle$. Appending the pad triple adds $`p_{32}p_{33}+p_{34}=0`$.

In Step 4, $`\bar{a}=\tilde{\mathbf{a}}(r)+r_6r_7p_{32}`$ and likewise for $\bar{b}$, while $\mathsf{L}=0$ and $\varphi$ is additive. Step 6 uses the additivity of $a\mapsto a^{q_b}$ and the relation within each pad pair. Steps 8 to 10 are identities. $\square$

## D. Knowledge soundness

We want to recover a valid trace from an accepted proof. Any $k'$ columns determine a set of rows by interpolation, so a cheating prover's table may hold a great many candidates. Step 1 makes it choose: almost surely, if many columns agree with the $R_e$, they all come from one set of rows.

If the trace in those rows is invalid, the prover's best hope is to send a wrong $Y$. But a wrong $Y$ fits at most $k'-1$ of those columns, which for the default set is 77 in a table of 1,056. All 33 openings land among them with probability at most $2^{-125.5}$, and the proof of work adds ten bits.

### Singling out the rows

Some columns may be *erased*, which will mean that the extractor cannot find them among the hash calls. Each of the others gives a value to every $f_j$ and $D_e$. We say that $f_j$ has *low degree* on a set of indices $y$ if one polynomial of degree below $k'$ takes these values at the $\omega_y$. For a message $R=(R_1,R_2,R_3)$, let $\Sigma$ be the set of unerased indices at which all three equations of Step 1 hold. Our count follows Lemma 4.1 and Theorem 4.2 of [Jo](https://eprint.iacr.org/2026/1432), who treats a combination of two rows.

**Lemma 3 (counting).** Fix the columns, some of them erased, and an integer $a_0\ge k'-1$. Consider the event that, for some $R$, we have $|\Sigma|>a_0$ and some $f_j$ does not have low degree on $\Sigma$. Its probability over $\gamma_1,\gamma_2,\gamma_3$ is at most

```math
\varepsilon_1=\binom{N}{k'+1}\Big(\frac{12}{\mathsf{q}}\Big)^3\Big/\max\Big(1,\binom{a_0}{k'}\Big).
```

*Proof.* Call a set of unerased indices *bad* for $f_j$ if $f_j$ does not have low degree on it. On $k'+1$ indices, low degree is a single linear check $\mathsf{h}$. Say that such a set *passes* if it is bad for some $f_j$, and yet $\mathsf{h}(D_e)+\sum_j\gamma_e^{12-j}\mathsf{h}(f_j)=0$ for all three $e$. These polynomials are nonconstant and have degree at most 12, so a given set passes with probability at most $(12/\mathsf{q})^3$.

Next, a bad set of size $A$ has at least $\binom{A-1}{k'}$ bad subsets of size $k'+1$. This is clear for $A=k'+1$, the least possible size. For larger $A$, at most one point can be removed to leave a set that is not bad. If two could, the two interpolants would agree on $A-2\ge k'$ points, so they would coincide and fit the whole set. Now apply induction to $A-1$ of the bad sets that omit one point. Each subset of size $k'+1$ lies in at most $A-k'-1$ of them, and $(A-1)\binom{A-2}{k'}/(A-k'-1)=\binom{A-1}{k'}$.

In the event of the lemma, all these subsets of $\Sigma$ pass. Apply Markov's inequality to the number of passing sets. $\square$

The default set has $a_0=k'-1$, so there the lemma is a plain union bound, over about $2^{401}$ sets. We can afford that because each of the three combinations contributes a factor of about $2^{-188}$.

### One challenge at a time

Under Fiat–Shamir a prover can retry any challenge, so we bound its luck round by round. If a set has at most $a_0$ columns, $a_s$ of them in stratum $s$, then all $t$ openings land in it with probability $`\prod_{s<t}(a_s/32)`$. Let $\mathcal{P}(a_0)$ be the largest such probability, which the most even split attains. The *round error* is

```math
\varepsilon=\max\big(\varepsilon_1,\ 255/\mathsf{q},\ 2^{-g}(\mathcal{P}(a_0)+3/\mathsf{q})\big).
```

**Lemma 4 (round-by-round knowledge).** Every transcript prefix that ends in a prover message has a set of *lucky* next challenges, of density at most $\varepsilon$, with the following property. If an accepted transcript opens no erased column and has no lucky challenge, then $|\Sigma|>a_0$, and interpolating the rows on $\Sigma$ gives a valid trace.

Notice that the verifier never checks the pad triple or the pad pairs. By breaking their relations, a prover can cancel one particular error in its claim. But it must choose that error with its rows, and a plain round makes any fixed error as hard to reach as zero.

*Proof.* The lucky $\gamma$ are those in the event of Lemma 3. Suppose that $\gamma$ is not lucky. If $|\Sigma|\le a_0$, no other challenge is lucky until Step 10. Otherwise every $f_j$ has low degree on $\Sigma$. The Lagrange weights lie in $K$, so each $W_l$ interpolates to a row over $K$. This fixes the trace $x$, all the pads and $G$.

Suppose that $x$ is invalid, and fix one constraint that it violates. Evaluate $\Phi$ on these rows, and call $E=\Gamma+\Phi$ the *error*. In each round, let $\epsilon$ and $\epsilon'$ be the differences between the messages sent and those prescribed. We follow the violation through the protocol, and the lucky challenges are the few at which we lose it.

*If an addition fails,* some $Q(y)$ is nonzero, because the $`\nu_{\alpha}\xi^l`$ are a basis of $F$ over $`\mathbb{F}_2`$. So the first error $\sum_y\mathrm{eq}(\tau,y)Q(y)$ is a nonzero multilinear polynomial in $\tau$. Its monomials become distinct powers of $\beta$, and it vanishes for at most 255 values. A round of Step 2 and a plain round change a nonzero error $E$ to

```math
E+(\tau_b+z_b)\epsilon+(\tau_b+z_b^2)\epsilon'\qquad\text{and}\qquad\epsilon+r(E+\epsilon')+r^2\epsilon'.
```

The first is a nonzero polynomial in $z_b$, with at most two roots. The second is not constant, so it takes *any* fixed value at most twice. For $r_5$ we avoid the value $`p_{32}p_{33}+p_{34}`$, which the pad triple is about to add to the error, and elsewhere we avoid 0. So $E\ne 0$ on reaching Step 4.

*If a linear word fails,* then $\mathsf{L}\ne 0$. Fixing one variable of a nonzero multilinear polynomial leaves it nonzero, except for at most one value. So we reach Step 4 with $\mathsf{L}(z)\ne 0$.

*If a unit constraint fails,* then $`E_{\mathsf{u}}=\sum_n\beta^{2n+1}\varphi(\mathsf{u}_n+\mathsf{p}_n+\mathsf{b}\Delta_n)`$ is a nonzero polynomial in $\beta$, since the branch bit is fixed before $\beta$. It has at most 34 roots.

*Step 4* changes the error to

```math
E+\bar{a}\bar{b}+(\bar{a}+\epsilon)(\bar{b}+\epsilon')+\theta\epsilon+\theta^2\epsilon'+\theta^3\mathsf{L}(z)+\theta^4E_{\mathsf{u}}.
```

In all three cases this is a nonzero polynomial in $\theta$, with at most four roots.

*Steps 5 and 6.* The rows fix the defects $`d_b=p_{69+2b}+p_{68+2b}^{q_b}`$ of the pad pairs. Put $J_6=0$ and $`J_b=J_{b+1}+d_b^{1/q_b}`$. In Step 5 we avoid 0, except in the last round, where we avoid $J_0$. Suppose that $E\ne J_b$ before round $b$ of Step 6. The new error is $E+\epsilon+\sigma_b(\epsilon^{q_b}+d_b)$. If the bracket is nonzero, just one $\sigma_b$ gives $`J_{b+1}`$. If it is zero, then $\epsilon=d_b^{1/q_b}$, and the new error $E+\epsilon$ differs from $`J_{b+1}`$. So $E\ne 0$ after Step 6.

*Steps 7 to 9.* Step 7 has only plain rounds. Step 8 changes the error to $\epsilon+\lambda E+\lambda^2\epsilon'$, which has at most two roots. If the prover now sends $`Y=W^{*}+\lambda G`$, the claim about the data part is false. It stays false through five plain rounds, and the final identity fails. Any other $Y$ meets $`W^{*}+\lambda G`$ in at most $k'-1\le a_0$ points.

*Step 10.* Let $\Sigma'$ be the part of $\Sigma$ where $Y$ also agrees with the column. In both remaining cases, a small $\Sigma$ and a wrong $Y$, it has at most $a_0$ indices. So all the $y_s$ fall in $\Sigma'$ with probability at most $\mathcal{P}(a_0)$. At an unerased index outside it, the check is a nonzero polynomial in $\mu$, with at most three roots. The $g$ bits that must be zero are independent of both events. $\square$

### Extracting from the hash calls

For the rest of this section and in Section E, $H$ at the proof and mask tweaks is a classical random oracle, and one *query* asks for one cell. The role and ledger functions are fixed, and independent of the oracle. Let the verifier make $k_V$ calls, and let a proof have $`n_{\mathsf{t}}`$ leaf, node and chain tweaks. These numbers and $\varepsilon$ are maxima over the parameter sets in use.

The extractor finds the columns in the record of all oracle calls. But the device also makes calls, over 6,000 per session. If we charged $\varepsilon$ for each, as we do for an adversary's, then $2^{64}$ sessions would cost about $2^{-59}$ with the default set. The next lemma reduces this to about $2^{-115}$. The device's challenges belong to its own statements, so for any other statement its calls matter only if they collide with something.

**Lemma 5 (extraction beside honest provers).** Let an adversary and the final verifications make $\bar{q}$ queries, with $S$ honest sessions running in between. Let $\mathcal{F}$ be a set of statements that is fixed independently of the oracle and contains no session's statement. Then the record of all calls yields a valid trace for every accepted output with $\mathsf{x}\in\mathcal{F}$, except with probability at most

```math
\bar{q}\varepsilon+\frac{\bar{q}^2/2+5\bar{q}S+n_{\mathsf{t}}S^2}{2^{256}}.
```

*Proof.* The tweaks of a proof form a tree, with the nonce tweak as its root. Every other tweak has one parent, whose input has a fixed place for the child's value, and no tweak has more than three children.

Sample cells lazily. A *clash* is a new value, at a tweak with a parent, that equals an earlier value at that tweak, or the string in its place in an earlier input of the parent. Each pair of a new cell and such an earlier string clashes with probability $2^{-256}$, so we count the pairs.

- Two of the $\bar{q}$ queries form at most one pair.
- A session has one cell per tweak, apart from its tries of the nonce, which share one key. So a query and a session form at most five pairs: one at the query's tweak, one at its parent and three at its children.
- A session runs without interruption and computes children before parents. So it forms no pair with itself, and at most $`2n_{\mathsf{t}}`$ with another session.

Now suppose that there is no clash. When a cell of the transcript chain is first queried, follow its inputs backward through the record. If this reaches the initial constant, it gives the cell a unique transcript prefix: the statement, the cap, the messages and challenges, and the columns found below the cap. A column is erased if one of its calls is missing. Later calls cannot extend what was read, since filling a gap would be a clash. So from Step 0 on, all cells of one chain see the same columns.

The verifier's calls form such a chain, together with Merkle paths. So each of its challenge cells already had its prefix when first queried, and the columns that it opens are unerased and equal to those read. By Lemma 4, extraction fails only if a cell whose statement is in $\mathcal{F}$ gave a lucky challenge. A session's cells lead back to its own statement, so that cell is one of the $\bar{q}$ queries, each of which is lucky with probability at most $\varepsilon$. $\square$

## E. Witness indistinguishability

### What the verifier sees

For almost any fixed challenges, all that the prover reveals is uniform, apart from relations that the verifier knows anyway. Most of this is one-time padding. The exception is the zone of $G$, which does two jobs: it pads the ten messages of Step 7, and it masks the 12 zone entries of $Y$. With $\epsilon_2$, that makes 23 values to hide behind 12 masks. The spare pads in rows 24 to 31 supply 12 more, provided that the challenges avoid a few degenerate values.

Put $\upsilon=u_3u_4$. The proof below defines two polynomials $\mathsf{d}$ and $\mathsf{d}'$, which depend only on the challenges before $\lambda$. We call the challenges *good* if $\beta$, $r_6r_7$, $\upsilon$, $\lambda$, $\mathsf{d}(\lambda)$ and $\mathsf{d}'(\lambda)$ are all nonzero, and at least two of $u_0,u_1,u_2$ lie outside $K$.

**Lemma 6 (view).** Fix good challenges, any $t+1$ column indices and any valid trace. Over the choice of masks, the following are jointly uniform: $R$, the 72 messages of Steps 2 to 6, the 10 messages of Step 7, $\epsilon_2$, $Y$, and the values of $`W_0,\ldots,W_{31}`$ in those columns. All other messages, and the values of $G$ and the $D_e$ in those columns, are functions of these, the statement and the challenges. Uniform challenges are good except with probability $17/\mathsf{q}$.

*Proof.* *Steps 2 to 6.* These use 72 free pads, namely $`p_0,\ldots,p_{33}`$, then $`p_{36},\ldots,p_{67}`$, and the six $`p_{68+2b}`$. They map bijectively to the 72 messages. Indeed, $\bar{a}$ and $\bar{b}$ determine $`p_{32}`$ and $`p_{33}`$ because $r_6r_7\ne 0$, and every other message is its own pad plus a function of $x$, $`p_{32}`$ and $`p_{33}`$. Fix these pads, along with the unused $`p_{35}`$ and the zones of rows 20 to 23.

*The spare pads.* Three folds in Step 7 turn the zones of rows 24 to 31 into one vector $\varpi$, with

```math
\varpi_i=\sum_{l<8}\mathrm{eq}(u_{<3},l)W_{24+l}\langle i\rangle.
```

The eight entries are uniform in $K$. The $K$-span of their coefficients is $V_3$, where $V_0=K$ and $`V_{i+1}=V_i+u_iV_i`$. If $u_i\notin K$, then $K(u_i)=F$, so the span grows at that step unless it is already $F$. Hence $V_3=F$, and $\varpi$ is uniform in $F^{12}$.

These pads have zero weight, so they do not enter the first three rounds. In each of the last two, $\varpi$ sits in the last row, which enters only $h_2$. So if $M_0,\ldots,M_9$ are the messages of Step 7, only $M_7$ and $M_9$ involve it. Writing "const" for terms already fixed, we have

```math
G\langle i\rangle=M_i+\text{const}+\langle\mathbf{a}^{(i)},\varpi\rangle\quad(i<10),\qquad Y\langle i\rangle=\text{const}+\upsilon\varpi_i+\lambda G\langle i\rangle\quad(i<12).
```

The vectors $\mathbf{a}^{(i)}\in F^{12}$ depend only on the challenges before $\lambda$, and are zero for $i\ne 7,9$.

*Steps 7 to 9.* The map from $\varpi$ and the data and zone of $G$ to the $M_i$, $\epsilon_2$ and the data and zone of $Y$ is affine, from $F^{56}$ to $F^{55}$. It is enough to show that it is onto, so prescribe its value. The data of $Y$ fix the data of $G$. Let $\mathbf{M}$ be the $12\times 12$ matrix whose rows 7 and 9 are $\mathbf{a}^{(7)}$ and $\mathbf{a}^{(9)}$, and whose other rows are zero. With standard basis vectors $`\mathbf{1}_i`$, the equations above become

```math
(\upsilon I+\lambda\mathbf{M})\varpi=\text{const}+\lambda\big(G\langle 10\rangle\mathbf{1}_{10}+G\langle 11\rangle\mathbf{1}_{11}\big).
```

The determinant is $\upsilon^{10}\mathsf{d}(\lambda)$, where $\mathsf{d}$ is the determinant of the block on indices 7 and 9. This has degree at most 2, and $\mathsf{d}(0)=\upsilon^2$. So for good challenges, every choice of $G\langle 10\rangle$ and $G\langle 11\rangle$ gives a solution.

It remains to reach the prescribed $`\epsilon_2=\langle\Omega^{*},G\rangle`$, which we do by varying $G\langle 10\rangle$. Let $\eta'$ solve the system for the right side $`\mathbf{1}_{10}`$. Rows 7 and 9 give $`\lambda\langle\mathbf{a}^{(i)},\eta'\rangle=\upsilon\eta'_i`$, so the slope of $\epsilon_2$ in $G\langle 10\rangle$ is

```math
\Omega^{*}\langle 10\rangle+\upsilon\big(\Omega^{*}\langle 7\rangle\eta'_7+\Omega^{*}\langle 9\rangle\eta'_9\big).
```

Let $\mathsf{d}'(\lambda)$ be this slope times $\mathsf{d}(\lambda)$, so that good challenges make the slope nonzero. We have $`\eta'_{10}=1/\upsilon`$, and $`\eta'_i=0`$ for $i\ne 7,9,10$. By Cramer's rule, $`\upsilon\,\mathsf{d}(\lambda)\eta'_i`$ is $\lambda$ times a polynomial of degree at most 1 for $i=7,9$. So $\mathsf{d}'$ is a polynomial of degree at most 2, and $`\mathsf{d}'(0)=\upsilon^2\Omega^{*}\langle 10\rangle`$.

*The rest* uses masks that have played no part so far. The hiding entries of $W_l$ form a uniform polynomial of degree at most $t$, which has uniform values at $t+1$ points. The hiding entries of $G$ then mask those of $Y$, and $D_e$ masks $R_e$. By Lemma 2, the equation $\Gamma=\Phi$ after Step 8 determines $\epsilon_0$. The later messages of Step 9 are functions of $Y$, and the values of $G$ and the $D_e$ solve a column's four equations.

*The probability.* The weight $`\Omega^{*}\langle 10\rangle=\zeta\sum_l\mathrm{eq}(u,l)e_{4l+3}`$ is multilinear in the five $u_i$. It is a nonzero polynomial if $\sigma_5\ne 0$, because $`e_{79}=\sigma_5`$, and then it vanishes with probability at most $5/\mathsf{q}$. Add $1/\mathsf{q}$ for each of $\beta$, $\sigma_5$ and $\lambda$, and $2/\mathsf{q}$ for each of $r_6r_7$, $\upsilon$, $\mathsf{d}(\lambda)$ and $\mathsf{d}'(\lambda)$. Last, two of $u_0,u_1,u_2$ lie in $K$ with probability at most $`3\cdot 2^{-256}<1/\mathsf{q}`$. $\square$

As a check, [a test](../../code/signing/seed-device-proofs/tests.out) fixes the challenges in our prover and computes the rank of the map from masks to the view. It leaves out the pad triple and the pad pairs, which enter nonlinearly, and with them 8 of the 72 messages. For the rest, with $t+1=34$ columns, the lemma counts 2,249 dimensions over $K$. The test finds that rank, and a smaller one without the spare pads.

### Resets, clones and changes of firmware

A real proof also carries digests of unopened columns, and these have no salt. This is why Lemma 6 allows one column more than a proof opens. Each unopened column, taken by itself, still has uniform values of the $W_l$, so the adversary is unlikely ever to hash it.

**Lemma 7 (resettable WI across builds).** For conforming builds under the build rule, and an adversary with $q$ oracle queries and $S$ sessions,

```math
\mathrm{Adv}^{\mathrm{WI}}\le\frac{17S}{2^{192}}+\frac{2qS+30S^2}{2^{256}}.
```

If instead the adversary supplies conforming firmware, and $\beta_0$ is its digest, add $`2\,\mathrm{Adv}^{\mathrm{cr}}`$.

*Proof.* A repeated signing query returns the same bytes, by the build rule and because $(j,\mathsf{x})$ fixes the trace. A session takes no input after it starts, so we may hand over its whole output at once.

Define an ideal game $I_b$, in which sessions use private values in place of their mask and leaf calls. The mask key and mask seeds are indexed by the paths $(j)$, $(j,\beta_0,rnd)$ and $(j,\beta_0,rnd,\text{first }i\text{ blocks of }\mathsf{x})$, which make seven levels. Each distinct path gets a private uniform value, and each session gets independent masks. A session answers its $5N$ leaf calls with private uniform values, and uses the oracle for the nodes and the chain. When it releases its proof, it writes the $5t$ calls of the opened columns into the oracle, wherever that is still undefined.

The real game with bit $b$ equals $I_b$ until one of four things happens, an event that we call *Hit*.

- (i) Two private values at one level coincide.
- (ii) A query at a mask tweak has a private value of the matching level as its key.
- (iii) A session's leaf input equals an earlier input, public or private.
- (iv) A later query equals a leaf input of an unopened column.

Let *Good* be the event that all sessions have good challenges.

*The two ideal games agree.* Fix the oracle at the node and chain tweaks, and all private leaf values. Then each challenge, the nonce (or the decision to give up) and the opened indices are functions of earlier messages. So a session yields a given view exactly when the prover yields it on that view's challenges, fixed in advance. By Lemma 6, every view with good challenges has the same probability for both traces. The rest of $I_b$ depends on the session only through its view. By induction over the sessions, the probability of Good together with output 1 is the same in $I_0$ and $I_1$. Hence the advantage is at most

```math
\Pr_{I_0}[\neg\mathrm{Good}]+\Pr_{I_0}[\mathrm{Hit}\wedge\mathrm{Good}]+\Pr_{I_1}[\mathrm{Hit}\wedge\mathrm{Good}],
```

or the same sum with the games exchanged.

*Hit is rare.* Each level has at most $S$ values, so (i) costs $7\binom{S}{2}/2^{256}$, and (ii) costs $S/2^{256}$ per query. In (iii) the input is uniform on 768 bits given the past, since $\chi_0=1$ makes any one column uniform, and the chaining keys are private. That costs at most $S(q+5NS)/2^{768}$. In (iv), the last four calls of a leaf have keys that are never shown. The first takes 768 bits that are uniform given a good view, by Lemma 6 with this column as the extra index. So (iv) costs at most $S/2^{256}$ per query.

*Good is likely.* In $I_b$, the last full block of $R$ is uniform given the oracle's record, because $D_3$ has entered only private calls. So its cell is new, except with probability $(q+S)/2^{512}$. At most $1+8+8+1+16+6+5+1=46$ cells follow, up to the one that gives $\lambda$. Each has a fresh uniform key, and is new unless an earlier input at its tweak has that key. This costs $S/2^{256}$ per query, and $46/2^{256}$ per pair of sessions. New cells give uniform challenges, which cost a further $17/\mathsf{q}$ per session.

A query has only one tweak, so the costs per query total $qS/2^{256}$ in each game. The costs per pair total $60\binom{S}{2}/2^{256}$, which is $30S/2^{256}$ less than the lemma allows. That slack covers the terms over $2^{512}$ and $2^{768}$ when $q+S\le 2^{256}$, and otherwise the bound exceeds 1. For the last claim, stop each real game when two firmwares collide. $\square$

### The combined bound

Extraction gives uniqueness, and with witness indistinguishability we can now evaluate the bounds of Theorem 1.

**Theorem 5 (classical random oracle).** Draw the keys $sk_j,cs_j$ independently of the oracle. Consider adversaries that use $S$ sessions of Sign under these keys, with conforming builds under the build rule, and that make $q$ oracle queries of their own. Put $\bar{q}=q+2k_V$ and $\mathrm{Adv}^{\mathrm{role}}=\mathrm{Adv}^{\mathrm{cr}}+\mathrm{Adv}^{\mathrm{pre}}$, and let

```math
\mathcal{B}=\bar{q}\varepsilon+\frac{\bar{q}^2}{2^{257}}+\frac{7\bar{q}S+(n_{\mathsf{t}}+30)S^2}{2^{256}}+\frac{17S}{2^{192}}+\mathrm{Adv}^{\mathrm{role}}+\mathrm{Adv}_{\mathsf{ak}}^{\mathrm{prf}}(1)+\mathrm{Adv}_{\mathsf{ak}}^{\mathrm{prf}}(U)+\mathrm{Adv}_{\mathsf{tag}}^{\mathrm{prf}}(U).
```

- (1) Even if the adversary is given all the keys, $`\mathrm{Adv}^{\mathrm{UNIQ}}\le\bar{q}\varepsilon+(\bar{q}^2/2+5\bar{q}S+n_{\mathsf{t}}S^2)/2^{256}+\mathrm{Adv}^{\mathrm{role}}`$.
- (2) $(1-2^{-256})\mathrm{Adv}^{\mathrm{FORGE}}\le\mathcal{B}$.
- (3) Suppose that the extractor of Proposition 2 exists relative to the oracle. Count its queries and those of $\mathrm{Acc}$ in $q$, and any further sessions under the same keys in $S$. Then $`(1-2^{-c})\mathrm{Adv}^{\mathrm{THEFT}}\le\mathcal{B}+\varepsilon_{\mathrm{ext}}+\mathrm{Adv}_{\mathsf{w}}^{\mathrm{cr}}`$.

*Proof.* (1) Let $\mathcal{F}$ be the set of statements that are true for no $sk_j$. It depends only on $T$, the keys and the role functions, and it contains no session's statement. A reduction draws the keys, samples the oracle and extracts. For an accepted $\mathsf{x}\in\mathcal{F}$, Lemmas 5 and 1 give it a preimage of $T$, or a key for which $\mathsf{x}$ is true. For $\mathsf{x}\notin\mathcal{F}$, it already holds such a key. In cases (a) and (b) of UNIQ, two keys have the same $ak$ but give different values, so they differ and collide under $\mathsf{ak}$. In (c) and (d), two inputs with different blocks collide under $\mathsf{mk}$.

(2) The proof of Theorem 1(2) is unchanged when all parties share an oracle. Its adversary for UNIQ(a) draws the keys and runs honest sessions, so (1) applies to it. Add Lemma 7.

(3) Argue in the same way, from Theorem 1(1) and Proposition 2. $\square$

In FORGE the collision always involves an honest key, so second-preimage resistance over $U$ random keys is enough there.

The theorem is for static corruption. If the adversary may open accounts, claim (1) already covers it, and for $\delta$ we use the split of Section B, with at most $S'$ sessions per account and $S=US'$. The calls of the other accounts' sessions then count as queries in Lemma 7, except the tries of the nonce, which cost nothing in its proof. That leaves fewer than $2^{13.2}$ calls per session in our prototype. It adds at most $2^{14.2}S^2/2^{256}$ to the first four terms of $\mathcal{B}$, or $2^{-33.8}$ at $S=2^{104}$.

Claim (3) shows that the device's own calls need not be charged $\varepsilon$ on a ledger either, but it is only evidence. Its hypothesis asks for proofs about a computation that queries the oracle. [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show that succinct arguments for such computations do not exist in general, so we cannot expect an aggregated proof to meet it.

### What fresh randomness adds

A fault that is present in both runs passes the gate, and if $rnd$ repeats, it can put old masks under new challenges. With fresh randomness there are no old masks, and Lemma 6 does not care which columns a proof opens. So we can allow faults on the Merkle tree's digests and on the choice of openings.

Precisely, a *tree fault* may replace the final digests of the leaves, the values of the nodes, the nonce, and the $t$ opened indices, which must stay below $N$. It may replace each digest or node value once while the cap is built, and once more while the openings are built. The replacements are efficient, oracle-free functions of final digests, node values, earlier messages and challenges.

**Proposition 6 (fresh randomness).** Let each Sign or Approve query draw $rnd$ from an efficiently sampled distribution that depends only on the adversary's view, and that gives each value probability at most $2^{-n_r}$. The adversary may be shown $rnd$, and $S$ now counts all these queries. Let each of them name a tree fault that acts alike in both runs. Change WI in the same way, so that the game draws $rnd$ and applies the fault that the query names. Then Theorem 1 holds for the changed games. For conforming builds, even without the build rule, Lemma 7 holds for the changed WI with $S^2/2^{n_r}$ added, and Theorem 5 holds with $2S$ in place of $S$ and then $S^2/2^{n_r}$ added.

*Proof.* The two runs coincide, so the gate releases the output of one faulty run. In Theorem 1, every reduction can apply the fault, which does not read the trace, or forward it to WI together with the distribution of $rnd$.

In Lemma 7, add to Hit the event (v) that $rnd$ repeats, which has probability at most $\binom{S}{2}/2^{n_r}$ in each game. Outside it, all paths $(j,\beta_0,rnd)$ differ, so no signing query repeats and the build rule is not used. With the oracle and the private leaf values fixed, the cap, challenges, nonce, indices and siblings are still functions of earlier messages. Lemma 6 allows any set of at most $t+1$ indices, so the ideal games agree as before. Faults never read the four inner values of a leaf, so the bounds for (iii) and (iv) stand. So does the bound for Good, whose argument starts from the last full block of $R$, under any key, and ends before the nonce.

In Lemma 5, count the building of the openings as a second session. Each of the two has one cell per tweak, apart from nonce cells under one key. Each computes children before parents, and its chain cells lead back to its own statement. $\square$

If the two runs carry different tree faults, the gate releases a prefix of the output of run 2. The second claim of Proposition 3 then holds with that output, by the same proof. A changed bit in the firmware is another matter. It gives a new $\beta_0$ as long as the code for the digest still works, but the changed program need not be conforming.

## F. Parameters

Here are three parameter sets, each with $a_0$ chosen to minimize $\varepsilon$. In all three, the largest error is that of Step 10. The last four lines come from [the prototype](../../code/signing/seed-device-proofs/), and [params.py](../../code/signing/seed-device-proofs/params.py) computes the others. Products and *dot gates* (sums of eight products) are the arithmetic over $F$ that the verifier adds to the wallet circuit.

| | $t=32$ | $t=33$ (default) | $t=36$ |
| --- | --- | --- | --- |
| Threshold $a_0$ | 76 | 77 | 82 |
| Error $\varepsilon_1$ of Lemma 3 | $2^{-171.7}$ | $2^{-164.5}$ | $2^{-149.4}$ |
| Round error $\varepsilon$ | $2^{-130.9}$ | $2^{-135.5}$ | $2^{-148.1}$ |
| Tweaks $`n_{\mathsf{t}}`$ | 5,868 | 6,048 | 6,587 |
| Calls to verify, $k_V$ | 463 | 474 | 506 |
| Bytes sent | 26,360 | 26,968 | 28,792 |
| Products | 2,365 | 2,378 | 2,417 |
| Dot gates | 554 | 566 | 602 |
| Cycles for two runs | 127 million | 128 million | 133 million |
| Device RAM | 63 kB | 63 kB | 65 kB |

The transcript chain has $5+2t+\lceil 9k'/8\rceil+\lceil 3k'/8\rceil+51$ tweaks, for the statement, the cap, $R$, $Y$ and the 51 other rounds. The leaves and nodes add $5N+N/2$ to this to give $`n_{\mathsf{t}}`$. The verifier makes the chain's calls, three more at sibling tweaks, and seven for each opened column.

With $\mathsf{q}=2^{192}$, the round error cannot fall below $255/\mathsf{q}$, or about $2^{-184}$. So we have no set for [profile P2](../../conventions.md#security-bounds), whose round error of $2^{-256}$ would need a larger field and longer digests.

### How often the device may sign

The device keeps no count, so we aim for $2^{64}$ sessions per account. We evaluate the first four terms of $\mathcal{B}$, its *oracle terms*; the others are the assumptions of Section A. For all three sets, the parts without $\bar{q}$ total about $2^{-158}$ at $S=2^{30}$, and $2^{-115}$ at $S=2^{64}$. For $2^{40}$ accounts with $2^{64}$ sessions each, they total about $2^{-35}$.

The last two figures exceed $2^{-128}$, but sessions take work too, so the fair comparison is with the total work $\bar{q}+S$. Including the factor for a one-byte tag, we have

```math
\frac{256}{255}\cdot(\text{oracle terms})\le\frac{\bar{q}+S}{2^{128.6}}\qquad\text{for all }\bar{q}\le 2^{128}\text{ and }S\le 2^{104}.
```

For $t=33$ and $t=36$ the exponent is 128.9. These exponents are the same as with no sessions at all, and they also hold under Proposition 6 with $n_r=256$, or with the term added for opened accounts. The oracle terms are convex in each of $\bar{q}$ and $S$, so it is enough to check the ends of the ranges, as the script does.

### Quantum queries

Now let the adversary query the oracle in superposition, while its requests for sessions stay classical. Lemma 5 reads a record of the queries, and its place is taken by [Zhandry's](https://eprint.iacr.org/2018/276) compressed oracle, which keeps that record as a superposition of *databases*. Lemma 7 argues that certain inputs are never queried, and one-way to hiding takes over that step. We use both tools in the form of [our toolkit for quantum oracles](../quantum-proofs/quantum-oracle-kit.md), and cite its lemmas K3 and K4, its section K6 and its conditions S1 to S5 by those names. Put $p=2^{-256}$.

**Lemma 8 (extraction, quantum queries).** In the setting of Lemma 5, let the adversary be quantum and output at most two pairs. Then the database, measured at the end, yields a valid trace for every accepted output with $\mathsf{x}\in\mathcal{F}$, except with probability at most

```math
6\Big(\bar{q}\sqrt{\varepsilon+(\bar{q}/2+2S)p}+n_{\mathsf{t}}S\sqrt{(\bar{q}+2S)p}\Big)^2+8k_Vp.
```

*Proof.* The challenger runs the sessions and the final verifications, and answers a session's repeated calls from storage. Before each other call of a session, it adds the call's input to a list $\mathcal{I}$ in its history. The *digest* of a cell is the value of its first call. In a database with no two equal digests at a tweak with a parent, each input has a unique *reading*: follow each place that holds a child's value to the entry with that tweak and digest, if there is one, and go on from there. If the reading of a chain input that gives a challenge reaches the initial constant, it is a transcript prefix, with a column erased when one of its calls is missing. A database is *bad* if it has two equal digests at a tweak with a parent, or an entry outside $\mathcal{I}$ whose challenge is lucky for its reading. Adding to $\mathcal{I}$ never makes a database bad.

A session's call is at an input in $\mathcal{I}$. So after $s$ of the $\bar{q}$ queries, every database in the superposition has at most $s$ entries outside $\mathcal{I}$. Take such a database and an input $I$ outside it, at tweak $\mathsf{t}$. Let $Z$ hold the digests of the entries at $\mathsf{t}$, and the strings in the place of $\mathsf{t}$ in the entries at its parent. Let $Z$ be empty if $\mathsf{t}$ has no parent or is a mask tweak. An entry outside $\mathcal{I}$ gives at most one string. A session gives at most two, since it has one input per tweak, apart from its tries of the nonce, which share one key. So $\lvert Z\rvert\le s+2S$. An answer at $I$ whose digest is outside $Z$ makes no new equal digests and changes no reading, and the reading of $I$ does not depend on it. So it changes whether the database is bad only if $I\notin\mathcal{I}$ and the challenge is lucky.

The flip density of K4c is therefore at most $\varepsilon+(s+2S)p$ for the query that follows $s$ others. It is at most $(\bar{q}+2S)p$ for a session's call at a tweak with a parent, of which there are at most $`n_{\mathsf{t}}S`$, and 0 for a session's other calls. By K4a, a query moves amplitude at most $\sqrt{6\delta}$ into the bad databases, where $\delta$ is its flip density, and these amplitudes add by K4b. We count the two kinds of query on their own counters, as in S4 and S5. Cauchy–Schwarz on the sum over $s<\bar{q}$ gives the first term.

For each accepted output, select the verifier's cells. If one of its challenge cells is in $\mathcal{I}$, select also the earlier chain cells of a session that listed it. These are at most $4k_V$ cells in all, each read in full, so by K4e the database holds them except with probability $8k_Vp$. Suppose that it does, and is not bad. If a challenge cell is in $\mathcal{I}$, the verifier's chain and the session's have equal keys at that tweak, hence equal entries all the way back, and $\mathsf{x}$ is the session's statement. So for $\mathsf{x}\in\mathcal{F}$ no challenge is lucky. The readings along the verifier's chain are prefixes of its transcript over one set of columns, in which the opened ones are unerased. Apply Lemma 4. $\square$

**Lemma 9 (WI, quantum queries).** For conforming builds under the build rule, and a quantum adversary with $q$ oracle queries and $S$ sessions,

```math
\mathrm{Adv}^{\mathrm{WI}}\le 32q\sqrt{Sp}+(4k_V+28)\sqrt{qSp}+(k_V+7)S^2p+\frac{34S}{2^{192}}.
```

If the adversary supplies conforming firmware, add $`2\,\mathrm{Adv}^{\mathrm{cr}}`$ as in Lemma 7.

*Proof.* Fix $b$. The challenger answers a repeated signing query from storage. We apply K3 eight times, each time with the halting rule S2. We price the closing of points by Lemma K3c of [the page on atomic runs](../quantum-proofs/closing-atomic-runs.md), which counts only the database entries at points that can be closed. A proof tweak names its parameter set and its place in the proof. So in every pass the challenger's open calls are at tweaks where nothing is closed, and no open call meets a closed point. Its closed calls, and all queries at released points, go to the second oracle of K3 and leave no entry. Hence there are at most $q$ such entries.

*Passes 1 to 7* treat the seven levels of keys in the proof of Lemma 7, from the top, as in S3. At the start of a pass, the keys of its level are uniform values that the challenger draws when their path first occurs. It then closes the key's row, that is, all inputs with this key at the tweaks of the level. This is a run with one layer and mass $p$, so at most $S$ of them cost $2\sqrt{qSp}$. The challenger halts if two keys coincide, which has probability at most $S^2p/2$. In the ideal run each path has a private table, and the keys are used nowhere. So an input is closed with probability at most $Sp$ given the adversary's view, and the queries cost $2q\sqrt{Sp}$. After the seventh pass every session has independent uniform masks.

*Pass 8.* A session first absorbs $\mathsf{x}$ with open calls. Then it draws its masks and makes one run, which closes and calls its leaf cells, in five layers, its node cells, in two, and its chain cells, one layer each, from the first block of the cap up to the cell that gives $\lambda$. Within a layer the points have different tweaks. Any one column is uniform, so each input of a leaf is uniform on 768 bits. An input of a node, or the first block of the cap, holds at least two fresh digests. So the first eight layers have mass at most $p^2$. Each later cell has a fresh digest as its key, and mass at most $p$. The verifier makes a call for every chain cell and seven for each opened column, so there are fewer than $k_V$ layers, and the runs cost $2k_V\sqrt{qSp}$. The challenger halts if a new point is already closed, whether or not it has been released. An earlier run closed at most one point at each tweak. So for a pair of sessions this has probability at most $p$ for each chain cell and $p^2$ for each leaf or node cell, less than $k_Vp$ together, and at most $k_VS^2p/2$ in all. It also halts if the challenges are not good, which has probability at most $17S/\mathsf{q}$, since they are now fresh and uniform. Otherwise it releases the node and chain cells, finishes the proof with open calls, and releases the $5t$ cells of the opened columns.

The ideal run $J_b$ has a private table for each session, serves a point that is released twice from the first table, and halts only on challenges that are not good. Between sessions, the points that are closed and unreleased are the leaf inputs of unopened columns. Take the view of K3, together with all digests of leaves. Given these, a session's masks are uniform among those that yield its messages and openings on its challenges, fixed in advance. So the first input of an unopened leaf is uniform on 768 bits, by Lemma 6 with this column as the extra index, and the other four have private uniform keys. An input is therefore closed and unreleased with probability at most $Sp$, and the queries cost $2q\sqrt{Sp}$.

*The ideal runs agree.* A session of $J_b$ can be sampled without its trace. Draw the digests, and the chain's answers up to $\lambda$, and halt if the challenges are not good. By Lemma 6, the messages up to $Y$ are then uniform apart from public relations. The open calls, the nonce and the opened indices are functions of these and of the oracle's answers. For any indices, the opened columns are uniform in the same sense, and the inner values of their leaves are fresh. So $J_0=J_1$. Add the costs of the eight passes for both values of $b$. $\square$

**Theorem 7 (quantum random oracle).** Theorem 5 holds for quantum adversaries whose requests for sessions are classical, if all advantages against the fixed functions are taken for quantum algorithms. In (1), the bound is that of Lemma 8 plus $\mathrm{Adv}^{\mathrm{role}}$. In $\mathcal{B}$, the first four terms are replaced by the sum of the bounds of Lemma 8 and of Lemma 9 at $\bar{q}$ queries. In (3), the extractor must reach the oracle by queries alone, and its requests for sessions must be classical too. All its runs of the adversary count in $q$ and $S$.

*Proof.* Follow the proof of Theorem 5. The reductions run the adversary once, or in (3) the adversary and the extractor as one algorithm. They answer with a compressed oracle, which simulates the random function exactly, and measure the database only at the end. $\square$

With no sessions, the bound of Lemma 8 is $6\bar{q}^2\varepsilon+3\bar{q}^3p+8k_Vp$. It reaches 1/2 at $2^{63.6}$ queries for $t=32$, at $2^{65.9}$ for $t=33$, and at $2^{72.2}$ for $t=36$. We aim for $2^{64}$, which is why $t=33$ is the default. Sessions cost little beside this, because their calls are not charged $\varepsilon$. For the default set and $2^{64}$ sessions, the two lemmas give $2^{-5.0}$ and $2^{-27}$ at $2^{64}$ queries, and their sum still reaches 1/2 at $2^{65.9}$. The terms that do not depend on the adversary's queries come to $2^{-35}$. They grow as $S^3$, and the bound is vacuous beyond about $2^{75}$ sessions over all accounts. The theorem does not cover faults in both runs.

If the adversary may open accounts, the calls of the other accounts' sessions are the challenger's. By S2 they add the same term as in Section E, and otherwise they count as queries only in the second term of Lemma 9. With the factor $U$, that lemma's bound becomes about $U2^{-27}$ at $2^{64}$ queries and $S'=2^{64}$, for the $2^{11}$ or so accounts that the theorem then reaches.

The collision terms need care at these sizes. In (3), the term $`\mathrm{Adv}_{\mathsf{w}}^{\mathrm{cr}}`$ is not small at $2^{64}$ queries for our circuit's $\mathsf{w}=192$, given a large quantum-accessible memory (Section B). For nullifiers from an ideal function, compared on their first $\mathsf{w}$ bits, K4c bounds it by about $\frac{8}{3}q^32^{-\mathsf{w}}$ for $q$ queries to that function, which at $q=2^{64}$ falls below $2^{-5}$ from $\mathsf{w}=199$. A heuristic factor of 182 for our circuit's lookups moves this to $\mathsf{w}=206$.

All the advantages against the fixed functions are taken at the cost of the reductions, which depends on the machine (K6). The database has an entry for each query and for each call of a session, about $2^{77}$ in all at $2^{64}$ sessions. At that size the terms for 256-bit collisions can be small on machines that record a call at about the price of a hash call, as in classes X and AM of [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md). The simulations in Lemma 6 there cost too much. With quantum RAM, and an error below $2^{-10}$, recording takes about $2^{100}$ gates, or $2^{85}$ hash calls at $2^{15}$ gates each, which is what a quantum search for a 256-bit collision takes. On plain gates it takes over $2^{167}$, far more than a classical birthday search.

## G. Measurements

### The device

[The device's program](../../code/signing/seed-device-proofs/device/) is the oracle Approve, with both runs and the gate, on an emulated Cortex-M4 where one call takes 1,027 cycles. No secret is used as an index or decides a branch. A run [takes](../../code/signing/seed-device-proofs/device/measure.out) 64 million cycles, or as long as 62,500 calls. That includes 1.3 million to hash the 84 kB of firmware, and 1.1 million for the average nonce search. The longest search allowed would add 269 million over the two runs. We count no wait states for memory, which is right at low clock rates, as in the benchmarks of [Kannwischer, Rijneveld, Schwabe and Stoffelen](https://eprint.iacr.org/2019/844). The emulator's two models of slow flash add 0.5% and 48%.

The 63 kB of RAM holds static data, the stack and the latched input. An operating system, display and USB would need more. The output is streamed, without the last chunk's padding, which the gate hashes but does not send. A device that replies by QR codes must either pause its run or find another 27 kB.

[Klinec and Matyas](https://eprint.iacr.org/2020/281) put a microcontroller wallet at around 100 kB of RAM in all, and a secure element at 2 to 10 kB. So our prover fits the first, and users of the second would need another kind of address, as would threshold signers. The kind then shows on chain, unless every wallet proof runs both verifiers. With the ladder hypertree as the second kind, the wallet circuit grows from 934 calls to 1,566, and its proof from 77 kB to 85.

### The wallet proof

The wallet circuit has two inputs and two outputs. Besides the device proof and its one-byte tag, it checks the notes' Merkle paths, that their nullifiers have not appeared, the balance, and a hash chain that lets the fee be raised later, as in [subset-closed stamps](../recursion/subset-closed-stamps.md). That makes 934 calls, 4,016 products and 566 dot gates. We prove it with [the BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md), set for a round error of at most $2^{-132}$, or 132 bits. On one core of a Xeon 8375C, proving [takes](../../code/signing/seed-device-proofs/times.out) 0.16 s, and verifying outside a circuit takes 3 ms.

The table shows what the signature costs the wallet proof, and whoever later verifies that proof in a circuit. [Every line](../../code/signing/seed-device-proofs/wallet.out) is a real proof of the same payment. The cheap baseline is our [walk signature](walk-signatures.md), which allows few uses per key. In the last four lines the host derives the note keys, which takes two calls.

| Signature | Calls in the circuit | Bits per round | Wallet proof | Calls to verify it |
| --- | --- | --- | --- | --- |
| Device proof, 474 calls | 934 | 135.1 | 77 kB | 1,315 |
| The same, in the host-key variant | 936 | 135.1 | 77 kB | 1,315 |
| Walk signature, 97 calls | 559 | 135.0 | 69 kB | 1,183 |
| Ladder hypertree, 453 calls | 915 | 132.2 | 76 kB | 1,298 |
| Ladder hypertree, 630 calls | 1,092 | 133.9 | 78 kB | 1,345 |

The device proof lies between the two hypertrees, and its wallet proof takes only 11% more calls to verify than the baseline's.

### Other signatures

The [ladder hypertree](ladder-hypertree-signatures.md) is sized for $2^{30}$ keys with $2^{64}$ signatures each. At that size, $2^{94}$ sessions, the oracle terms of Theorem 5 without $\bar{q}$ come to about $2^{-55}$, and Theorem 7 is vacuous. The hypertree's corresponding term is $2^{-80.8}$, and its quantum bound stays below 1 up to $2^{62.9}$ queries.

Section I of [the page on the preimage-proof signature](one-call-device-signatures.md) measures the hypertree in a slightly larger circuit, where the wallet proofs for the sets of 630 and 453 calls take 1,348 and 1,317 calls to verify.

The larger difference is on the device. Those two sets are slight variants of the 640-call and 454-call sets in Section J of the hypertree's page. The first signs with 105,000 calls per run (about 6,600 more in its variant), after a setup of 231,000 per run. The second takes 351,000 and 924,000. A run of the device proof takes the time of 62,500 calls and needs no setup, for seven times the RAM.

The preimage-proof signature sends 16 kB and verifies in 258 calls, and its wallet proof has 74 kB and takes 1,252 calls to verify. It signs with 61 million cycles and 19.5 kB of RAM, also without secret indices. It has neither the tag nor the second witness that Theorem 1 needs.

Among others' schemes, [Setty](https://eprint.iacr.org/2026/1656) estimates about 4,000 SHA-256 compressions to verify SLH-DSA-128s in a circuit, and [Kudinov and Nick](https://eprint.iacr.org/2025/2203) count 2.28 million to sign. [Aranha et al.](https://eprint.iacr.org/2025/1261) sign with FAEST-128f on a real board, in constant time, with 187 million cycles for one run and 43 kB of RAM besides the signature.

### Faults and reused masks

These experiments run on the emulated device, with $t=33$.

[A fault](../../code/signing/seed-device-proofs/device/faults_gate.py) skips one instruction, or flips one bit of a register or of RAM. Faults on RAM spare the seed, the latched inputs, the stack, and the gate's counters and table. Without the gate, [804 of 1,200](../../code/signing/seed-device-proofs/device/faults_gate.out) faults changed the output, and 106 of those outputs still verified. With the gate, we placed 1,200 faults in each run, and none released anything but a prefix of the correct output. The gate itself needs hardening, as the model assumes: of 800 faults on its own code, 30 released other bytes, and in 15 of them the seed or a key.

We also [attacked our own prover](../../code/signing/seed-device-proofs/device/reuse.py) by making it reuse its masks, as [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355) do with faults on deterministic signatures. The attack applies linear algebra to two outputs.

| How the two outputs differ | Trials that recovered $ask$ |
| --- | --- |
| One has a faulty digest, and there is no gate | 6 of 6 |
| They come from two builds with one identifier and different layouts of the masks | 6 of 6 |
| They share an identifier but try nonces in different orders (the attacker is given $nk$) | 6 of 6 |
| They come from builds with different identifiers | 0 of 12 |
| One has a bit of a final digest flipped, set or cleared in both runs, and passes the gate | 12 of 12 |
| The same, with different $rnd$ | 0 of 6 |

In every success the two outputs have equal $rnd$. The gate stops the first attack and the build rule the next two, while the fault in both runs takes fresh randomness to stop.

## H. Related work

Signing with a PRF value and a proof that it is right, as in Theorem 1(2), is the paradigm of Bellare and Goldwasser, which [Derler et al.](https://eprint.iacr.org/2016/1085) instantiate with symmetric primitives. The simulatable verifiable random functions of [Belenkiy, Chase, Kohlweiss and Lysyanskaya](https://eprint.iacr.org/2009/107) and [Gupta and Gurkan's](https://eprint.iacr.org/2022/1255) PLUME nullifiers also pair a value with a proof. In Zerocash, [Ben-Sasson et al.](https://eprint.iacr.org/2014/349) also put a tag on chain, a PRF under the spending key of the hash of a signature key.

The statement "true, or I know a preimage of a public string" is due to [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010), and [Fischlin and Rohrbach](https://eprint.iacr.org/2020/1204) review and extend their technique. The device proof's commitments follow [Feneuil and Rivain's](https://eprint.iacr.org/2025/1085) SmallWood and the work of [Frigo and shelat](https://eprint.iacr.org/2024/2010).

[Canetti, Goldreich, Goldwasser and Micali](https://eprint.iacr.org/1999/022) show how resetting a prover can reveal its witness, and defend against it by deriving the prover's randomness from a PRF. [Abdolmaleki et al.](https://eprint.iacr.org/2026/1036) do both for non-interactive proofs, applying the PRF to the parameters, statement and witness. [Genêt](https://eprint.iacr.org/2023/042) shows that verifying after signing does not protect SPHINCS+ from faults.

For other signatures and verifiable functions made from proofs, see [Feneuil and Rivain's](https://eprint.iacr.org/2025/061) CAPSS, the STARK-based signatures of [Atapoor, Delpech de Saint Guilhem and Kindi](https://eprint.iacr.org/2024/1553), the verifiable random function of [Buser et al.](https://eprint.iacr.org/2021/302), and the proofs for hierarchical wallets of [Botta, Pospieszalski, Ragnoli and Ranvier](https://eprint.iacr.org/2026/1508).
