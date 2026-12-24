# Checking balance with hashes and masked sums

A shielded Zcash transaction hides its amounts, yet validators must check that it creates no money. In [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, each *action* (one spend or one output) is proved separately and carries a 32-byte Pedersen commitment to its value, and validators [add the commitments up](../../02-commitments.md). Hashes do not add. A prover who knows every amount can simply check the sum inside its proof. But what if the transaction comes in *parts*, whose provers should not learn each other's amounts?

This page checks balance across such parts with hashes and the zero-knowledge proofs that the parts already carry. Each part publishes its net value, multiplied by a common challenge and hidden under a mask, and the masks cancel in the sum. A part's circuit does not depend on how many parts there are, and the check can also hide which assets move, without a public list of candidates. In return, the parts can be proved only after the transaction has been composed, and parties who distrust each other need pairwise keys and must keep state.

## The idea

Alice spends a note worth 10 and creates one worth 3, so her *net value* is $v_1=7$. Bob spends 2 and creates 8, so his is $v_2=-6$. The transaction balances if the net values sum to its *public balance* $p$, which here is a fee of 1.

As a first try, work modulo 101, and let them agree on random *masks* that cancel, say $w_1=40$ and $w_2=-40$. Each publishes $w_i+v_i$ and proves that it was computed from the right notes. Either number alone is uniform, and the two sum to $p$. But nobody else can tell whether the masks really cancel. Bob can create a note worth 9, raise his mask by 1, and publish the same number as before.

The repair is to fix the masks first and then scale the values by a number that nobody could predict. Each part hashes its mask and its notes into a salted digest, its *descriptor*. The descriptors go into the transaction's digest $y$, and a second hash gives the challenge $\gamma=G(y)$. Only then does part $i$ publish its *masked value*

```math
z_i=w_i+\gamma v_i,
```

with a proof that $w_i$ and $v_i$ are the ones under its descriptor. Validators check that $\sum z_i=\gamma p$. If $\gamma=12$, Alice publishes 23 and Bob publishes 90, and modulo 101 these sum to 12.

Still nobody checks that the masks cancel, and now nobody needs to. Write $w=\sum w_i$ for their sum and $\Delta=\sum v_i-p$ for the *imbalance*. The check passes exactly when

```math
w+\gamma\Delta=0.
```

Both $w$ and $\Delta$ were fixed before $\gamma$, so unless $\Delta$ is zero modulo 101, just one challenge in 101 passes. If Bob adjusts his mask after seeing $\gamma$, he changes his descriptor and draws a new challenge. With about $2^{128}$ challenges in place of 101, and range checks that keep $\Delta$ from wrapping around, this is a balance check. Theorem 1 makes the argument precise, even when all the provers collude.

A masked value has the shape of a one-time MAC. [Chase, Ganesh and Mohassel](https://eprint.iacr.org/2016/583) and [Frigo and shelat](https://eprint.iacr.org/2024/2010) use such MACs to show that two proofs speak of the same value. Here they show that the values of many proofs have the right sum. The pattern of hashing the masks before the challenge is that of hash-based verifiable secret sharing, which we compare under [related work](#related-work).

Hiding takes more care. Suppose that a third party, Carol, joins the transaction and shows Alice and Bob different drafts of it, so that they answer different challenges. The three masks cancel and Carol knows hers, so the two answers tell her $\gamma_1v_1+\gamma_2v_2$. She knows $v_1+v_2$ from the balance, and solves for both values.

We give two ways to stop her. The first is a *second mask* $u_i$, which also sums to zero over the parts, with $z_i=w_i+\gamma u_i+\gamma^2v_i$. Under different challenges the second masks no longer cancel, and Carol's sum is noise. The other is a *lock*: each party encrypts its answer under a key that can be assembled only if every honest party has answered the same draft. With either, a coalition that is fixed in advance learns nothing about the honest parties' values beyond their total, and that only after they have all answered (Theorem 2).

## What it costs and where it stops

There is a plainer way to repair the first try, and it is the one to compare with. Build the masks from random *pads*, one for each pair of parties, publish a hash of every pad, and have each part prove that it used its own. We analyze these [committed pads](#committed-pads) too, in Proposition 6.

The table gives the costs that [we compute](../../code/commitments/masked-sum-balance/costs.out) for $m$ parts at [profile P1](../../conventions.md#security-bounds), which has 256-bit digests and an error of about $2^{-128}$ per challenge. The masked sum has one mask, and the pads' hashes are gathered under one digest.

| | Masked sum | Committed pads |
|-|-|-|
| Bytes for one asset, at $m=2,3,4,16$ | at most 88, 144, 200, 872 | 40, 48, 56, 152 |
| Circuit added to a part, counted in BLAKE3 calls, at the same $m$ | 4.1 to 4.4, whatever $m$ is | 1, 4, 6, 43 |
| Asset types can be hidden | among all possible assets, at 32 bytes per masked value and the equivalent of 5.1 calls per note | within a public list of $k$ assets, at $8k$ bytes per masked value, or in a variant where one prover sees every value |
| Balance rests on extractable proofs and | collision resistance, with $G$ as a random oracle | collision resistance |
| Classical queries at which the bound on cheating reaches 1, extraction aside, if collisions take a generic search | $2^{85}$ | $2^{128}$ |
| Quantum queries at which such a bound reaches 1 | $2^{62}$, from a bound that also treats the circuits' hash as a random oracle, and so cannot be combined with extraction | $2^{84}$ |

Either check sits in a ledger whose signatures fix the notes of each part. The first two rows are for a ledger that signs what the notes publish, in the open, so that only the masked sum needs descriptors. A ledger whose signatures [outlast the nullifiers](../../goals.md#r7) already signs a salted digest for each part, which can hold the mask. There the masked sum adds only 16 to 24 bytes for each part after the first, and 1.1 to 3.4 calls to each circuit. Its classical $2^{85}$ comes from the loss in a rewinding proof, and becomes $2^{126.6}$ when we treat both hashes as random oracles, as the last row does.

So for one asset, committed pads take fewer bytes or nearly as few, and they rest on less. The masked sum earns its place when one circuit must serve any number of parts, or when asset types are to be hidden and no prover may see them all. In bytes, either check is tiny beside the proof that each part needs anyway. One [hiding hash-based proof](../zero-knowledge/hiding-binary-iop.md) of up to 1,983 calls has 89 kB, and a prototype makes it in 0.18 s on one core. [Parameters and costs](#parameters-and-costs) has the details, and [an executable model](../../code/commitments/masked-sum-balance) runs both checks and the attacks on their rules.

The masked sum has five limits.

- **It belongs to one transaction.** Any change to what is signed changes the challenge, and needs new masks, proofs and signatures. Unlike Pedersen commitments, masked values do not add across transactions.
- **Parties who distrust each other need state.** Answering two challenges under the same mask can reveal the value, even with a second mask. A party must remember which sessions it has answered, and a wallet that is rolled back or cloned may not. A single wallet that makes all the parts [can do without](#choosing-the-masks).
- **It shows structure.** The number of parts and the grouping of notes into parts are public, at least until the proofs are merged. Even then, it stays public which form of the check a transaction uses, such as whether it has one mask or two and whether it hides its assets.
- **It needs everyone to finish.** A party can spoil the transaction after all have signed, without being identified. Running again with other parties leaks the difference between the two totals.
- **It hides a value only while the keys stay secret.** Whoever later learns a party's pairwise keys and the session's identifier can remove the mask.

## Codes

Multiplying by $\gamma$ is one way to encode a value under a challenge. The argument needs only two things of an encoding: it must add, and a fixed nonzero imbalance must rarely encode to any fixed target. Other encodings suit other arithmetic, and some handle many assets at once. For instance, encode an amount $v$ of asset $a$ as $v/(\gamma-a)$. The encodings of different assets, as functions of $\gamma$, have different poles, so a surplus of one asset cancels a deficit of another only at a few challenges. One field element then checks the balance of every asset.

Let $A$ be the set of asset identifiers. A value is an element of $\mathbb{Z}^A$, the finitely supported integer vectors, and $`\mathbf{e}_a`$ is one unit of asset $a$. Let $B\subset\mathbb{Z}^A$ be a bounded set, which will hold every imbalance that the range checks allow.

A *code* consists of a finite abelian group $K$, written additively, a set $\Gamma$ of challenges, and a homomorphism $`\varphi_{\gamma}:\mathbb{Z}^A\to K`$ for each $\gamma\in\Gamma$. Its *mask* is either $\mu=w\in K$ (one mask) or $\mu=(w,u)\in K^2$ (two masks, for which $K$ is a ring and $\Gamma\subseteq K$). Put $`\lambda_{\gamma}(w)=w`$ and $`\lambda_{\gamma}(w,u)=w+\gamma u`$. Both are additive in $\mu$. The masked value of $v$ is

```math
z=\lambda_{\gamma}(\mu)+\varphi_{\gamma}(v).
```

The code is *$`\varepsilon`$-sound* if, for every nonzero $\Delta\in B$ and every mask $\mu$, at most $\varepsilon|\Gamma|$ challenges satisfy $`\lambda_{\gamma}(\mu)+\varphi_{\gamma}(\Delta)=0`$. We use three codes for one asset and three for many.

| Code | $K$ | $`\varphi_{\gamma}(\mathbf{e}_a)`$ | Imbalances $B$ | $\varepsilon$ |
|-|-|-|-|-|
| Ring, one mask | $\mathbb{Z}/2^k=\Gamma$ | $\gamma$ | one asset, $`\vert\Delta\vert<2^b`$, $b\le k$ | $2^{b-1-k}$ |
| Vector, one mask | $`\mathbb{F}_{\pi}^l=\Gamma`$ | $\gamma$ | one asset, $`\vert\Delta\vert<\pi`$ | $\pi^{-l}$ |
| Vector, two masks | $`\mathbb{F}_{\pi}^l=\Gamma`$ | $\gamma^2$ | the same | $(2/\pi)^l$ |
| Reciprocal, one mask | $`\mathbb{F}_{\pi}`$ | $1/(\gamma-a)$ | at most $N$ nonzero entries, each with $`\vert\Delta_a\vert<\pi`$ | $N/\vert\Gamma\vert$ |
| Reciprocal, two masks | $`\mathbb{F}_{\pi}`$ | $1/(\gamma-a)$ | the same | $(N+1)/\vert\Gamma\vert$ |
| Power, one mask | $`\mathbb{F}^{*}`$, for a finite field $\mathbb{F}$ | $\gamma-a$ | $\Vert\Delta\Vert_1\le L$ | $L/\vert\Gamma\vert$ |

Here $\pi$ is prime, $l\ge 1$, and products in $`\mathbb{F}_{\pi}^l`$ are taken coordinate by coordinate, so a vector code is our small example run $l$ times in parallel. In the last three rows, $A$ and $\Gamma$ are disjoint subsets of the field. In the power code the group operation is multiplication, so $z=w\prod_a(\gamma-a)^{v_a}$. Its amounts sit in exponents, which lets it work in a binary field, where adding them would keep only their parity.

**Lemma 1 (the codes are sound).** Each code in the table is $\varepsilon$-sound, with the $\varepsilon$ given there.

*Proof.* For the ring code, write $\Delta=2^{\alpha}\rho$ with $\rho$ odd and $\alpha\le b-1$. Two solutions satisfy $(\gamma-\gamma')2^{\alpha}\rho=0$ modulo $2^k$, so they agree modulo $2^{k-\alpha}$. There are therefore at most $2^{\alpha}\le 2^{b-1}$ solutions among the $2^k$ challenges. This is the count behind the MACs modulo $2^k$ of [Cramer et al.](https://eprint.iacr.org/2018/482)

For the vector codes, $\Delta$ is nonzero modulo $\pi$. Each coordinate of a solution is a root of $w+\Delta X$ or of $w+uX+\Delta X^2$, where $w$ and $u$ are taken in that coordinate. These are nonzero polynomials over a field, with at most one and two roots. The set of solutions is a product over the $l$ coordinates.

For the reciprocal codes, let $S$ be the support of $\Delta$, take $u=0$ if there is one mask, and clear the denominators:

```math
Q(X)=\sum_{a\in S}\Delta_a\prod_{a'\in S\setminus\{a\}}(X-a')+(w+uX)\prod_{a\in S}(X-a).
```

A solution lies outside $S$ and is a root of $Q$. For $a\in S$ we have $`Q(a)=\Delta_a\prod_{a'\ne a}(a-a')\ne 0`$, so $Q$ is not the zero polynomial. Its degree is at most $|S|$ with one mask and $|S|+1$ with two.

For the power code, a solution is a root of

```math
Q(X)=w\prod_{\Delta_a>0}(X-a)^{\Delta_a}-\prod_{\Delta_a<0}(X-a)^{-\Delta_a},
```

where $w\ne 0$. At any $a$ in the support of $\Delta$, exactly one of the two products vanishes, so $Q$ is not the zero polynomial. Its degree is at most $\Vert\Delta\Vert_1$. ∎

The ring is a poor home for two masks. There $\gamma^2=0$ for every multiple of $2^{\lceil k/2\rceil}$, so the error would be at least $2^{-\lceil k/2\rceil}$.

## Hashes and openings

We use two hash functions, and it matters which of them a circuit computes. Circuits compute $H$, which maps tagged strings to $n$ bits. The challenge hash $G$ maps $n$-bit strings to $\Gamma$, and only validators and wallets evaluate it, always outside the circuit. The proof system may have a hash or oracle of its own, separate from both, which enters only through our assumptions on the proofs.

The transaction's digest must fix every mask and amount, through several layers of hashing. To say so, we let every input of $H$ parse injectively into a tag, some data fields and at most $f$ digest fields. The parse also *marks* which digest fields are to be opened in turn, and at which tag. An *opening* of a digest $h$ at tag $\tau$ is a finite tree: an input $x$ with tag $\tau$ and $H(x)=h$, together with an opening of every marked field of $x$. A *collision* is a pair of different inputs, tags included, with the same hash.

**Lemma 2 (unique openings).** Two different openings of one digest at one tag yield a collision of $H$ among their inputs.

*Proof.* Use induction on the depth of the first opening. If the inputs at the roots differ, they collide. Otherwise they mark the same fields with the same tags, so some field has two different openings, and the induction hypothesis applies to it. ∎

The lemma extends in two ways. Openings of one digest at different tags already collide at their roots. And if one of the trees is cut off at some marked fields, the two agree wherever both are defined, or they yield a collision.

A *hash chain* is the hash of a long list of fields, and we read it in one of two ways. The results for a concrete $H$ hold for every $f$. For them $H$ is a whole hash function, such as BLAKE3 with the tag as its context string or BLAKE2b with the tag as its personalization. A chain is then a single input, and the assumption is ordinary collision resistance. The results for an ideal $H$ lose a factor $f+1$, and for them $H$ is [one compression call](../../conventions.md#hashes). A chain is then one call per block with its chaining values marked, so $f=3$: a chaining value and two digests. In this reading every call shows its own tag. Two 32-byte digests fill the 64-byte block of BLAKE3, so the tag goes in the counter or the flags, which BLAKE2 and BLAKE3 have and SHA-256 lacks. This departs from the standard use of those fields. A block of BLAKE2b has 128 bytes, and we put at most two digests in it as well. Each whole hash above makes as many calls as a chain of its own compression, apart from one more in BLAKE3 for each further kilobyte of input, once the context string has been hashed in advance. The whole hashes show the tag only where a chain starts, and we treat their calls after Lemma 3.

## The transaction

The balance check sits inside a larger design, which we call the *ledger*. The ledger has a relation of its own that each part must satisfy, and public *ledger data* $t_i$ for each part. These are the part's *tachygrams*, the nullifiers and note commitments that it publishes, its *anchor*, the state of the chain against which it is proved, and the keys that verify its signatures.

### What is fixed before the challenge

A transaction has parts $1,\ldots,m$, an identifier of its code, a public balance $p\in\mathbb{Z}^A$ and a digest of the other signed data. Besides $t_i$, part $i$ has a descriptor $d_i$, a list $c_i$ of public digests, and a public count $N_i$ of its *terms*, the amounts that enter its net value. A term is a spend, an output or a *fee cap*, the signed maximum up to which [the fee can be raised](../../goals.md#r8).

The descriptor is a hash chain over the commitments of the notes that the part spends, which are marked, and over the mask $\mu_i$ and the fee cap, as data. We write it as

```math
d_i=H(\mathsf{part},\theta_i,e_i),
```

where $\theta_i$ is a salt in the last block, used nowhere else, and $e_i$ is the rest of the input.

The transaction's digest $y$ is a hash chain over the code's identifier, $m$, $p$, all the $(d_i,c_i,N_i)$ and the digest of the other signed data, with every $d_i$ and $c_i$ marked. We call the list of inputs of this chain the *body*. The ledger data need not be under $y$.

Everything turns on the following rule, which leaves a prover nothing to choose once it has seen $\gamma$.

**The binding condition.** Note commitments are digests of $H$, and an opening $O_i$ of $(d_i,c_i)$ determines the mask $\mu_i$ and all $N_i$ terms $(\pm,a,\beta)$, by a fixed function of its data fields that calls neither $H$ nor $G$. Here $a$ is an asset and $\beta$ is an amount, parsed as an unsigned integer. The kind of term fixes its sign: plus for a spend, and minus for an output or a fee cap. The part's net value is $`v_i=\sum\pm\beta\,\mathbf{e}_a`$.

The descriptor binds the spends and the fee cap. Our theorems use only this condition, so the outputs may be bound in any of three places.

1. The list $c_i$ holds the output commitments. This shows which tachygrams are outputs, and so gives up the goal that [spends and outputs look alike](../../goals.md#r14).
2. The list $c_i$ is empty, and the output commitments are marked fields under $e_i$. The ledger relation publishes them in $t_i$, mixed with the nullifiers. This costs half a hash call per output, and other parties cannot inspect these outputs before they answer.
3. The list $c_i$ is one separately salted digest of the output commitments, opened off chain to the parties who must check them. This costs $n$ more public bits per part.

### What a part proves

A part's statement is $(\mathrm{code},y,\gamma,d,c,N',z,t)$, where $N'=N_i$ for part $i$. Its witness is an opening $O$ and the ledger's witness $\omega$. The relation checks that:

- $O$ opens $(d,c)$ at the tags that the body marks, its $\mu$ is a mask of the code, and it has exactly $N'$ terms;
- every term has $a\in A$ and $`0\le\beta\le v_{max}`$, for a fixed bound $`v_{max}`$, where $A$ has a single element in the codes for one asset;
- $`z=\lambda_{\gamma}(\mu)+\varphi_{\gamma}(v)`$, for the net value $v$ of $O$;
- the ledger relation holds on $(t,O,\omega)$, where it reads only the notes and the fee cap of $O$.

The statement includes the whole digest $y$, because a 16-byte $\gamma$ alone collides after $2^{64}$ trials.

### What validators check

The consensus rules are these.

1. Check that the code is one of those enabled, and that $m\ge 1$ is the number of triples $(d_i,c_i,N_i)$, of ledger data $t_i$ and of proofs. Compute $y$ and $\gamma=G(y)$.
2. Check that the $d_i$ are distinct, and that each entry of $p$ has $a\in A$ and absolute value at most $`v_{max}`$.
3. Check that $\sum N_i$ plus the number of entries of $p$ is at most $N$.
4. Check that $`z_1,\ldots,z_{m-1}`$ are canonical elements of $K$. In the power code, zero is rejected.
5. Set $`z_m=\varphi_{\gamma}(p)-\sum_{i<m}z_i`$, and verify all $m$ proofs with this one code, $y$ and $\gamma$.
6. If the identifier is the one reserved for the exact relation below, check that $m=1$, and in place of rules 4 and 5 verify the proof with the $p$ of the body.

The sum is checked in rule 5: $z_m$ is never put on chain, and the last proof must verify for the one value that makes the sum right. Each enabled code has its own $A$, $N$ and $`v_{max}`$, chosen so that every sum of at most $N$ terms, each of size at most $`v_{max}`$, lies in its $B$.

A transaction of one part publishes no masked value at all, and it can do without the code. In the *exact relation*, the check on $z$ becomes $v=p$, and $p$ takes the place of $\gamma$ and $z$ in the statement. Its only error is that of extraction.

## Balance

Balance must hold however the masks were chosen, so we prove it before saying how honest parties choose them. Attackers on this page are classical unless a result says otherwise.

We assume that the proofs are *extractable*. For an adversary that outputs statements and proofs, an extractor outputs a witness for each, and the probability that all the proofs are accepted while some witness is invalid is at most $`\varepsilon_{ext}`$. In the *balance game*, the adversary plays all the parties and outputs a transaction with its proofs, and then the extractor runs. The adversary wins if validators accept, and either extraction fails or the extracted values have $\sum v_i\ne p$ over the integers. The bounds below also hold for a whole chain: the adversary outputs a list of transactions, the extractor treats them jointly, and the reductions take the first one that is unbalanced.

The game speaks only of the terms in the openings. To conclude that no value is created, we also assume four *ledger conditions* on the extracted witnesses.

- The terms other than the fee cap correspond one to one with the notes that the tachygrams in $(c,t)$ spend or create, in kind, asset and amount.
- A note has the same asset and amount when it is spent as when it was created.
- Every spent note was created earlier on the chain, and is spent at most once. This is the job of the anchors and the nullifiers.
- The public balance $p$ is what the fees, the transparent pool and the rules of issuance actually receive or pay. If there is a fee cap, [the rule that settles it](#sizing-the-codes) creates no value.

Once the witnesses are extracted, what is left of a successful cheat involves only hashes. We call it *the puzzle*. An opening of a transaction's digest $y$ determines a code, $p$, the masks $\mu_i$ with their total $\mu=\sum\mu_i$, and the imbalance $\Delta=\sum v_i-p$. The digest and its opening are a *solution* if the code is enabled, each $\mu_i$ is a mask of that code, and

```math
\Delta\in B,\qquad\Delta\ne 0,\qquad\lambda_{\gamma}(\mu)+\varphi_{\gamma}(\Delta)=0\quad\text{for }\gamma=G(y).
```

Let $\ell$ bound the number of inputs of $H$ and $G$ in a solution. If several codes are enabled, each reads its challenge from the output of $G$. Then $\Gamma$ stands for the range of $G$, and $\varepsilon$ for the largest fraction of it that passes a fixed imbalance and mask of any enabled code. This is the largest of the codes' errors, up to a factor close to 1 for [the bias of sampling](#traffic-and-sampling).

When both hashes are ideal, a query can complete a solution in two ways. A query to $G$ can draw a lucky challenge, or a query to $H$ can return a digest that was already written down somewhere. The next lemma counts both.

Model $H$ and $G$ as one oracle on the disjoint union of their inputs, with range $`Y=\{0,1\}^n\times\Gamma`$, where $H$ reads the first component and $G$ the second. A *database* $D$ is a partial function into $Y$, a record of the queries so far. Let $P$ be the set of databases that contain a collision of $H$ or all the entries of a solution. Adding entries never takes a database out of $P$.

**Lemma 3 (one query).** If $D\notin P$ has at most $s-1$ entries and is undefined at $x$, then $D[x\mapsto r]\in P$ for at most a fraction $\delta_s=\max(\varepsilon,(f+1)s/2^n)$ of the $r\in Y$.

*Proof.* The new collision or solution must use $x$. Suppose first that $x$ is an input of $H$. For a collision, the digest in $r$ must equal one of at most $s-1$ recorded digests. In a solution, the digest of every input of $H$ is either a digest field of its parent or the input $y$ of $G$. That parent, or $y$, is among the at most $s$ points made up of $x$ and those of $D$, and these hold at most $fs$ digest fields. So at most $(f+1)s$ digests are bad.

Suppose instead that $x$ is an input $y$ of $G$. Then no collision is added, and the opening of $y$ lies wholly in $D$. Since $D$ has no collision, Lemma 2 allows at most one such opening. It fixes the code, $\mu$ and $\Delta$ independently of $r$, and by Lemma 1 at most a fraction $\varepsilon$ of the challenges are bad. ∎

The lemma also holds, with $f=3$, when the oracle is the compression inside whole BLAKE3, for $n=256$, or BLAKE2b, provided that digest fields sit only at two fixed places in a block. An opening is then the tree of all the calls, including those that hash BLAKE3's context string to a key. A call's flags in BLAKE3, or its byte counter in BLAKE2b, show whether its chaining value and the halves of its block come from other calls of the same hash. So two openings of a digest, followed back from the last call, yield a collision or the same tag and input. The marks are then the same, and Lemma 2 follows as before. A new output that completes a solution must still equal an input of $G$, or the chaining value or one of the two places of some call. BLAKE2b's outputs have 512 bits. We compare only the first $n$, both here and in a collision, and the count stands. So parts (b) and (c) below cover these hashes too, with $q$ and $\ell$ counting calls.

**Theorem 1 (balance).**

(a) For any concrete $H$ and $G$, the advantage in the balance game is at most $`\varepsilon_{ext}+\mathrm{Adv}^{puz}`$, where $\mathrm{Adv}^{puz}$ is the success probability of the puzzle solver that runs the adversary and the extractor.

In (b) to (d) the solver is any algorithm, and $q$ counts its oracle queries. These include one query to each oracle input of its solution and, in (c), to further points up to $\ell$ in all.

(b) If $H$ and $G$ are random oracles and the solver is classical, then $\mathrm{Adv}^{puz}\le q\varepsilon+(f+1)q^2/2^n$.

(c) If $H$ and $G$ are random oracles and the solver makes quantum queries, then $\mathrm{Adv}^{puz}\le\big(q\sqrt{10\delta_q}+\sqrt{\ell/|Y|}\big)^2$.

(d) If $H$ is concrete, $G$ is a random oracle and the solver is classical, then $`\mathrm{Adv}^{puz}\le q\varepsilon+\sqrt{q\varepsilon_{cr}}`$, where $`\varepsilon_{cr}`$ is the success probability of a collision finder for $H$ that runs the solver twice.

*Proof.* (a) Validators hold the hash chain from $y$ down to every $d_i$ and $c_i$, and the witnesses open those. Together they form an opening of $y$. The checks on ranges and counts give $\Delta\in B$. Summing the relation over the parts gives

```math
\varphi_{\gamma}(p)=\sum z_i=\lambda_{\gamma}(\mu)+\varphi_{\gamma}\Big(\sum v_i\Big),
```

that is, $`\lambda_{\gamma}(\mu)+\varphi_{\gamma}(\Delta)=0`$. If $\Delta\ne 0$, this is a solution. Under the reserved identifier, $m=1$ and the relation itself gives $v_1=p$.

(b) Sample the oracle lazily. The database starts outside $P$, and if the solver wins it ends in $P$. By Lemma 3, the $s$-th fresh query takes it into $P$ with probability at most $\delta_s$. Sum over $s\le q$.

(c) [Zhandry](https://eprint.iacr.org/2018/276)'s compressed oracle keeps such a database for a quantum solver, in superposition. [Chung, Fehr, Huang and Liao](https://eprint.iacr.org/2020/1305) turn a classical count like Lemma 3 into a bound on the *transition capacity*, the amplitude that one query can move from one set of databases to another. We apply their Corollary 4.2, Lemma 5.6, Theorem 5.7 with Remark 5.8, and Theorem 5.17.

Queries are made one at a time, and we pad the solver's output to a set of exactly $\ell$ points with their full values in $Y$. The databases that hold a valid output lie in $P$. Let $`Z_{s-1}`$ be the set of databases with at most $s-1$ entries. Then the square root of the advantage is at most $\sqrt{\ell/|Y|}$ plus the sum, over $s\le q$, of the transition capacity from $`Z_{s-1}\setminus P`$ to $P$.

To bound that capacity, fix $D$ and $x$, and restrict attention to the databases that agree with $D$ away from $x$. Theorem 5.17 asks for a property $R$ that depends only on the value at $x$, and lies between the restrictions of $P$ and of $`P\cup\neg Z_{s-1}`$. Let $D^{-}$ be $D$ with $x$ removed. If $D^{-}$ has at least $s$ entries or lies in $P$, the larger restriction is everything, and we take for $R$ the trivial property, which counts as zero. Otherwise take $`R=\{r\in Y:D^{-}[x\mapsto r]\in P\}`$. It equals the restriction of $P$, excludes the undefined value, and has density at most $\delta_s$ by Lemma 3. So the capacity is at most $\sqrt{10\delta_s}\le\sqrt{10\delta_q}$.

(d) We rewind the solver to the moment when it asked for its winning challenge, and give it another. If it wins again with that query, then either it has opened $y$ in a second way, or its old opening was lucky twice.

Assume that its queries are distinct. Let $J$ be the index of the query $y$ in the solution that it outputs, or 0 if it fails. Run it again with the same randomness, the same answers before query $J$ and fresh answers from $J$ on, and call the new index $J'$. For each $j\ge 1$, let $X_j$ be the probability that $J=j$, given the randomness and the first $j-1$ answers. By Jensen's inequality and Cauchy–Schwarz,

```math
\Pr[J=J'\ge 1]=\sum_jE[X_j^2]\ge\sum_jE[X_j]^2\ge\frac{1}{q}\Big(\sum_jE[X_j]\Big)^2=\frac{x^2}{q},
```

where $x=\mathrm{Adv}^{puz}$. On this event both runs open the same $y$. If the openings differ, Lemma 2 gives a collision. If they are equal, then $J\ge 1$ and the fresh $J$-th answer solves the equation that the first run fixed. That answer is uniform given the first run, so this happens with probability at most $\varepsilon\Pr[J\ge 1]=\varepsilon x$. Hence $`\varepsilon_{cr}\ge x^2/q-\varepsilon x`$. If $x>q\varepsilon$, it follows that $`(x-q\varepsilon)^2\le x(x-q\varepsilon)\le q\varepsilon_{cr}`$. ∎

### What the bounds say

Statements (a) and (d) join into one theorem about the transaction, with the bound

```math
\varepsilon_{ext}+q\varepsilon+\sqrt{q\varepsilon_{cr}}.
```

This is because (a) holds for every $G$, and so for a random one. In this model $H$ is concrete, $G$ is an oracle, and the solver samples the proof system's own oracle, if there is one, from its randomness. The extractor must work for adversaries that query $G$, without programming it, and $q$ counts the queries of both, reruns included. The argument would fail if any circuit evaluated $G$. If $G$ or the proof system's oracle is the same function as $H$ under other tags, then treating those tags as independent oracles is part of the model.

Statements (b) and (c) do not join with (a). The circuit holds the code of $H$, and an oracle has no code. The obstacle is a general one: [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) prove that the random-oracle model has no succinct arguments for arbitrary computations that query the oracle. So (b) and (c) bound an idealized puzzle, and are evidence that the concrete one is hard. Against a quantum adversary, (a) holds with whatever extraction error the proof system has in that setting.

Here are the numbers of queries at which the three bounds on the puzzle [reach 1](#where-the-bounds-reach-1). For (d) we let the solver evaluate $H$ as often as it queries $G$, and take the birthday bound for $`\varepsilon_{cr}`$. Profile P2 has 384-bit digests and an error of about $2^{-256}$ per challenge.

| Bound | P1 | P2 |
|-|-|-|
| (d), concrete $H$, classical | $2^{85}$ | $2^{127.7}$ |
| (b), ideal $H$, classical | $2^{126.6}$ | $2^{191}$ |
| (c), ideal $H$, quantum | $2^{62}$ | $2^{126}$ |

The counts are the solver's. They are close to the adversary's own if the extractor runs it once, as in Theorem 2 of [the hiding binary-field proof](../zero-knowledge/hiding-binary-iop.md). An extractor that runs it $r$ times divides the adversary's figure in row (d) by $r$, and likewise the classical figure for committed pads. If [reruns square the work](../../conventions.md#bits), $2^{85}$ [becomes](../../code/commitments/masked-sum-balance/costs.out) $2^{42.5}$, and the $2^{128}$ of committed pads becomes $2^{64}$. Part (d) needs a strict bound on $q$, so an extractor that runs in expected time is cut off, and the probability of the cut counts in $`\varepsilon_{ext}`$.

**A quantum form of (d), as a sketch.** Suppose that $H$ is *collapsing* with advantage $`\varepsilon_{col}`$: an attacker who holds a superposition of preimages of a digest cannot tell whether it has been measured. Measure and reprogram the winning query, by Theorem 2 of [Don, Fehr and Majenz](https://eprint.iacr.org/2020/282). Measure the opening node by node, as [Unruh](https://eprint.iacr.org/2016/508) does, and rewind by Lemma 29 of [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2019/190). This gives about $`(2q+1)^2(\varepsilon+\varepsilon_{cr}+\ell\varepsilon_{col})^{1/3}`$, which is too loose to set parameters.

### Balance survives merging

A *merge proof* verifies other proofs and takes their place. It can take in the descriptors and masked values too, so that they need not stay on chain. Of the balance check, the one thing that it must leave to validators is $G$. Validators also make the ledger's own checks, so what those checks read stays public. The *merged ledger data* of a transaction are the set of its parts' anchors, and the multisets of their signature keys and of the tachygrams in the $(c_i,t_i)$. We assume that the ledger's checks depend on these alone. If nobody checked an anchor against the chain, a prover could make up a state of the chain and spend a note from it.

**Corollary (stripping).** Let a merge proof take as public input, for each transaction, the code, $y$, $\gamma$, $p$, the digest of the other signed data and the merged ledger data. Let its witness be the body, all the $z_i$ and $t_i$, and the part proofs. Let it check the hash chain to $y$, that the public values equal those of the body, that the merged ledger data are those of the parts, and all six consensus rules except $\gamma=G(y)$, which validators check. Let $`\varepsilon'_{ext}`$ be the error of an extractor that returns, for each transaction, a body, $z_i$ and $t_i$ that pass these checks apart from the verification of proofs, and a witness for each statement that rule 5 or 6 forms. Then Theorem 1(a) holds with $`\varepsilon'_{ext}`$ in place of $`\varepsilon_{ext}`$, where the adversary wins if validators accept, and either extraction fails or some transaction has $\sum v_i\ne p$.

*Proof.* The proof of Theorem 1(a) uses only the body, the $z_i$, the consensus checks and the parts' witnesses, and the extractor supplies them. The solver outputs the first unbalanced transaction. No circuit evaluates $G$. ∎

So $m$ and the $d_i$, $c_i$, $N_i$ and $z_i$ can leave the chain, while $y$ and the code stay. Beyond verifying $m$ proofs and merging their ledger data, the merge proof spends one hash call per block of the body, $m$ additions in $K$, one evaluation of $`\varphi_{\gamma}(p)`$, and the checks on counts and distinctness. Its circuit computes the part proofs' own hash, so a small $`\varepsilon'_{ext}`$ is an assumption, [as usual with recursion](../../07-recursion.md).

The corollary is about balance and space. Whether $m$ and the grouping of notes are then hidden depends on the merge proof and on the ledger's signatures. The mempool still sees the whole transaction, and the identifier of the exact relation still shows that $m=1$.

## Choosing the masks

Honest parties want masks that sum to zero and are otherwise uniform. This is easy for a single wallet that hands its parts to several provers. It samples such masks itself, afresh for each transaction, and gives prover $i$ only the statement and witness of part $i$, over a private channel. The masks serve one digest $y$, and a changed body needs new ones.

Such a wallet can do without state. Let it derive the masks and the salts $\theta_i$ by a PRF, under a key used for nothing else, from an injective encoding of everything else that enters $y$: the code, $m$, $p$, the digest of the other signed data and, in order, each part's notes with their openings, fee cap, $c_i$ and $N_i$. A new input gives fresh masks and salts, and a repeated one gives the same $y$ and the same $z_i$. So the bound of Theorem 2 for a single wallet holds with the PRF's advantage added, if the simulator is told which requests repeat and a repeat has the same coalition.

Parties who distrust each other have no such dealer. Instead every pair shares a key $`k_{ij}`$, from which a PRF $F$, with injectively encoded inputs, derives a pad $`r_{ij}`$. One of the two adds the pad to its mask, and the other subtracts it. Pairwise masks serve in the same way in the secure aggregation of [Bonawitz et al.](https://eprint.iacr.org/2017/281) and in Threshold Raccoon, by [del Pino et al.](https://eprint.iacr.org/2024/184) Our proofs assume that all pairs share keys.

A session has an identifier $sid$, which contains the code, a nonce and an ordered *roster* of $m$ distinct identities, one for each part. An honest party starts each $sid$ at most once, which takes a stored counter or a preliminary round of nonces. A wallet with several parts runs one identity for each, keyed with every other part. Masks that canceled inside one wallet would expose which parts were its own, whenever its total could be guessed.

**Round 1.** Party $i$ computes its pads and its mask,

```math
r_{ij}=F_{k_{ij}}(\mathsf{mask},sid),\qquad\mu_i=\sum_{j>i}r_{ij}-\sum_{j<i}r_{ij},
```

draws a uniform salt $\theta_i$ of at least 256 bits, independently of all keys, and sends $(d_i,c_i,N_i)$.

**Round 2.** On receiving a body, party $i$ refuses it unless:

- its code and $m$ match $sid$;
- $(d_i,c_i,N_i)$ is at position $i$, and $d_i$ appears nowhere else;
- the party's owner approves it, including any outputs that the owner expects in other parts.

For the first body that passes, the party computes and stores its digest $y_i$. It then computes its *answer*: the masked value $z_i$ under $\gamma_i=G(y_i)$, the proof $\sigma_i$, the ledger data $t_i$ and its signatures. It proves only a statement that its witness satisfies, and it never answers another digest under this $sid$.

**Sending the answer.** With two masks, the party sends its answer in the clear. With one mask it uses the lock. It pads the answer to a length that depends only on $sid$, $N_i$ and $t_i$, and sends it encrypted, by a randomized symmetric scheme $\mathrm{Enc}$, under the key

```math
\kappa_i=\bigoplus_{j\ne i}F_{k_{ij}}(\mathsf{lock},sid,i,y_i).
```

For each $j\ne i$ it also sends $`F_{k_{ij}}(\mathsf{lock},sid,j,y_i)`$, its share of $j$'s key. Whoever assembles the transaction uses only the messages sent.

Thus a party sends no share of its own key. Those come from the others, and each computes its share from the digest that it saw itself. If one honest party saw a different digest, its share is the wrong one, and $\kappa_i$ stays secret. This is why the lock's input must contain everything that $\gamma$ depends on, here $y$, and the index of the party that it unlocks.

**Proving again.** For new ledger data, such as a newer anchor, and the same $y_i$, the masked value does not change. The party sends the new proof in the same way as the first, and under the same $\kappa_i$ if it uses the lock.

When all are honest and each pair holds the same key, every pad appears once with each sign, so $\sum\mu_i=0$. If all the $y_i$ are equal, the shares sent for index $i$ combine to $\kappa_i$. If also $\sum v_i=p$, then $`\sum z_i=\lambda_{\gamma}(0)+\varphi_{\gamma}(p)=\varphi_{\gamma}(p)`$, as validators require.

## Security for honest parties

Balance protects the ledger from the parties. An honest party also wants protection from the others: its value should stay hidden, and nobody else should be able to prove its part. We state the assumptions and the two games here, and the next two sections prove the theorems.

### Assumptions

Each error below is an advantage against all the instances in a game together, at that game's resources.

- **Zero knowledge, $`\varepsilon_{zk}`$.** Real proofs of true statements are indistinguishable from those of a simulator that gets no witness.
- **Simulation extraction, $`\varepsilon_{se}`$.** After proofs from that same simulator, even of false statements, the extractor returns a witness of the part's relation, with its opening $O$, for every accepted statement that was never simulated. If the simulator uses a trapdoor, this error includes that of finding one. Statements that differ in any field, $y$ included, count as different. Only Theorem 3 uses this.
- **Salted hiding, $`\varepsilon_{hid}`$.** For a uniform salt $\theta$ of at least 256 bits, used once, and any chosen $e$, the digests $H(\mathsf{part},\theta,e)$ and $H(\mathsf{pair},\theta,e)$ are indistinguishable from uniform. The second tag is for committed pads.
- **The PRF, $`\varepsilon_{prf}`$, and encryption, $`\varepsilon_{enc}`$.** Under a uniform key, $F$ is indistinguishable from a random function, and the ciphertexts of $\mathrm{Enc}$ from random strings of public length.
- **Key setup, $`\varepsilon_{key}`$.** Identity $i$ holds a key $`k_{ij}`$ for each identity $j$, and the setup is indistinguishable from the following ideal one. The adversary marks each honest pair as *matched* or *split*. A matched pair gets one uniform secret key $`k_{ij}=k_{ji}`$, and a split pair gets two independent ones. The adversary chooses all keys shared with corrupt identities.

The ledger's signing keys are independent of the salts, the masks and the $`k_{ij}`$. A wallet may derive its salts, its signing keys and the randomness of its masks and key setup from one seed, by a PRF on inputs that never repeat. That adds the PRF's advantage to Theorems 2 and 3 and to the hiding bound of Proposition 6, provided that the seed stays secret, from hired provers too.

*Generic values.* For an ideal $H$ and $N_s$ salts of 256 bits, $`\varepsilon_{hid}`$ is at most $`N_s^2/2^{257}`$ plus $`qN_s/2^{256}`$ for $q$ classical queries, or plus $`2q\sqrt{N_s}\,2^{-128}`$ for quantum ones, where $q$ includes the honest parties' other calls. This is [Corollary K3a](../quantum-proofs/quantum-oracle-kit.md#k3-closed-points) of the toolkit for quantum oracles, with the salts as keys. The quantum bound [reaches 1](../../code/commitments/masked-sum-balance/costs.out) at $2^{127}$ queries for one salt and at $2^{107}$ for $2^{40}$ salts, which is ample at P1 and short of [the aim of P2](../../conventions.md#profiles-p1-and-p2). The same count holds for 256-bit seeds, pairwise keys and lock keys, if the functions that they key are ideal hashes too.

At P2, salts of 384 bits would raise $2^{107}$ to $2^{171}$, with no further call for a pad of one asset or for the descriptor [priced below](#the-whole-circuit-and-its-proof). But the keys and the lock's shares would have to widen as well. Our prices keep salts and shares at 256 bits at both profiles.

*A sketch of how to meet the assumptions.* Parties who share no secret set up keys with a KEM. Each pair encapsulates in both directions under authenticated public keys, and derives $`k_{ij}`$ from both secrets and both ciphertexts. An adversary who replaces a ciphertext then splits the pair, but each key still depends on the secret that its holder sent. Holders decapsulate whatever the adversary delivers and use the result, so the KEM must resist chosen ciphertexts, and the derivation must be a PRF under either secret. A hybrid over the $N_c$ ciphertexts between honest identities puts $N_c$ times each of these advantages into $`\varepsilon_{key}`$, and $N_c$ times the KEM's [failure rate](../../conventions.md#decryption-failures), since a failure splits a pair that should be matched.

The usual simulator for a hash-based proof programs the proof's oracle, which is no longer available once a merge circuit verifies the proof. Theorem 2 never extracts, so it can use a *simulation trapdoor* instead, in the manner of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010): the relation also accepts a second preimage of a public random string. Nobody generates a secret, but whoever found such a preimage could forge proofs, so $`\varepsilon_{ext}`$ then includes the advantage of finding one. Theorem E.1 of [the page on unlinkable re-proofs](../zero-knowledge/unlinkable-reproofs.md) gives this simulator for the proofs built there, with errors taken against non-uniform adversaries. Theorem 3 asks for more, since it needs simulation and extraction together. Theorem 6 of [the hiding binary-field proof](../zero-knowledge/hiding-binary-iop.md) gives both against classical attackers, with a uniform public string and the proof's own hash calls as a random oracle. Its extractor observes that oracle, so the theorem does not extend to merge proofs.

### The hiding game

The adversary corrupts a fixed set of identities and carries all messages. When it first names a session, it also declares a set $C$ of positions in the roster that includes all the corrupt ones. For $i\in C$ it may query $`F_{k_{ij}}`$, under the key that $i$ holds, on any input whose session field is this $sid$. It may also ask any identity for its signatures. This covers a prover whom an honest party has hired for the session, and who sees less. Let $I$ be the set of the other positions.

For $i\in I$, the adversary has three queries, which it may make in any order across any number of sessions. In *Start* it supplies the notes, the fee cap and $c_i$, with openings of their commitments, and receives $d_i$. In *Respond* it supplies any body, the owner's approval bit, $t_i$ and $\omega_i$. In *Re-prove* it supplies new $t_i$ and $\omega_i$, and has the party prove again. The inputs must be valid: the openings are correct, the terms pass the checks on assets and ranges, and the ledger relation holds. Validity depends only on what the adversary supplies, and both worlds ignore an invalid query. Honest salts and masks are never opened later.

In the real world the protocol answers these queries. In the ideal world a simulator answers the valid ones, from $sid$, the $c_i$, $N_i$ and $t_i$, the bodies, approval bits and signatures, the marks on the pairs, and the keys that the adversary chose. It also receives the honest total

```math
V=\sum_{i\in I}v_i,
```

but only when the last member of $I$ answers, and only if the members' views *agree*. With the lock, this means that all their $y_i$ are equal. With two masks, it means that there is a coordinate in which all their $\gamma_i$ are equal.

For a single wallet the game is simpler. The adversary supplies valid inputs for all the parts and names a coalition $C$ of provers. It receives the transaction, and what the wallet gives to the members of $C$. The channels to the other provers are ideal. The simulator gets the public data, the notes and ledger witnesses of the parts in $C$, and $V$.

Whatever the simulator is given may leak. That includes $m$, the code, each $N_i$ and the grouping of tachygrams by part, and it is for the ledger to see that $c_i$ and $t_i$ reveal nothing more. A transaction that should [show its number of actions but not who contributed which](../../goals.md#r14) makes every action a part, all under one code. Each action then costs a masked value, a descriptor and a proof.

### The non-malleability game

This game is the real world of the hiding game, except that the adversary also gets all the pairwise keys and masks. It wins if it produces an accepted transaction in which some part's statement holds the descriptor $d_i$ of a member $i$ of $I$, and party $i$ never proved that statement. In particular, it wins by using $d_i$ under a digest that party $i$ has not answered.

## Hiding

Take away the hashes and the proofs, and what is left of hiding is linear algebra. Uniform masks with sum zero look independent until the last of them is used, so every answer but the last is uniform. Once it has the last, the adversary can add them all up. With one mask, the masks then cancel, whatever the challenges were. With two, the sum still contains $\sum\gamma_iu_i$. For two honest parties this is $(\gamma_1-\gamma_2)u_1$, which over a field is uniform unless the challenges are equal.

The next lemma says that this sum is all there is to learn, even if each challenge is chosen in the light of the earlier answers. In it, $g_i$ stands for the rest of an answer: the encoded value, and the pads shared with the coalition.

**Lemma 4 (masks).** Let $I$ be a finite set, and let the masks $`(\mu_i)_{i\in I}`$ be uniform with sum zero. With one mask $K$ is any finite abelian group, and with two masks it is a field. An adaptive, unbounded adversary asks each $i$ at most once: it supplies $\gamma_i$ and $g_i\in K$, and receives $`z_i=\lambda_{\gamma_i}(\mu_i)+g_i`$. Then its view has the same distribution as with the following sampler.

- Every answer but the $|I|$-th is uniform.
- The $|I|$-th answer is $`\sum_{i\in I}g_i`$ minus the earlier answers if there is one mask, or if all the $\gamma_i$ are equal. Otherwise it is uniform too.

The same holds jointly for independent sessions, and coordinate by coordinate in $`\mathbb{F}_{\pi}^l`$.

*Proof.* Fix the adversary's randomness. A transcript that is consistent with the adversary fixes the set $J\subseteq I$ that was asked, and all the $\gamma_i$, $g_i$ and $z_i$. Put $`\Lambda(\mu)=(\lambda_{\gamma_i}(\mu_i))_{i\in J}`$, a homomorphism from the zero-sum masks to $K^J$. The transcript occurs exactly when $`\Lambda(\mu)=(z_i-g_i)_{i\in J}`$. So its probability is $`1/|\mathrm{im}\,\Lambda|`$ if that vector is in the image, and zero otherwise. To find the image, let $x\in K^J$ be a target.

- If $J\ne I$, take $u=0$ and $w_i=x_i$ on $J$, and balance the sum at an index that was not asked. So $\Lambda$ is onto.
- If $J=I$, with one mask or with equal challenges, every vector in the image has sum zero. Taking $u=0$ and $w=x$ reaches every such vector.
- If $J=I$, with two masks and some $`\gamma_j\ne\gamma_{j'}`$, put $`u_j=-u_{j'}=(\sum x_i)/(\gamma_j-\gamma_{j'})`$, the other $u_i=0$, and $w_i=x_i-\gamma_iu_i$. Then $`\sum w_i=\sum x_i-(\gamma_j-\gamma_{j'})u_j=0`$, so $\Lambda$ is onto.

The sampler gives the same probabilities: $|K|^{-|J|}$ in the first and third cases, and in the second $|K|^{1-|I|}$ on the transcripts with $\sum z_i=\sum g_i$. For independent sessions and coordinates, the probabilities multiply. ∎

With one mask and different challenges, then, only the last honest answer is dangerous, and that is the one that the lock must withhold.

**Theorem 2 (hiding).** Let the parties use one mask and the lock, or two masks over a field, or the vector code with two masks. Suppose that $M$ pads are sampled, each within statistical distance $\eta$ of uniform. Then the real and ideal worlds of the hiding game can be told apart with advantage at most

```math
\varepsilon_{key}+\varepsilon_{prf}+\varepsilon_{zk}+\varepsilon_{hid}+\varepsilon_{enc}+M\eta.
```

With two masks, the term $`\varepsilon_{enc}`$ is absent. For a single wallet and any coalition of its provers, the bound is $`\varepsilon_{zk}+\varepsilon_{hid}+M\eta`$, where $M$ counts the masks that the wallet samples, with no need for a lock or a second mask. These bounds also hold for a quantum adversary whose queries in the game are classical, with each error taken against such adversaries.

*Proof.* Four changes to the real world leave the honest values only in the masked values, where Lemma 4 can deal with them.

*Game 1* uses the ideal key setup, replaces $F$ under each secret key by a random function (one for a matched pair, two for a split pair), and makes the pads uniform. Values under different $sid$ are now independent. Whether a party refuses in Round 2 depends only on data that the simulator has.

*Game 2* simulates all the honest proofs, whose statements are true.

*Game 3* replaces each honest descriptor $d_i$ by a uniform string. Salted hiding allows this, since $\theta_i$ is now used nowhere else.

*Game 4* concerns the lock, in sessions where all the pairs inside $I$ are matched. Let $h$ be the last member of $I$ to answer. When it does, all the digests $y_j$ for $j\in I$ are known. If the views do not agree, we replace the ciphertexts of $h$ by random strings.

To justify this, take $j\in I$ with $y_j\ne y_h$, and consider the random function of the pair $h,j$ at the point $(\mathsf{lock},sid,h,y_h)$. Party $h$ sends only shares for other indices. Party $j$ sent its share for index $h$ at $y_j$, and never answers another digest. So this point is used only inside $\kappa_h$, which is therefore uniform and independent of everything else. The step costs $`\varepsilon_{enc}`$, and no ciphertext is opened after being replaced.

It remains to simulate the masked values. For $i\in I$ write $`\mu_i=\mu'_i+\nu_i`$, where $\nu_i$ collects the pads shared with $C$, and $`\mu'_i`$ the *inner* pads, those shared inside $I$. All members of $I$ use one roster, because $sid$ contains it.

*All the pairs inside $I$ are matched.* The map from the inner pads to $`(\mu'_i)`$ is a homomorphism into the zero-sum vectors. It is onto: fix one index, choose its pads to give every other index its target, and set the remaining pads to zero. So $`(\mu'_i)`$ is uniform with sum zero. In Game 4 it is used only through

```math
z_i=\lambda_{\gamma_i}(\mu'_i)+g_i,\qquad g_i=\lambda_{\gamma_i}(\nu_i)+\varphi_{\gamma_i}(v_i),
```

once for each $i$, and $z_h$ is not used at all if its ciphertexts were replaced. Apply Lemma 4 to the adversary together with the rest of the game. The sampler needs $\sum g_i$ only at a last answer with views that agree, and only in coordinates where the challenges are equal. In the vector code, a coordinate of $`\varphi_{\gamma}`$ reads only that coordinate of $\gamma$. So in those coordinates

```math
\sum g_i=\lambda_{\gamma}\Big(\sum\nu_i\Big)+\varphi_{\gamma}(V).
```

The simulator is given $V$ at just that moment, and it knows the $\nu_i$, from keys that the adversary chose or from its own lazy sampling. It samples the lock's shares, encrypts and simulates proofs by itself. This is the ideal world.

*Some pair inside $I$ is split.* Then the masks no longer cancel, and even the total stays hidden. Take a connected component of the graph of matched pairs on $I$. It contains an end of a split pair: either it is all of $I$, or the pairs that join it to the rest of $I$ are split. The pad held by that end enters only one mask, so it sets the sum over the component freely. The matched pads on a spanning tree reach every zero-sum vector on the component: set the pad at a leaf, remove the leaf, and repeat. So the inner pads map onto all vectors of masks. The $`\mu'_i`$ are independent and uniform, and so are the $z_i$, which the simulator samples without $V$.

*A single wallet.* Given the masks of the coalition's parts, the others are a fixed vector plus a uniform zero-sum vector, and all the parts share one $y$. Games 2 and 3 and Lemma 4 apply.

Every reduction runs the adversary once, without rewinding, and Lemma 4 holds for unbounded adversaries. This gives the quantum case. ∎

If $C$ is empty and the honest values balance, then $V$ is the public balance $p$, and no value leaks. A coalition inside the roster can learn $V$, even if it then aborts. Totals can also be subtracted: if a second session drops one honest party and the other values stay the same, the two totals reveal that party's value. The theorem takes the corrupt set as fixed in advance, and does not cover adaptive corruption.

With two masks, the views can agree without a common digest, since one equal coordinate is enough. A birthday search finds two such digests in about $\sqrt{\pi/l}$ queries to $G$, and the adversary shows one to some honest parties and the other to the rest. Then $V$ leaks although no transaction can be formed. For the vector codes [below](#parameters-and-costs) this takes only $2^{33.5}$ queries at P1 and $2^{32}$ at P2. Using one large prime raises these to $2^{65}$ and $2^{129}$, at the price of more arithmetic. The quantum search of [Brassard, Høyer and Tapp](https://arxiv.org/abs/quant-ph/9705002) takes about $(\pi/l)^{1/3}$ queries. [That is](../../code/commitments/masked-sum-balance/costs.out) $2^{22}$ and $2^{21}$ for the vector codes and $2^{43}$ and $2^{86}$ for the large primes, all below the quantum aims of the profiles.

## Non-malleability

A part's statement contains $y$, so its proof speaks of one transaction. To use the descriptor in another, an adversary needs a new proof, and so an opening of the descriptor. Even with every key and mask, it lacks the salt.

**Theorem 3 (non-malleability of part proofs).** In the non-malleability game with $N_d$ honest descriptors, where the transaction carries its part proofs, the advantage is at most

```math
\varepsilon_{zk}+\varepsilon_{hid}+\varepsilon_{se}+\varepsilon_{pre}+N_d^2/2^{n+1},
```

where $`\varepsilon_{pre}`$ is the advantage in finding a preimage under $H$ of one of $N_d$ uniform strings, for an algorithm that runs the adversary, the simulator and the extractor.

*Proof.* The winning event can be tested efficiently, so we may simulate the honest proofs and then replace the honest descriptors by uniform strings. Salted hiding applies although the adversary knows $e_i$. Unless two of these strings are equal, only party $i$ causes simulated statements with descriptor $d_i$. So the winning statement was never simulated. Its extracted witness contains a preimage of the uniform string $d_i$. ∎

The first two steps run the adversary once, and the last reads only the extractor's output. So the bound also holds for quantum adversaries as in Theorem 2, given simulation extraction against them. The generic value of $`\varepsilon_{pre}`$, that of an ideal hash, is at most $`(q+1)N_d/2^n`$ for $q$ classical queries and $`(2q+1)^2N_d/2^n`$ for quantum ones, by [Lemma K2](../quantum-proofs/quantum-oracle-kit.md#k2-search-for-targets-fixed-in-advance), where $q$ counts the calls of the simulator and the extractor too. With $`N_d=2^{40}`$ the quantum value [reaches 1](../../code/commitments/masked-sum-balance/costs.out) at $2^{107}$ queries at P1 and $2^{171}$ at P2.

Up to a collision, $y$ in turn fixes the body that the party's owner approved in Round 2. By Lemma 2 for trees that are cut off, the outputs that were opened to the owner are also those in the witnesses extracted from the other parts.

The theorem shields the descriptor. Spend authority still comes from the ledger's signatures on $y$. A holder of a part's notes and ledger witness, such as a hired prover, can hash them under a salt of its choosing, and the signatures are all that keeps it from spending them in another transaction. Moreover, the theorem is stated for transactions that carry their part proofs. After a merge, the same argument depends on simulation extraction through the merge proof, an extra assumption.

## Why the rules are needed

A few of the protocol's rules may seem overly fussy, yet dropping them exposes our construction to short attacks. Items 1 to 3 below explain why a party answers only one digest per session, and why a single mask calls for the lock. Item 4 explains why masked values do not add across transactions. Items 5 to 7 are limits that persist even with all the rules enforced. In [the model](../../code/commitments/masked-sum-balance/attacks.out), each attack of items 1 to 4, and each attack on the other rules, succeeds once one of its own rules is disabled, and fails when any other rule is disabled instead. The model tests items 5 to 7 with every rule enforced.

**Proposition 5 (necessary rules and limits).** Each item comes with its proof. Items 1 to 3 take place in one coordinate of the vector code, in which the challenges that they name are distinct.

1. *Reusing one mask.* Two opened answers for the same mask and value give $z-z'=(\gamma-\gamma')v$, and hence $v$ modulo $\pi$. Under the lock, both answers open only if every honest party has answered both digests.
2. *Different challenges, with one mask and no lock.* With two honest parts and a matched key, the coalition removes its pads from the sum of their answers, and learns $T=\gamma_1v_1+\gamma_2v_2$. If it knows $V=v_1+v_2$ from the balance, it gets $v_1=(T-\gamma_2V)/(\gamma_1-\gamma_2)$. This is Carol's attack. [Katsumata, Reichle and Takemure](https://eprint.iacr.org/2024/1033) describe its analogue for threshold signatures.
3. *Reusing two masks.* Take two honest parts and a matched key, with the coalition's pads removed and $V$ known, and let $g(X)=w+uX+v_1X^2$ for the mask $(w,u)$ of part 1. Two answers of part 1 give two values of $g$. An answer $z_2$ of part 2, at a third challenge $\gamma$, gives $g(\gamma)=V\gamma^2-z_2$. Three values determine $g$, and so $v_1$. Here it is enough that one party answers twice.
4. *One sum over two challenges.* Suppose that a verifier checks only the total over two transactions, and that the first one's challenge does not depend on the second. Build the first unbalanced, with error $`x=\sum z_i-\varphi_{\gamma}(p)`$. Give the second a value and a public balance of zero, with $u=0$ and $w=-x$. The total always passes.
5. *Length.* Every code has $\varepsilon\ge 1/|K|$. For a fixed nonzero $\Delta\in B$, some value of $`\varphi_{\gamma}(\Delta)`$ occurs for at least a fraction $1/|K|$ of the challenges, and we take its negative as $w$, with $u=0$. So a masked value needs 16 bytes for an error of $2^{-128}$, and 32 for $2^{-256}$. This bounds our codes and not every balance check: committed pads, which have no challenge to guess, use 8.
6. *Exposed keys.* Whoever learns $sid$ and all the $`k_{ij}`$ of party $i$ computes $`\varphi_{\gamma}(v_i)=z_i-\lambda_{\gamma}(\mu_i)`$ from a transaction that has not been stripped. With our parameters for one asset, this gives $v_i$ (modulo $\pi$ in the vector codes) for almost every $\gamma$.
7. *No blame.* Let $m\ge 3$, so that a pair has outsiders in the roster, and $`j<j'`$, with ideal pads and balanced values, and let $`\mu^{*}\ne 0`$ be a mask with $u=0$. If party $j$ commits to $`\mu_j+\mu^{*}`$, then every proof verifies for its own $z_i$ and the sum fails, so validators reject proof $m$. Replacing $`r_{jj'}`$ by $`r_{jj'}+\mu^{*}`$ is a bijection that turns this run into one where $j$ is honest and $j'$ adds $`\mu^{*}`$, with the same committed masks and the same other pads. So nobody without $`k_{jj'}`$ can tell which of them cheated. The cheater still learns the ledger data and the signatures.

The binding condition is needed too: one unbound output can be enough to cheat. Suppose that in the reciprocal code one output is unbound, so that its prover may choose its asset and amount after seeing $\gamma$. Let the rest of the transaction create value in some asset, and have error $x\ne 0$. Then an output of amount $\beta>0$ in the asset $a=\gamma-\beta/x$ cancels the error, and the value stays created. The prover needs only some $\beta$ in range for which $a$ lies in $A$. With the identifiers chosen below, $A$ is a quarter of the field, so about one $\beta$ in four works.

**Assigning blame, as a sketch.** The obvious way to find a cheater is to open the pads, but by item 6 that reveals the values. Instead, when the sum fails, each party can broadcast signed hashes of its pads from Round 1, salted from the pair's key as in the next section, and prove that the mask under its descriptor is the signed sum of those pads. If all keys are matched, this costs one more proof each, and names either a party or a pair whose hashes differ. A cheater chooses the second outcome and its partner in it, since by item 7 outsiders cannot tell the two apart. A split pair of honest parties is named in the same way. Whether hiding survives this step is open.

The step commits to the pads and not to the shares of a lock, so it does not show whose share is bad. Nor does it catch a party that commits to a value other than the agreed one, which spoils committed pads as well. ValueShuffle, the mixing protocol of [Ruffing and Moreno-Sanchez](https://eprint.iacr.org/2017/238), gives the stronger guarantee that the honest parties finish, given an honest bulletin board.

## Committed pads

Go back to the first try, in which Alice publishes $v_1+r$ and Bob publishes $v_2-r$. It failed because nobody could tell whether they had used the same $r$. So let the transaction carry a salted hash of $r$, and let each of them prove that the pad they used opens it. To use a different pad, Bob must now find a collision.

There is no challenge, so the pad need only be wide enough to keep the imbalance from wrapping around, and 8 bytes will do. Bob's masked value follows from Alice's and $p$, so the two of them publish one hash and one masked value, 40 bytes in all. With more parts, every pair does the same.

### The listed form

Take one asset, with $`|\Delta|<2^{64}`$ on $B$. For each $j\ne i$, party $i$ derives a 256-bit salt and a pad $`r_{ij}\in\mathbb{Z}/2^{64}`$, and hashes them:

```math
(\theta_{ij},r_{ij})=F_{k_{ij}}(\mathsf{pair},sid),\qquad U_{ij}=H(\mathsf{pair},\theta_{ij},r_{ij}).
```

With a matched key, $`U_{ij}=U_{ji}`$. The transaction lists one such digest for each pair, and $`z_1,\ldots,z_{m-1}`$. Validators make the same checks as before on $m$, the counts $N_i$ and the entries of $p$, set $`z_m=p-\sum_{i<m}z_i`$, and verify all $m$ proofs, each for its position $i$ in the transaction and the digests listed for its pairs. The statement of part $i$ holds $m$, $i$, its $`U_{ij}`$, $N_i$, $z_i$ and the ledger data. Its relation checks the number of terms, their assets and ranges, the ledger relation, an opening of each of its $`U_{ij}`$ to a 256-bit salt and a 64-bit pad, and

```math
z_i=v_i+\sum_{j>i}r_{ij}-\sum_{j<i}r_{ij}\pmod{2^{64}}.
```

Balance needs no more than this, but the ledger's signatures do. The digest $y$ that they sign must fix each part's notes and fee cap, or a prover could redirect an output after the others have signed. So $y$ covers $m$, $p$, the digest of the other signed data, the $`U_{ij}`$ and a field $s_i$ of each part's statement. Either $s_i$ holds the part's tachygrams and fee cap in the open, or it is a pair $(d_i,c_i)$ as before, with no mask under $d_i$, which the relation opens to the part's terms.

A party uses each $sid$ for only one value. In the hiding game, the first query supplies the notes, valid as before, and returns $`(U_{ij})_j`$, $s_i$, $z_i$ and the proof. Later queries only have the party prove again. The simulator gets $s_i$ if it is in the open, so the fee cap then leaks. It gets $V$ when the last member of $I$ answers, whatever the members have seen.

**Proposition 6 (committed pads).** For a concrete $H$, and a classical or quantum adversary, the advantage in the balance game is at most $`\varepsilon_{ext}+\varepsilon_{cr}`$, where $`\varepsilon_{cr}`$ is the success probability of a collision finder that runs the adversary and the extractor once. The two worlds of the hiding game can be told apart with advantage at most $`\varepsilon_{key}+\varepsilon_{prf}+\varepsilon_{zk}+\varepsilon_{hid}`$, with quantum adversaries treated as in Theorem 2.

*Proof.* Run the adversary and the extractor. If parts $i$ and $j$ open $`U_{ij}`$ differently, output the collision. Otherwise the pads cancel, so $\Delta\equiv 0$ modulo $2^{64}$, and $`|\Delta|<2^{64}`$ gives $\Delta=0$.

For hiding, apply Games 1 and 2 of Theorem 2, and Game 3 if there are descriptors. Then replace the $`U_{ij}`$ of the pairs inside $I$ by uniform strings, one for a matched pair and two for a split pair. Their salts are used nowhere else. The inner pads now appear only in $`z_i=\mu'_i+\nu_i+v_i`$. The simulator comes from Lemma 4, with one mask and $g_i=\nu_i+v_i$, or from the case of a split pair in Theorem 2. ∎

For the opening table we take the generic value of $`\varepsilon_{cr}`$, that of an ideal 256-bit hash. It is at most $q^2/2^{257}$ for $q$ classical queries, and about $10q^3/2^{256}$ for quantum ones, by the proof of Theorem 1(c) with collisions alone. These reach 1 at about $2^{128}$ and $2^{84}$ queries, and the algorithm of [Brassard, Høyer and Tapp](https://arxiv.org/abs/quant-ph/9705002) takes about $2^{85}$. A part makes $m-1$ hash calls, and half a call more for each digest if the proof system hashes its statement in the circuit.

### The one-digest form

The list grows with the square of $m$, but validators do not need to see it. They need only know that all the parts used the same list. So publish in its place one hash chain $U$ over all the $`U_{ij}`$, taken as data in a fixed order. For $m=2$, take $`U=U_{12}`$.

The parties first exchange the $`U_{ij}`$ off chain. Party $i$ refuses a list of the wrong length, or one whose entries at its own pairs are not its own, so a wrong pad shows before anything is proved. The statement holds $U$ in place of the $`U_{ij}`$. The witness holds the list, and the relation also checks that it has $m(m-1)/2$ entries of $n$ bits each and opens $U$.

Both bounds of Proposition 6 still hold. For balance, Lemma 2 says that all the parts open $U$ to one list or give a collision, and the proof above applies to that list. In the hiding game, the first query returns $`(U_{ij})_j`$ and $s_i$, and later ones take a list and return $z_i$ and a proof. The simulator sees the list, a refusal depends only on the list and on values already returned, and $z_i$ does not depend on it, so the proof is unchanged. Parties who are shown different lists form no transaction, and $V$ still leaks.

On chain this takes $n$ bits, and 8 bytes for each part after the first. The quadratic cost has moved into the circuit, since every part hashes the whole list. At P1 a part makes $m-1+\lceil m(m-1)/4\rceil$ calls for $3\le m\le 8$, where the list fits one BLAKE3 chunk. That is 4, 6, 9 and 21 at $m=3,4,5,8$.

For larger rosters, a tree makes the cost linear. Arrange the $`U_{ij}`$ as the upper triangle of a square whose side is a power of two, and cut the square into four quarters, again and again. A node is the hash of its nonempty quarters, or equals its quarter if there is only one, and $U$ is the root. Part $i$ opens the nodes that meet row $i$ or column $i$, and its witness holds their other children, which the relation checks to have $n$ bits each. Since $m$ fixes the shape, parts $i$ and $j$ open the same nodes on the path to $`U_{ij}`$, so by Lemma 2 for trees that are cut off they reach the same value or give a collision. The parties still exchange and check the whole list, so hiding is unchanged. If $m\ge 2$ is a power of two, part $i$ meets $m/2^k$ nodes of side $2^k$. Each takes two calls, except the diagonal node of side 2, which takes none. With the $m-1$ calls for its own pads, a part makes $3m-5$ calls, which is 19, 43 and 91 at $m=8,16,32$.

In both forms the circuit depends on $m$ and $i$, and it makes at most one more call if its statement is hashed.

### The star form

If the prover of part 1 may know every net value, no pads are needed at all. With two parts that balance it knows them anyway, since $v_2=p-v_1$.

Each part $i\ge 2$ draws a fresh uniform 256-bit salt $`\theta_{1i}`$. It publishes $`U_i=H(\mathsf{pair},\theta_{1i},v_i)`$, with $v_i$ encoded injectively at a length fixed by $N_i$, and proves that $U_i$ opens to its net value. Prover 1 receives each $`(\theta_{1i},v_i)`$ over a channel that we take to be ideal. Its statement holds $m$, $p$ and all the $U_i$, and its relation opens them and checks the exact sum, for any number of assets. Every relation checks that the salts in its openings have 256 bits. Every part also has $N_i$, $s_i$, the ledger data and the checks on terms of the listed form, and validators verify all $m$ proofs with the same $U_i$. One digest can again stand for the list, if $m$ and $i$ are in every statement, every relation checks that the list has $m-1$ entries of $n$ bits each, and part $i$ opens entry $i$.

The advantage in the balance game is at most $`\varepsilon_{ext}+\varepsilon_{cr}`$, because by Lemma 2 the two openings of each $U_i$ agree or give a collision. For hiding, take a coalition without prover 1. It may send prover 1 any values of its own with a request to prove, and it sees whether prover 1 answers. So it learns one bit from each request, whether the honest total $V$ and the values that it sent add up to $p$. Up to $`\varepsilon_{zk}+\varepsilon_{hid}`$ it learns nothing more: simulate the honest proofs, and then replace each honest $U_i$ and descriptor by a uniform string. Each request tests a guess of $V$, so prover 1 answers one request for each set of notes of its own, and uses each opening that it receives only once.

### Pads or masked sums?

Committed pads need no challenge oracle, rewinding or lock, their balance needs no binding condition, and their proofs can be made before $y$ is known. A merge proof can strip their fields from the chain in the same way as the masked sum's, since the proof of balance uses only the validators' checks and the parts' witnesses. The two forms with pads need the same keys and state as the masked sum. Approval and signing still take a round. The proofs do not speak of $y$, so there is no analogue of Theorem 3, and only the signatures tie a part to its transaction. The total $V$ also leaks sooner, as soon as the $z_i$ are sent, unless the parties hold them back until they have approved a body.

Here are the bytes that [we compute](../../code/commitments/masked-sum-balance/costs.out) for one asset, at P1 / P2. The masked sum has one mask, and its ranges run from the vector code to the ring code.

| $m$ | Listed | One digest | Star, listed | Masked sum | Masked sum with descriptors |
|-|-|-|-|-|-|
| 2 | 40 / 56 | 40 / 56 | 32 / 48 | 16–24 / 32–40 | 80–88 / 128–136 |
| 3 | 112 / 160 | 48 / 64 | 64 / 96 | 32–48 / 64–80 | 128–144 / 208–224 |
| 4 | 216 / 312 | 56 / 72 | 96 / 144 | 48–72 / 96–120 | 176–200 / 288–312 |
| 16 | 3,960 / 5,880 | 152 / 168 | 480 / 720 | 240–360 / 480–600 | 752–872 / 1,248–1,368 |

If the ledger signs its tachygrams in the open, only the masked sum pays for descriptors, and it is longer than the one-digest form at every $m$. If the ledger already signs a salted digest for each part, neither pays. Then the masked sum is shorter by at most 24 bytes, and that lead is gone at five parts at P1 and at three at P2.

So for one asset, what the masked sum gains is its circuit, which depends on neither $m$ nor $i$. Its other gain is with many assets. Pads extend to them, with the same proofs, by giving each asset a coordinate of its own. That hides asset types only within a public list $A$ of $k$ assets, at $8k$ bytes for each part after the first, and at P1 a pad takes more than one call once $k>4$. The reciprocal and power codes hide them among all of a huge $A$ in one field element, and unlike the star form they need no prover who sees every value.

## Parameters and costs

Profile P1 asks for $\varepsilon\approx 2^{-128}$ with $n=256$, and P2 for $\varepsilon\approx 2^{-256}$ with $n=384$.

### Sizing the codes

A code must be wide enough for the largest imbalance. Take 4,095 actions of one term each, [our working maximum](../../conventions.md) for a transaction, together with a fee cap and the public balance. That makes $N=4097$ terms. With 51-bit range checks on all of them,

```math
|\Delta|\le 4097(2^{51}-1)<2^{63.001},
```

so $b=64$ suffices for the ring code, and $\pi=2^{64}-59$ for the vector code.

The fee cap is a term because $p$ must be under $y$, and so cannot change after signing. A fee that can be raised must enter as a committed cap, and be settled by a separate rule of the ledger, outside $y$.

For many assets we allow $N\le 2^{13}$ in the reciprocal code, and $L\le 2^{78}$ in the power code, enough for $2^{15}$ amounts of 63 bits. To keep $A$ and $\Gamma$ disjoint, the challenges are the field elements with top bit one, and asset identifiers are digests truncated to $n-2$ bits, which costs one bit of collision resistance.

The tables give the bytes of one masked value, the error rounded to a power of two, and the arithmetic that a part adds to a Boolean circuit. We [generate the circuits](../../code/commitments/masked-sum-balance/circuits.py) and [count their AND gates](../../code/commitments/masked-sum-balance/circuits.out). Our *unit* is one BLAKE3 call, which has 10,416 of them.

| Code | At P1 | Bytes | $\varepsilon$ | Units of arithmetic |
|-|-|-|-|-|
| Vector | $\pi=2^{64}-59$, $l=2$ | 16 | $2^{-128}$ | 1.1 |
| Ring | $k=192$ | 24 | $2^{-129}$ | 1.4 |
| Vector, two masks | $\pi=2^{68}-23$, $l=2$ | 17 | $2^{-134}$ | 2.4 |
| One prime, two masks | $\pi=2^{130}-5$, $l=1$ | 17 | $2^{-129}$ | 2.8 |
| Reciprocal | $\pi=2^{256}-189$ | 32 | $2^{-242}$ | 5.1 per note |
| Power | $\mathrm{GF}(2^{256})$ | 32 | $2^{-177}$ | 19 per note |

| Code | At P2 | Bytes | $\varepsilon$ | Units of arithmetic |
|-|-|-|-|-|
| Vector | $\pi=2^{64}-59$, $l=4$ | 32 | $2^{-256}$ | 2.1 |
| Ring | $k=320$ | 40 | $2^{-257}$ | 2.4 |
| Vector, two masks | $\pi=2^{66}-5$, $l=4$ | 33 | $2^{-260}$ | 4.4 |
| One prime, two masks | $\pi=2^{258}-87$, $l=1$ | 33 | $2^{-257}$ | 7.3 |
| Reciprocal | $\pi=2^{384}-317$ | 48 | $2^{-370}$ | 9.7 per note |
| Power | $\mathrm{GF}(2^{384})$ | 48 | $2^{-305}$ | 36 per note |

The circuits for one asset start from a signed 64-bit net value, and those for many assets from 63-bit amounts. Integers are multiplied by Karatsuba's method, and to reduce modulo $\pi$ the prover supplies the quotient. The power code reads an exponent three bits at a time, which takes 24 field products per note, of 6,561 gates at P1 and 13,122 at P2. Selecting each window's power from a table of eight takes the rest of its AND gates, since squarings are linear over the bits. Counting XOR gates as well, in the circuits and in the unit, lowers the figures for the other codes by about two fifths and raises those for the power code by a tenth.

The reciprocal code needs no inversion, since the prover supplies the quotient $\xi$ and the circuit checks $\xi(\gamma-a)=\beta$. That is one product per note, and one more per part for a second mask. The five terms of two inputs, two outputs and a fee cap come to 25 units at P1 and 49 at P2. In a proof system over $`\mathbb{F}_{\pi}`$ itself, each product would be a single constraint.

### The whole circuit, and its proof

If the ledger already has descriptors, hashing adds at most two calls to the arithmetic. The mask takes at most one more block under the descriptor, and $(\gamma,z)$ at most one more if statements are hashed. P2 needs a wider hash, and a BLAKE2b call has 36,288 AND gates, or 3.5 units. So for one asset, the check costs 1.1 to 3.4 units at P1 with one mask, and 2.4 to 4.4 with two masks in the vector code. At P2 these become 2.1 to 9.4, and 4.4 to 11.4.

A ledger that has no descriptors yet pays for them as well. Take a part with two inputs, two outputs and a fee cap, and hash the salt, one mask, the cap and all four note commitments. This takes 3 calls at either profile, so the check comes to 4.1 to 4.4 units at P1 and 12.6 to 12.9 at P2. The new fields of the statement take two more calls if it is hashed.

The payment circuit of [the BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md) has the power code as an option, named `bus`. Its prover multiplies directly in $\mathrm{GF}(2^{192})$. It limits a part to the fee's asset and one other, so one joint power of the net value replaces the powers of the notes. With two inputs and two outputs, and the ledger's trees sized for 100 payments per second, [it takes](../../code/shared/blake3-proof/payment/leaf_counts.out) 683 hash calls against 681 without the option, and adds 281 field products and 54 short inner products.

Parts (a) and (d) of Theorem 1 apply to this option, given correct circuits. Assets are 64-bit words, $\Gamma$ is the rest of the field, and validators derive $\gamma$ by SHAKE256 from the signed digest. That digest fixes each part's output commitments and public balance directly, and its mask and spent notes through a salted digest, which meets the binding condition. The fee cap is held in an output note. Each part subtracts its own public balance inside the circuit. In a transaction that uses the option, validators refuse the links that carry value from one part to the next, and parts without the option balance exactly, so only those with it count. All their $z_i$ are published, and validators check that their product is 1, which is the equation in the proof of (a), and which a mask of zero cannot meet. They allow $2^{13}$ terms of 51 bits, so $\varepsilon\le 2^{64}/|\Gamma|\approx 2^{-128}$. Here $H$ is BLAKE2b in the layers that validators compute and BLAKE3 in the circuit, where some calls put data in the key and need [free-start](../../conventions.md#hashes) collision resistance. The circuit has a simulation trapdoor, which $`\varepsilon_{ext}`$ covers. Hiding depends on how the masks are chosen and the answers sent, which happens outside the circuit.

What dominates, for committed pads too, is that each further part is one more proof to make, relay, verify and merge. At P1, the main shape of [the hiding binary-field proof](../zero-knowledge/hiding-binary-iop.md) proves up to 1,983 calls. By its Section 6.1 the proof has 89 kB, and takes 0.18 s to make, 2.6 ms to verify, and 1,466 hash calls to verify inside a merge proof. In the second prototype there, which only compares hash costs and which that page's theorems do not cover, a BLAKE2b proof for P2 takes 3.2 times the bytes of the BLAKE3 one and 4.9 times as long to make. Beside the 681 calls of a payment, one mask for one asset adds less than 1%, and the 43 calls of committed pads at $m=16$ add 6%. The first share is an estimate. It equates 10,416 AND gates with one call, while a block of these proofs holds a hash call, one 64-bit adder and one 64-bit AND. Of our codes, only the power code is written in the payment circuit.

### Traffic and sampling

Off chain, setting up the keys takes $m(m-1)$ KEM ciphertexts, once. With ML-KEM-768 [these come to](../../code/commitments/masked-sum-balance/costs.out) 13 kB at $m=4$ and 261 kB at $m=16$, and with ML-KEM-1024 to 19 kB and 376 kB. Each party also fetches $m-1$ public keys, of 1,184 or 1,568 bytes, and whatever authenticates them. The setup is paid once only if identities last, and then whoever sees two rosters can link a party's sessions. Fresh identities pay it in every session.

The lock's shares take $32m(m-1)$ bytes per session, which is 64 bytes at $m=2$ and 7.7 kB at $m=16$. Two masks need no shares. In the one-digest form of committed pads each party receives the list, 3.8 kB at $m=16$ and P1.

Pads are computed outside the circuit. Each coordinate is reduced modulo the number of its possible values, from a string with 256 more bits than that number has. A pad has at most $2l$ coordinates, with $l=1$ outside the vector codes, so in Theorem 2 we have $\eta\le 2l\cdot 2^{-256}$. Challenges can be sampled more roughly, because Lemma 4 holds for any challenges, and a bias only multiplies the code's error. Reduce modulo $\pi$ in the vector codes, and in the reciprocal code modulo $|\Gamma|$, adding the least element of $\Gamma$. A string that is 32 bits longer than the modulus gives each residue at most $1+2^{-32}$ times its uniform probability. So $\varepsilon$ grows by a factor of at most $(1+2^{-32})^l$, with $\Gamma$ in Lemma 3 and Theorem 1 read as the set of raw strings. Every code in the tables then needs at most 52 bytes from $G$. The challenges of the ring and power codes have no bias.

### Where the bounds reach 1

The numbers of queries given after Theorem 1 [come from its bounds](../../code/commitments/masked-sum-balance/costs.out) with $f=3$.

- Bound (b) is $q\varepsilon+4q^2/2^n$. The second summand reaches 1 at $q=2^{(n-2)/2}$, which is $2^{127}$ at P1 and $2^{191}$ at P2. Adding $q\varepsilon$ lowers the figure at P1 to $2^{126.6}$.
- Bound (c) is about $10q^2\max(\varepsilon,4q/2^n)$, since for $\ell\le 2^{20}$ its $\sqrt{\ell/|Y|}$ is below $2^{-180}$. Here $10q^2\varepsilon$ reaches 1 at $q=(10\varepsilon)^{-1/2}$, which is $2^{62.3}$ and $2^{126.3}$, and $40q^3/2^n$ reaches 1 at $q=(2^n/40)^{1/3}$, which is $2^{83.6}$ and $2^{126.2}$. At each profile the smaller figure counts.
- Bound (d) is $`q\varepsilon+\sqrt{q\varepsilon_{cr}}`$. Suppose that each run evaluates $H$ at most $q$ times, and take the generic $`\varepsilon_{cr}=(2q)^2/2^{n+1}`$. Then the square root reaches 1 at $q=2^{(n-1)/3}$, which is $2^{85}$ and $2^{127.7}$.

So the quantum bound at P2 falls a little short of $2^{128}$ queries, which would take $\varepsilon\le 2^{-260}$ and $n\ge 390$. At P1 a longer code would raise it, but with little gain overall, since a proof with error $2^{-128}$ is itself good for about $2^{64}$ quantum queries.

## Related work

The closest relative of the masked sum is the hash-based verifiable secret sharing of [Atapoor, Baghery, Cozzo and Pedersen](https://eprint.iacr.org/2023/992), which [Baghery](https://eprint.iacr.org/2023/1669) and [Cascudo, Cozzo and Giunta](https://eprint.iacr.org/2024/838) develop further. A dealer commits to shares and masks with a hash, hashes the commitments to a challenge, and publishes masked shares, which must lie on a polynomial of low degree. Each shareholder checks its own. Our scheme for a single wallet is that protocol, with a fixed sum in place of low degree, and a public proof in place of each shareholder's check.

Atapoor et al. work with the proofs on secret-shared data of [Boneh et al.](https://eprint.iacr.org/2019/188) They prove soundness asymptotically from two answers to one commitment, with a quantum random oracle and a collapsing commitment, which is the route of our quantum sketch. Theorem 1(d) is a classical form, and its count is that of the general forking lemma of [Bellare and Neven](https://doi.org/10.1145/1180405.1180453). In concurrent work, [Shoup and Smart](https://eprint.iacr.org/2023/536) give a scheme for asynchronous networks, with the challenge from a random beacon or a random oracle.

Pairwise pads that cancel go back to Chaum's dining cryptographers networks, as [Bonawitz et al.](https://eprint.iacr.org/2017/281) note. They name the aggregation of Ács and Castelluccia as the closest to theirs. ValueShuffle, by [Ruffing and Moreno-Sanchez](https://eprint.iacr.org/2017/238), uses such pads to close a joint transaction, by summing the randomness of the parties' value commitments. There each party balances on its own and the pads hide no amount, so opening them assigns blame without showing a value, which opening ours cannot do.

Commitments to pairwise masks appear in ACORN, the secure aggregation of [Bell et al.](https://eprint.iacr.org/2022/1461), whose clients also prove the sum of their committed values by adding up their responses. [Del Pino et al.](https://eprint.iacr.org/2025/849) identify who spoiled a run of Threshold Raccoon by having the signers commit to their pairwise masks and prove their responses in zero knowledge. That is the idea behind our sketch for blame.

The lock adapts a technique from threshold signatures. [Espitau, Katsumata and Takemure](https://eprint.iacr.org/2024/496) and [Katsumata, Reichle and Takemure](https://eprint.iacr.org/2024/1033) derive each signer's mask from its view of the session, so that the masks cancel only when the views agree. Our masks must be fixed before the view exists, so we derive an encryption key from the view instead. The second mask resembles the second nonce of MuSig2, by [Nick, Ruffing and Seurin](https://eprint.iacr.org/2020/1261), though there it serves unforgeability.

[Eagen, Kanjalkar, Ruffing and Nick](https://eprint.iacr.org/2022/510) check the balance of many assets with reciprocals in Bulletproofs++, and also discuss the product that is our power code. [Bootle et al.](https://eprint.iacr.org/2018/380) prove such products with committed exponents. Sums of reciprocals also underlie the lookup argument of [Haböck](https://eprint.iacr.org/2022/1530), and [Hafezi, Anthoine, Campanelli and Fiore](https://eprint.iacr.org/2025/1876) survey that family.

Zcash's Sapling and Orchard protocols check balance with additive commitments, closed by a binding signature. For use within one run of a protocol, additive commitments can also be built from a random oracle, as [Cascudo et al.](https://eprint.iacr.org/2018/983) and [Baum and Zok](https://eprint.iacr.org/2026/337) show.

## Lean

[The Lean files](../../lean/commitments/masked-sum-balance) prove the classical results on balance. These are Lemmas 1 to 3, parts (a), (b) and (d) of Theorem 1 with the bound that joins (a) and (d), and the balance of committed pads in the listed, one-digest, tree and star forms. The model has the body, the relation of a part and the validators' rules, for any family of codes and any public balance. The exact relation enters as a code with no mask, which gives rule 6 at $m=1$. The ledger relation and the proof system are arbitrary, the extraction error is a term of the bound, and the results on committed pads take the witnesses as given and show that the values balance or the witnesses hold a collision. The errors in the tables are proved as upper bounds at both profiles, up to a factor $1+2^{-56}$, with the moduli proved prime, and a small scheme at P1 meets all the hypotheses of Theorem 1. In it the honest transaction of Alice and Bob passes, a correct guess of the challenge wins, and one query breaks balance under a hash that reads only the salt of a descriptor.

For hiding, they prove Lemma 4, and the last step of Theorem 2 and of Proposition 6: from uniform pads, with matched and split pairs, the simulator reproduces the masked values given only the honest total. There the sessions are fixed in advance and share one code, each party answers at most once in its session, and the lock is ideal: in a session of matched pairs, it withholds the last answer unless all the digests are equal. Carol's two requests are worked out for the lock and for two masks over a field: values with the same total give her the same view, and so do any values if the challenges differ or the pair is split. They also check the algebra of items 1, 3 and 5 of Proposition 5, show for item 2 that without the lock Carol tells apart two pairs of values with the same total, and check the attack on an unbound output.

Theorem 1(c), the bounds for a whole chain, the count for the calls of a whole hash after Lemma 3, the modeling of a merge proof in the corollary on stripping, Games 1 to 4 of Theorem 2, the case of a single wallet, with or without state, and Theorem 3 are argued on paper.
