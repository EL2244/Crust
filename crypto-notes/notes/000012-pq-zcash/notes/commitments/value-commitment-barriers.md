# Three barriers for value commitments

A shielded transaction hides its amounts, yet everyone must be able to check that they add up. Pedersen commitments make this look easy. In [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, each *action* (one spend or one output) carries a 32-byte commitment to its value. A validator adds the commitments in a *bundle*, the actions of one transaction, and a 64-byte *binding signature* shows that the sum opens to the public balance, as in Sapling and Orchard before it. We call making that signature *closing* the bundle. Because the commitments add, parties who distrust each other can prove their actions separately and balance them afterward, outside the proofs.

How much of this could a [replacement made of hashes or lattices](../../02-commitments.md) keep? We prove three limits, and all three come from one tension. Suppose that an attacker can find two sets of openings that look alike to the verifier. If their values have different sums, it closes for one and submits the other, and the books no longer balance. If the sums always agree, then the search itself tells it something about hidden values. A scheme has to make that search expensive, and each barrier says what doing so costs.

**Strangers need key agreement.** Two *strangers*, parties who share no secret, each commit to a random bit and try to close with balance 1. If they succeed, each knows the other's bit, and hiding says that an eavesdropper does not. So balancing hidden values, over a public channel with known senders, is a form of key agreement. The phenomenon is known, and Theorem 1 works it out for this setting.

**A sum needs a large group.** Suppose that the verifier looks only at the sum of the commitments, in a group with known coordinates, such as the vectors modulo an integer in which lattice commitments add. Suppose also that any honest commitments can be closed under any message. Then the group must grow with the number of terms (Theorem 2). At 128 bits of security, against attackers with as much memory as time, an element needs more than 44 bytes for sums of 4 terms, 73 for 16 and 165 for 2,048, where a Pedersen commitment takes 32 for any number. For two terms it needs more than 30, and we do not know whether 32 can be reached.

**Closing late from a hash takes many bytes.** Suppose that the parties commit independently, each on its own domain of a random oracle, and later close from what they already hold, without a further proof. Suppose that security rests on the oracle alone, with hiding in a strengthened form. Then, asymptotically, $\lambda$ bits of security against attackers with unlimited computation, who pay only for queries, need $\Omega(\lambda^2/\log q)$ bits of closing data per commitment, where $q$ is the number of queries that it takes to commit, and a bundle makes at most $2^{\lambda/8}$ in all (Theorem 3).

A toy scheme meets the theorem's hypotheses, which ask for balance only against honestly made commitments, with the actions' proofs taken as ideal and the attackers' queries classical (Proposition 2). At $\lambda=128$ it commits with $q=134$ queries and closes with 1,608 bytes per commitment. Against $2^{128}$ quantum queries it would need about 5,280. At $q=134$, and with 256 queries per commitment in all, our bound is 216 bytes per commitment in a bundle of two, and 177 in a bundle of 2,048. With curves, 64 bytes close the whole bundle. The queries of an action proof that uses the hash as a black box count in $q$. At the several million that a typical hash-based prover makes, the two bounds fall to 47 and 34 bytes.

Each barrier also shows the way around it. Strangers can pay for a round of key encapsulation. [Our lattice value commitment](lattice-value-commitment.md) pays for a larger group, and [masked sums](masked-sum-balance.md) make their proofs after the bundle has been composed. One wallet that builds a whole transaction knows every opening, so it needs no key agreement, and it escapes the third barrier too if it derives its commitments from a shared seed or proves the sum afterward. [The programs for this page](../../code/commitments/value-commitment-barriers/README.md) compute its figures.

## A. Common definitions

A barrier needs a definition loose enough to cover schemes that look nothing like Pedersen's. Logarithms are to base 2, $e$ is Euler's number, and $`[n]=\{1,\ldots,n\}`$.

**Balance schemes.** A *balance scheme* has four parts.

- $\mathsf{Commit}(v;\rho)$ takes randomness $\rho$ and a value $v$ from a fixed set of *admissible* integers, and outputs a commitment $cv$. The committer's *view* $x$ holds $v$, $\rho$ and its oracle queries with their answers.
- $`\mathsf{Msg}(cv_1,\ldots,cv_n,v_{bal},aux)`$ is a public function that gives the bundle's message $msg$, from the commitments, the public balance $`v_{bal}`$ and a free string $aux$.
- $`\mathsf{Bind}(x_1,\ldots,x_n,v_{bal},msg)`$ closes the bundle. It is any randomized procedure on the views, and it outputs *closing data* $\sigma$. The *closer* that runs it may be a single wallet, or a protocol of any number of rounds.
- The verifier $`\mathsf{V}(cv_1,\ldots,cv_n,v_{bal},msg,\sigma)`$ is public and deterministic.

All four may use public parameters $pp$, a string known to everybody and independent of all oracles, values and randomness. In Tachyon, $cv$ is a Pedersen commitment, $\sigma$ is a Schnorr signature, and $msg$ is the signed digest, which covers the commitments and the value balance.

**Action proofs.** Each action comes with a proof that ties its commitment to a value. We take these proofs to be *ideal*: a commitment is admitted if its submitter holds a view consistent with the oracles, its value is the value in that view, and no proof string is published. This is generous to the scheme, since [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show that no succinct argument covers all relations that query a random oracle. Real proofs fit too, if they use the hash as a black box. The proof string then counts as part of $cv$, and the prover's queries count as queries of $\mathsf{Commit}$. A proof whose circuit computes the hash from its code does not use it as a black box, and our results on random oracles do not cover it.

**Balance.** In the *balance game*, the attacker outputs the views $x_1,\ldots,x_n$ of distinct honest runs of $\mathsf{Commit}$, with values $v_j$ and commitments $cv_j$, together with $`(v_{bal},aux,\sigma)`$. The game sets $`msg=\mathsf{Msg}(cv_1,\ldots,cv_n,v_{bal},aux)`$. The attacker wins if $\mathsf{V}$ accepts and $`\sum_jv_j\ne v_{bal}`$. The *balance error* $\beta$ bounds the probability that it wins. In the game *with repeats*, one run may be listed several times.

This attacker is a weak one, since it submits only honest commitments, and that makes a lower bound stronger. A scheme that keeps balance against arbitrary attackers keeps it in this game, and also in the game with repeats if its consensus rules admit them.

**Hiding.** A *hiding game* draws a uniform bit $b$, which selects the hidden values. An *observer* tries to guess it. The observer's advantage is its probability of outputting $b$, minus $1/2$, and $\varepsilon$ bounds that advantage. Each section says what the observer sees. Hiding in each game follows from the usual requirement, that outsiders learn only the sum of the honest values. The one exception is the *observable* game of Section D.

**Completeness.** The *completeness error* $\gamma$ bounds the probability that an honest, balanced bundle is rejected.

Each barrier says that, unless the scheme pays a certain price, $\beta$, $\varepsilon$ and $\gamma$ cannot all be small. To give the price in bytes, we take $\lambda$ *bits of security* to mean that $\beta,\varepsilon\le Q/2^{\lambda}$ against attackers that do $Q$ units of work. The unit is a commitment in Section C and an oracle query in Section D.

Honest parties are classical throughout. So are the attackers that we construct, apart from one remark in Section C, and a scheme that resists quantum attackers must resist these too. In the results on random oracles, an attacker pays for its queries and has unlimited computation.

## B. Key agreement

Suppose that $A$ and $B$ each choose a random bit as their value, and try to close a bundle with balance 1. Half the time their bits are equal, the verifier rejects, and they try again. Otherwise it accepts, and everyone learns that the bits are $(0,1)$ or $(1,0)$. Each of the two knows which, because each knows its own bit. Nobody else does, because both cases have the same sum. So $A$ and $B$ now share a secret bit. Balance makes them agree on it, and hiding keeps it secret.

### Model

Parties $A$ and $B$ hold bits $v_A,v_B$ and randomness. They share $pp$ and possibly a random oracle $H$ on a finite domain, and nothing else: the input and randomness of $A$, those of $B$, $pp$ and $H$ are mutually independent. They commit, close for $`v_{bal}=1`$ and publish the result, in any order and any number of rounds. A public key counts as a message, made afresh in each run. The bits can stand for other values. If $A$ holds $a_0$ or $a_1$ and $B$ holds $b_0$ or $b_1$, where $a_0\ne a_1$ and $`a_0+b_1=a_1+b_0=v_{bal}`$, nothing below changes.

Their channel is public and *sender-identified*. That is, every message is appended to a public transcript $\tau$, and its sender is determined by the transcript so far. Its content is a function of the sender's input, randomness and oracle answers, and of the transcript so far. Labeled messages that are sent in rounds fit, with silence counted as a message. The bit $acc$ says whether $\mathsf{V}$ accepts with $`v_{bal}=1`$, and is a function of $(pp,H,\tau)$.

For uniform independent $(v_A,v_B)$, let $bal$ be the event $v_A+v_B=1$, which has probability $1/2$. We assume three things of the scheme.

- Completeness: $\Pr[acc\mid bal]\ge 1-\gamma$.
- Balance: $\Pr[acc\mid\neg bal]\le\beta$. This follows from balance against an attacker that runs both parties, as the one in the balance game can.
- Hiding: on inputs $(b,1-b)$, an observer that sees $\tau$ has advantage at most $\varepsilon$ in guessing $b$.

The key agreement protocol $\Pi_r$ runs the scheme up to $r$ times, with fresh uniform bits and fresh randomness. At the first accepted run, whose index we call $I$, the parties set $K_A=v_A$ and $K_B=1-v_B$. If no run is accepted, they abort.

### The reduction

Part (a) of the theorem says that $\Pi_r$ is a key agreement. Parts (b) and (c) draw the usual consequences: the scheme cannot be unconditionally secure, and if it rests on a random oracle alone, then an observer needs only on the order of the square of the parties' queries, as with Merkle's puzzles.

**Theorem 1 (key agreement).** In the model above:

- (a) In $\Pi_r$, $\Pr[\text{abort}]\le 2^{-r}+\gamma$ and $\Pr[\text{no abort},K_A\ne K_B]\le r\beta/2$. For every eavesdropper $E$, $\Pr[\text{no abort},E=K_A]-\Pr[\text{no abort}]/2\le r(\varepsilon/2+\beta/4)$, where $\varepsilon$ is taken against observers that run $E$ and at most $r$ honest runs.
- (b) Against observers with unlimited computation and unlimited queries, $\varepsilon\ge 1/2-\gamma/2-\beta$.
- (c) Suppose that each party makes at most $z$ oracle queries, counting those needed to evaluate $acc$, and let $`0<\delta<1/2`$. Against observers with unlimited computation and $400z^2/\delta^2$ queries, $\varepsilon\ge 1/2-\gamma/2-\beta-2\delta$. This also holds if the parties use an ideal proof functionality at any time, with the queries of the proved relations counted in $z$.

For example, if each party makes $z=1024$ queries, then $\delta=1/16$ gives an observer that makes $2^{36.6}$. When $\beta$ and $\gamma$ are negligible, that is enough to guess the hidden bit about seven times in eight. In bits of security, suppose that $\varepsilon\le Q/2^{\lambda}$ against $Q$ queries and $\beta+\gamma/2\le 1/50$. Then $\delta=1/6$ gives $z\ge 2^{\lambda/2-8.3}$, so at $\lambda=128$ one of the parties must make more than $2^{55}$ queries. The quadratic count is that of [Barak and Mahmoody](https://eprint.iacr.org/2008/032), and it improves on the sixth power of [Impagliazzo and Rudich](https://doi.org/10.1145/73007.73012).

*Proof of (a).* Let $\xi=(pp,H)$, and let $`\gamma_{\xi}`$ be the completeness error given $\xi$, so that $`\mathbb{E}\gamma_{\xi}\le\gamma`$. Given $\xi$, the runs are independent, and each is rejected with probability at most $`(1+\gamma_{\xi})/2`$. The map $g\mapsto((1+g)/2)^r$ is convex on $[0,1]$, so it lies below the chord $2^{-r}(1-g)+g$. Averaging over $\xi$ gives the bound on aborts. The keys differ only if some run is accepted with $\neg bal$, which has probability at most $\beta/2$ per run.

For secrecy, fix $i\le r$ and let $bal_i$ be the event $bal$ in run $i$. We turn $E$ into an observer $D_i$, which plays runs $1,\ldots,i-1$ itself and uses the transcript from the hiding game as run $i$. If $I=i$ it outputs the guess of $E$, and otherwise a random bit. The earlier runs are independent of $bal_i$, so hiding gives

```math
\Pr[I=i,E=K_A\mid bal_i]+\frac{1}{2}\big(1-\Pr[I=i\mid bal_i]\big)\le\frac{1}{2}+\varepsilon.
```

Hence $\Pr[I=i,E=K_A\mid bal_i]-\Pr[I=i\mid bal_i]/2\le\varepsilon$. Given $\neg bal_i$, the same difference is at most $\Pr[I=i\mid\neg bal_i]/2\le\beta/2$. Average the two cases and sum over $i$. ∎

For the other two parts we go the opposite way. An eavesdropper on a single run of the protocol gives an observer for the hiding game.

**Lemma 1 (from eavesdropper to observer).** In $\Pi_1$, let $s_A=K_A$ and $s_B=K_B$ if $acc$, and let $s_A=s_B=\bot$ otherwise. Suppose that $s_E$ is computed from the public data and $\Pr[s_E\ne s_B]\le\beta/2+\delta$. Then $\varepsilon\ge 1/2-\gamma/2-\beta-2\delta$, against observers that can compute $s_E$.

*Proof.* The observer outputs $s_E$ if it is a bit, and a random bit otherwise. The hiding game is $\Pi_1$ conditioned on $bal$, and the conditioning at most doubles the probability that $s_E\ne s_B$, to $\beta+2\delta$. Given $bal$, we have $s_B=b$ on $acc$ and $s_B=\bot$ otherwise. An observer that held $s_B$ itself would therefore be right with probability $\Pr[acc\mid bal]+\Pr[\neg acc\mid bal]/2\ge 1-\gamma/2$. Using $s_E$ instead loses at most $\beta+2\delta$. ∎

*Proof of (b).* The observer imagines a new party $A$ that fits the transcript, and that party agrees with $B$ as often as the real one does. Fix $\xi=(pp,H)$, which the observer reads whole, and let $R_A,R_B$ be the two parties' pairs of input and randomness. By induction on the messages, the set of $(R_A,R_B)$ consistent with a prefix of the transcript is a product set: the next message has a known sender, so it restricts only that party's factor. Thus $R_A$ and $R_B$ are independent given $(\xi,\tau)$. The observer samples $`R'_A`$ from the distribution of $R_A$ given $(\xi,\tau)$, and lets $s_E$ be the output of $A$ on it. Then $(s_E,s_B)$ is distributed as $(s_A,s_B)$, and $\Pr[s_A\ne s_B]\le\beta/2$. Apply Lemma 1 with $\delta=0$. ∎

*Proof of (c).* We use Theorem 3.1 of [Barak and Mahmoody](https://eprint.iacr.org/2008/032). It says that if two parties make $n_A$ and $n_B$ oracle queries, and their outputs agree with probability $\rho_0$, then for $`0<\delta<\rho_0`$ an eavesdropper with $400n_An_B/\delta^2$ queries outputs $s_B$ with probability at least $\rho_0-\delta$. Apply this for each $pp$ and average; where $\rho_0\le\delta$ the bound is trivial. The average of $\rho_0$ is at least $1-\beta/2$, so Lemma 1 applies.

An ideal proof functionality takes a statement and a witness from one party, and announces the statement and whether the relation holds. In $\Pi_1$ both parties follow the protocol, so the prover can evaluate the relation itself and announce the same pair. This removes the functionality, and leaves the joint distribution of the transcript and outputs unchanged. ∎

**More parties.** Split the honest parties and their honest helpers into two sides, each with a committer, and fix all values except one on each side. Let $A$ play one side together with the corrupt parties, honestly, and let $B$ play the other. We need two conditions. First, the sides share no secret, even given what the corrupt parties hold. That is, $A$ can begin by drawing and publishing the corrupt parties' initial state, and each side can then draw its own from that state, the oracle and independent randomness. Second, every message that enters or leaves the side of $B$ is sender-identified, and is either public or exchanged with a corrupt party. These messages and the public ones form a transcript as in the model, and the corrupt coalition sees all of it. So Theorem 1 applies to hiding against the coalition, with $z$ counting the queries of all the parties that $A$ or $B$ plays.

### Meeting the barrier, or avoiding it

Parts (a) and (b) use no property of the commitments, so they hold for every balance scheme in the model, whatever it rests on. Part (c) is a case of a general fact, proved by [Haitner, Omri and Zarosim](https://eprint.iacr.org/2012/573): a random oracle does essentially nothing for two semi-honest parties with no private inputs.

Key agreement between pairs of parties is also enough, and no trusted party is needed. On curves, [Ruffing and Moreno-Sanchez](https://eprint.iacr.org/2017/238) show this with ValueShuffle, where strangers exchange keys and then compute a secure sum of their blinding factors. [Committed pads and masked sums](masked-sum-balance.md) do it with hashes, and a KEM can supply their keys. A key shared out of band, a private channel to the closer, or one wallet that plays both parties steps outside the model.

So does an anonymous bulletin board, or an anonymous channel to a coordinator. When a message could have come from either party, the consistent pairs $(R_A,R_B)$ no longer form a product set. Indeed, anonymous channels give unconditional key agreement, an idea of [Alpern and Schneider](https://doi.org/10.1016/0020-0190%2883%2990029-7) that [Ishai, Kushilevitz, Ostrovsky and Sahai](https://eprint.iacr.org/2006/084) develop. Finally, part (c) treats the hash as a black box, and does not cover proof strings that depend on its code.

### A party that goes offline

It would be convenient for a holder to commit, send whatever is needed for closing, and leave before its partners are chosen. But whoever can finish the bundle can then finish it in private, with partners and values of their own, and see whether it verifies. [Halevi, Lindell and Pinkas](https://eprint.iacr.org/2011/157) study this kind of leak in general, for protocols in which each party connects only once.

**Proposition 1 (offline holder).** Let a holder's value be $v^b$, for two values $v^0\ne v^1$. Suppose that its last message precedes the choice of its partners, and that a finisher who has its messages can play all the partners. Let the finisher choose admissible values for them with total $w$, where $`v_{bal}=v^1+w`$ is a public balance that either party names independently of $b$. Let $\gamma$ bound the completeness error of closing that bundle when $b=1$. Then the finisher guesses $b$ with advantage at least $1/2-(\gamma+\beta)/2$.

*Proof.* The finisher commits to its values, closes for $`v_{bal}`$, and outputs 1 if $\mathsf{V}$ accepts and 0 otherwise. If $b=1$, it errs with probability at most $\gamma$. If $b=0$, acceptance wins the balance game for an attacker that plays all the roles, so it errs with probability at most $\beta$. ∎

When the holder's value has many possibilities, each closing tests one guess.

## C. Group size

Now take a verifier that, like Tachyon's, adds the commitments and checks only their sum. It cannot tell apart two sets of commitments with the same sum. In a group with coordinates, such sets can be found one coordinate at a time.

Here is a small case, in which commitments are pairs of digits, added modulo 10. Make many honest commitments, each to a random bit. Sort them by the first digit, pair up those that agree, and subtract. The differences have first digit 0, so sort them by the second digit and pair up again. We might find

```math
(3,7)-(3,2)=(0,5)=(8,9)-(8,4),
```

and so $(3,7)+(8,4)=(3,2)+(8,9)$. If the two commitments on the left hide a different total from the two on the right, we close for one side and submit the other. Could a clever scheme arrange that the totals always agree? Then we could slip someone else's commitment into our list, and whenever it landed in such an equation, our three values would give away the fourth.

With about $B$ buckets, each round of sorting clears about $\log B$ bits and doubles the number of terms. An attacker can afford nearly $2^{\lambda}$ buckets, so each doubling of the bundle puts a little under $\lambda$ more bits of group within its reach. This is [Wagner](https://doi.org/10.1007/3-540-45708-9_19)'s generalized birthday algorithm, which has long been known to force large groups on sums of hashes. For the AdHash of [Bellare and Micciancio](https://doi.org/10.1007/3-540-69053-0_13), which adds any number of hashes modulo an integer, [Lewi, Kim, Maykov and Weis](https://eprint.iacr.org/2019/227) recall a modulus of more than 1,600 bits at 80-bit security. The usual analysis of the algorithm assumes uniform inputs. A lower bound must hold however the commitments are distributed, so we use a variant that succeeds on every list.

### Model

A finite abelian group $G$ is *explicit* if it comes with an efficiently computable isomorphism onto a product of cyclic groups, $`\mathbb{Z}_{q_1}\oplus\cdots\oplus\mathbb{Z}_{q_t}`$. A group given by coordinates, such as the $`\mathbb{Z}_q^t`$ in which lattice commitments add, is explicit as it stands, and the costs below are for this case.

Let $G$ be explicit, and let a public map $\phi$ send commitments to $G$. The scheme is *sum-checked for $k$ terms* if $`\mathsf{V}(cv_1,\ldots,cv_k,v_{bal},msg,\sigma)`$ is a function of $`(\sum_j\phi(cv_j),v_{bal},msg,\sigma)`$.

[Pedersen](https://doi.org/10.1007/3-540-46766-1_9) commitments get by with 32 bytes because their isomorphism is the discrete logarithm, the very problem on which their binding rests. A post-quantum scheme has little room to do the same. [Cheung and Mosca](https://arxiv.org/abs/cs/0101004) extend [Shor](https://doi.org/10.1109/sfcs.1994.365700)'s algorithm to compute the isomorphism, in quantum polynomial time, for any abelian group with unique encodings, efficient addition and a known generating set. [Alamati, Montgomery and Patranabis](https://eprint.iacr.org/2019/608) state that result and apply it to homomorphic primitives in their Section 5. In such a group the attackers below become quantum, and the bounds hold up to a small multiple of that algorithm's failure probability, summed over its uses. Each entry of their list then takes a quantum computation, so the $\lambda$ of the bounds is the level asked against quantum attackers. At $\lambda=64$, the quantum aim of [profile P1](../../conventions.md#profiles-p1-and-p2), Theorem 2a below gives only 20, 33 and 69 bytes for 4, 16 and 2,048 terms.

Fix two admissible values $v^0\ne v^1$. In the hiding game of this section, the observer sees one commitment to $v^b$.

We need a little more than ordinary completeness. Our attacker picks its commitments from a long list, and closes for one set under the message that belongs to another. The *selected completeness* game asks that closing still work.

1. The game makes $L$ independent honest commitments, to $v^{b_1},\ldots,v^{b_L}$ for uniform bits $b_i$.
2. A *composer*, which sees only the commitments, outputs two lists $N,P$ of $k$ indices each, and a string $aux$. Indices within a list are distinct, except in the game with repeats.
3. The game sets $`v_{bal}=\sum_{i\in N}v^{b_i}`$ and $`msg=\mathsf{Msg}(cv_P,v_{bal},aux)`$, where $cv_P$ is the tuple of commitments listed by $P$. It runs $\mathsf{Bind}$ on the views in $N$ with $`(v_{bal},msg)`$, to get $\sigma$.

The error $`\gamma^{*}`$ bounds the probability that $`\mathsf{V}(cv_N,v_{bal},msg,\sigma)`$ rejects. If the completeness error is at most $\gamma$ for every such tuple of honest views and every $msg$, then $`\gamma^{*}\le\gamma`$. That is the case for a binding signature, which can sign any message. It fails for a scheme in which $\sigma$ lists the commitments and $\mathsf{V}$ checks them against the digest $msg$. Such a verifier really reads each commitment, so its $`\gamma^{*}`$ is near 1, and the bounds say nothing about it.

### Finding equal sums

We need more than one equation. For the argument about hiding, a planted commitment must be likely to appear in one. The next lemma finds disjoint equations that cover three quarters of any list.

**Lemma 2 (disjoint pairing).** Let $a,B\ge 1$ be integers, $|G|\le B^a/2^{a-1}$ and $L=2^{a+2}B$. From any $g_1,\ldots,g_L\in G$ one can compute, with $a$ sorts and fewer than $L$ subtractions, $3B$ pairs $(P,N)$ of index sets with $|P|=|N|=2^{a-1}$ and $`\sum_{i\in P}g_i=\sum_{i\in N}g_i`$. All $6B$ sets are pairwise disjoint.

*Proof.* We keep the list inside a *box*, which shrinks at each of $a$ levels. Write coordinates as integers in $[0,q_i)$. For $1\le W\le q_j$, the box $S(j,W)$ is the set of elements whose coordinates before $j$ are 0 and whose coordinate $j$ is below $W$. Put $W_j=W$ and $W_i=q_i$ for $i>j$, so that $`|S|=\prod_{i\ge j}W_i`$. Both $G$ and $`\{0\}`$ are boxes.

*One level.* We split a box $S$ into at most $B$ buckets, and find a box $S'$ such that for any $g,h$ in one bucket, $g-h$ or $h-g$ lies in $S'$. If $|S|\le B$, we use singletons and $`S'=\{0\}`$. Otherwise a bucket fixes as many whole coordinates as it can, and an interval of the next one. Let $i$ be least with $`\prod_{l=j}^iW_l>B`$, and put

```math
\Pi=\prod_{l=j}^{i-1}W_l\le B,\qquad u=\lfloor B/\Pi\rfloor\ge 1,\qquad w=\lceil W_i/u\rceil.
```

A bucket fixes coordinates $j,\ldots,i-1$, and which of $u$ consecutive intervals of width $w$ holds coordinate $i$. So there are at most $\Pi u\le B$ buckets. Within a bucket, subtracting the element with the smaller coordinate $i$ from the other lands in $S'=S(i,w)$.

It remains to see how much the rounding costs. Since $W_i>B/\Pi\ge u$, we have $W_i\ge u+1$, which gives $(u+1)(W_i+u-1)\le 2uW_i$. With $w\le(W_i+u-1)/u$ and $`B/\Pi<u+1`$,

```math
\frac{|S'|}{|S|}=\frac{w}{\Pi W_i}<\frac{(u+1)(W_i+u-1)}{B\,uW_i}\le\frac{2}{B}.
```

*All levels.* Start with the list of $L_0=L$ elements, in the box $S_0=G$. At each level, sort the list by bucket, pair the entries of each bucket disjointly, and keep the differences. After $a-1$ levels the box has size at most $\max(1,|G|(2/B)^{a-1})\le B$, so level $a$ leaves only zeros. By induction, an entry of level $l\ge 1$ is a sum of $2^{l-1}$ inputs minus a sum of $2^{l-1}$ others, and different entries use disjoint indices.

Each bucket leaves at most one entry unpaired, so the lengths of the lists satisfy $`2L_l\ge L_{l-1}-B`$. Hence $2^aL_a\ge L-(2^a-1)B>3L/4$, so $L_a\ge 3B$, and we keep the first $3B$ entries. The number of subtractions is below $L/2+L/4+\cdots=L$. ∎

Bucketing, with a loss of at most one entry per bucket at each level, is the step of the [Blum–Kalai–Wasserman](https://doi.org/10.1145/792538.792543) (BKW) algorithm, which combines one member of a bucket with each of the others. We pair the members disjointly instead, so that no index is used twice. [Ducas, Engelberts and Loyer](https://eprint.iacr.org/2025/575) prove this form of the step correct for arbitrary inputs in their Lemma 3.2, and [Joux, Kippen and Loss](https://eprint.iacr.org/2024/282) analyze Wagner's algorithm concretely over $`\mathbb{Z}_p`$.

### The bound

Theorem 2 has two forms, and the first uses only distinct commitments.

**Theorem 2a (group size).** Let the scheme be sum-checked for $k=2^{a-1}$ terms in an explicit group $G$, and let $\ell\ge a+2$ be an integer with $\log|G|\le a(\ell-a-3)+1$. Then

```math
\beta+\gamma^{*}+\frac{4}{3}\varepsilon\ge\frac{1}{2}.
```

Here the balance attacker, the composer and the observer each use at most $L=2^{\ell}$ commitments, $L$ evaluations of $\phi$ and of the isomorphism, $L$ subtractions, $a$ sorts, and memory for $O(L)$ group elements. The balance attacker also closes one bundle.

In particular, suppose that $\beta,\varepsilon\le Q/2^{\lambda}$ against such attackers that make $Q$ commitments, that $`\gamma^{*}\le 1/5`$, and that $\lambda\ge a+5$. Then

```math
\log|G|>a(\lambda-a-6)+1.
```

*Proof.* Put $B=2^{\ell-a-2}$. Then $L=2^{a+2}B$ and $\log(B^a/2^{a-1})=a(\ell-a-3)+1$, so Lemma 2 applies.

*Balance.* The attacker makes $L$ honest commitments to $v^{b_i}$ with uniform bits, runs Lemma 2 on the $\phi(cv_i)$, and picks one of the $3B$ pairs $(P,N)$ uniformly. It fixes any $aux$, puts $`v_{bal}=\sum_{i\in N}v^{b_i}`$ and $`msg=\mathsf{Msg}(cv_P,v_{bal},aux)`$, and runs $\mathsf{Bind}$ on the views in $N$. Then it outputs the views in $P$, with $`(v_{bal},aux,\sigma)`$. The choice of $(N,P,aux)$ uses only the commitments, so $\mathsf{V}$ accepts for $N$ except with probability $`\gamma^{*}`$. It then accepts for $P$ too, because the sums in $G$ agree.

Call the pair *even* if $`\sum_{i\in P}b_i=\sum_{i\in N}b_i`$, and let $p$ be the probability of that. As $|P|=|N|$, the two sides of an uneven pair have different sums of values. So $`\beta\ge 1-p-\gamma^{*}`$.

*Hiding.* The observer plants the commitment that it was given at a uniform index $`i^{*}\in[L]`$, makes the other commitments itself, and runs Lemma 2. The list is distributed as above, and is independent of $`i^{*}`$. Exactly $3L/4$ indices lie in some pair, so whatever the list, $`i^{*}`$ is covered with probability $3/4$, and then its pair is uniform. If $`i^{*}`$ is covered, the observer outputs the bit that makes the pair even, if there is one, and it is right whenever the pair is even. If $`i^{*}`$ is not covered, it outputs a random bit. So $\frac{3}{4}p+\frac{1}{8}\le\frac{1}{2}+\varepsilon$, that is, $p\le\frac{1}{2}+\frac{4}{3}\varepsilon$. Together with the bound on $\beta$, this gives the inequality.

For the last claim, take $\ell=\lambda-3$. The left side is then at most $`7/24+1/5<1/2`$, so the hypothesis on $|G|$ must fail. ∎

### Sizes

The table gives the bound $a(\lambda-a-6)+1$, with bytes rounded down ([script](../../code/commitments/value-commitment-barriers/group_size.py)). A scheme that allows up to $k'$ terms is subject to the bound for the largest power of two not above $k'$. Our [working limit](../../conventions.md#working-values) of 4,095 actions in a bundle gives the last row.

| Terms $k$ | Bound at $\lambda=128$, bits | The same, bytes | At $\lambda=192$, bytes | At $\lambda=256$, bytes | Wagner's algorithm at $2^{128}$, bytes | Quantum list search at $2^{128}$, bytes |
| --- | --- | --- | --- | --- | --- | --- |
| 2 | 241 | 30 | 46 | 62 | 47 | 63 |
| 4 | 358 | 44 | 68 | 92 | 62 | 78 |
| 8 | 473 | 59 | 91 | 123 | 77 | 93 |
| 16 | 586 | 73 | 113 | 153 | 92 | 107 |
| 64 | 806 | 100 | 156 | 212 | 121 | 136 |
| 256 | 1,018 | 127 | 199 | 271 | 148 | 163 |
| 2,048 | 1,321 | 165 | 261 | 357 | 188 | 203 |

These are lower bounds, and a real scheme should expect to need more. The last two columns estimate how large a group the known list algorithms reach, if commitments are nearly uniform and stay hiding when many are seen at once. With $2k$ lists and $2^{128}$ work, Wagner's algorithm reaches $(a+1)(128-a)$ bits. The quantum merging of [Naya-Plasencia and Schrottenloher](https://eprint.iacr.org/2019/501), which needs quantum access to memory, reaches $(a+2)(128-a)$. They credit this exponent to Grassi, Naya-Plasencia and Schrottenloher (ASIACRYPT 2018). It assumes that the attacker computes commitments in superposition, and so chooses their randomness, as a real attacker can and the one in our balance game cannot. For lists made classically, they reach the same exponent with one more list.

The bound gives the attacker as much memory as time, and its unit of work is one commitment. If a commitment, with its share of the other work in Theorem 2a, is counted as $2^j$ units, the bound drops by $aj$ bits. If security is asked only against attackers with memory for $2^{\ell}$ list entries, where $\ell\le\lambda-3$, the theorem gives $\log|G|>a(\ell-a-3)+1$. At $\ell=80$ that is 27, 45 and 97 bytes for 4, 16 and 2,048 terms. For 4 terms it reaches the 256 bits of a Pedersen commitment only at $\ell=91$.

### When commitments may repeat

If a bundle may list the same commitment several times, the attacker can use any small integer coefficients, where before it had only $\pm1$. That opens the problem to lattice reduction. We state Theorem 2b for any method of finding such coefficients.

A *relation finder* for $k$ terms maps $g_1,\ldots,g_d\in G$ to a vector $c\in\mathbb{Z}^d$ with

```math
\sum_ic_ig_i=0,\qquad\sum_ic_i=0,\qquad\sum_i|c_i|\le 2k.
```

It may be randomized, and it outputs $c=0$ when it fails. What matters is how much of the list its relation involves, since that is the probability of catching a planted commitment.

**Theorem 2b (repeats).** Let the scheme be sum-checked for $k$ terms, for any $k$. Run a relation finder on $\phi(cv_1),\ldots,\phi(cv_d)$, for honest commitments to $v^{b_i}$ with uniform bits. Let $F$ be the fraction of the $c_i$ that are nonzero, and let $f=\mathbb{E}F$. In the games with repeats,

```math
\beta+\gamma^{*}+\varepsilon\ge f/2,
```

where each attacker uses $d$ commitments and one run of the finder, and the balance attacker closes one bundle.

*Proof.* Let $P$ list index $i$ exactly $c_i$ times if $c_i>0$, and let $N$ list it $-c_i$ times if $`c_i<0`$. The lists have the same length, at most $k$, and we pad both to $k$ with index 1. Their sums in $G$ agree, and their sums of values differ by $(v^1-v^0)\sum_ic_ib_i$. Let $X$ be the indicator of $\sum_ic_ib_i=0$. As in Theorem 2a, $`\beta\ge\mathbb{E}[1-X]-\gamma^{*}`$.

The observer plants its commitment at a uniform index $`i^{*}`$, which is independent of the list and of $c$. If $`c_{i^{*}}\ne 0`$, it outputs the bit that gives $\sum_ic_ib_i=0$, if there is one. At most one bit does, so it is right whenever $X=1$. If $`c_{i^{*}}=0`$, it outputs a random bit. Thus $\mathbb{E}[FX]+(1-f)/2\le 1/2+\varepsilon$, and

```math
\mathbb{E}[1-X]\ge\mathbb{E}[F(1-X)]\ge f-(f/2+\varepsilon).
```

Together with the bound on $\beta$, this gives the claim. ∎

Textbook lattice reduction is one such finder. The relations form a sublattice of index at most $|G|$ in the lattice of integer vectors with sum zero, so their rank is $d-1$ and their determinant at most $|G|\sqrt{d}$. [Lewi, Kim, Maykov and Weis](https://eprint.iacr.org/2019/227) weigh lattice reduction against list algorithms for additive hashes, and we can estimate the same comparison here.

Take BKZ with block size 638, the SIS block size of ML-DSA-65, which costs $2^{186}$ by the [core-SVP estimate](../../conventions.md#lattices). With root Hermite factor $\delta_0$ and rank $r=d-1\ge 638$, it finds a vector of length about $`\delta_0^{\,r}(|G|\sqrt{d})^{1/r}`$. We treat the entries as rounded Gaussians, which ties $\sum|c_i|$ to the length. With $2^{186}$ list entries, Wagner's algorithm reaches $(a+1)(186-a)$ bits. [The script](../../code/commitments/value-commitment-barriers/group_size.py) gives the largest group within reach of each, and the fraction $f$ of nonzero entries in the reduced vector.

| Terms $k$ | 256 | 512 | 2,048 | 4,095 |
| --- | --- | --- | --- | --- |
| Wagner's algorithm, bytes | 221 | 242 | 282 | 282 |
| Lattice reduction, bytes | 171 | 244 | 421 | 530 |
| Fraction $f$ | 0.63 | 0.81 | 0.94 | 0.96 |

So the two meet near 512 terms, and beyond that lattice reduction goes further. The meeting point depends on the cost. At $2^{128}$, the level of the first table, the block size is 438. For the same four columns reduction then reaches 143, 197, 337 and 422 bytes, against Wagner's 148, 162, 188 and 188, and the two meet near 275 terms.

For the largest bundles, Wagner's figure is the relevant one only if consensus rejects repeated values of $\phi(cv)$. A scheme may also close only bundles in which commitments repeat little. If that holds the finder to $\sum c_i^2\le 2k$, with distinct commitments as padding, then reduction at block size 638 reaches 272 and 320 bytes in the last two columns.

### Variations

**Rejecting repeats.** Suppose that consensus does reject a bundle with two equal values of $\phi(cv)$. Theorem 2b then no longer applies, but Theorem 2a survives with one more term. Let $\kappa_0$ be the probability that two given elements of the list are equal. The $3B$ pairs are disjoint, so the chosen pair contains a repeat with probability at most $\binom{L}{2}\kappa_0/(3B)\le 4kL\kappa_0/3$. Add this to the left side of the theorem's first inequality. The last claim has $1/2-7/24-1/5=1/120$ to spare, so it stands if $`\kappa_0<2^{-\lambda}/(20k)`$, which is a further hypothesis on the scheme. If only $\kappa_0\le 2^{-\lambda}$, let $k\ge 4$ and $\lambda\ge 2a+4$, and take $\ell=\lambda-a-2$. The left side is then at most $`(7+4k)/(24k)+1/5<1/2`$, so $\log|G|>a(\lambda-2a-5)+1$. At $\lambda=128$ that is 44, 70 and 148 bytes for 4, 16 and 2,048 terms.

**A term of another kind.** A bundle may hold one further commitment, such as the fee cap that allows [raising the fee after signing](../../goals.md#r8), and the verifier may read that one in full, beside the sum of the other $k$. The attacker makes it once, independently of the list, and adds it to both $P$ and $N$. Both proofs stand, with that term in the bundles of the selected completeness game and one more commitment for the balance attacker. The observer of Theorem 2a makes only $L-1$ commitments, and $`(L+1)+\frac{4}{3}(L-1)<\frac{7}{3}L`$, so the bound on $\log|G|$ stands too.

**An imbalance in the attacker's favor.** The attacker knows all the values, so it can exchange $P$ and $N$ to make sure that it gains. By a union bound over the two composers, this replaces $`\gamma^{*}`$ by $`2\gamma^{*}`$.

### What the bound leaves open

Theorem 2 bounds $|G|$. It bounds the length of $cv$ only when $cv$ is a dense encoding of an element of $G$, and short commitments can map into an enormous group. In fact every verifier that ignores the order of the commitments is sum-checked in some group. Let $\mathcal{C}$ be the set of commitment strings, and map each $cv$ to its basis vector in $`\mathbb{Z}_{k+1}^{\mathcal{C}}`$, so that the sum determines the multiset. Nor does the theorem bound what stays on chain, since an *aggregator*, who merges transactions' proofs, can strip the group element and leave a digest.

For two terms, the bound of 241 bits stops just short of the 256 that a Pedersen commitment takes. Is there a scheme in the gap? Wagner's estimate of 47 bytes suggests that its commitments would have to be far from uniform in $G$.

One natural attempt gives every pair of distinct elements a sum of its own. Let $\phi(cv)=(y,y^3)$, for an element $`y\in\mathbb{F}_{2^w}`$ read from $cv$. Two distinct elements $y,y'$ are determined by the sum of their images, because the identity

```math
y^3+y^{\prime 3}=(y+y')^3+yy'(y+y')
```

gives their product as well as their sum. Two equal elements always sum to zero, so the verifier must reject that sum.

But a 32-byte group leaves $w=128$, and a heuristic count shows that this is too small for our candidate. Two commitments to uniform values, out of $N_v$ possible ones, have the same $y$ with probability at least $2^{-w}$. If half of that probability comes from different values, then a collision among about $2^{w/2+1}$ commitments defeats balance. Otherwise, commitments to equal values collide with mean probability at least $N_v2^{-w-1}$, and an observer recognizes a value by making about $2^{w+1}/N_v$ commitments to it. At 128 bits the first case would need $w$ near 256, so $y$ must bind the value. Even then, $N_v\approx 2^{52}$ needs $w\approx 180$, which is a 45-byte group.

## D. Late binding from a black-box hash

In *late binding*, the commitments and their action proofs are made first, and the bundle is composed and closed afterward. Here is a small way to do that with nothing but a hash. Each party splits its value into four Shamir shares, so that any two reveal nothing, while any two together with the value determine the rest. It publishes a salted hash of each share, which we call a *cell*. The closer adds the parties' shares position by position, hashes the four sums to choose two positions, and opens everyone's cells there. From the two opened sums and the public balance, the verifier rebuilds all four sums, and checks that their hash picks the two positions that were opened.

Four cells are far too few. A party can close once honestly, and then invent other contents for its two unopened cells, so that its shares hold another value. It closes again and again with the invented contents, each time with fresh partners of its own making. One time in six the same two cells are opened, and the verifier sees nothing amiss.

To stop this, there must be about $2^{\lambda}$ possible sets of opened cells. With $q$ cells to choose from, that takes at least about $\lambda/\log q$ openings, and each reveals a salt of about $\lambda$ bits. So closing takes at least about $\lambda^2/\log q$ bits per commitment. We will show that a bound of this order holds for any scheme in the following model, if its balance and a strengthened form of hiding hold against attackers with unlimited computation.

### Model

A bundle has $n\ge 2$ commitments. All oracles are independent uniform functions on finite domains.

- *Independent seeds and separate domains.* Each run of $\mathsf{Commit}$ has its own randomness and its own oracle $h$, which it queries at no more than $q\ge 2$ distinct points, counting queries both inside and outside the action's circuit. For a view $x$, let $Q(x)$ be the set of these points, numbered in query order, and let $x(p)=h(p)$ for $p\in Q(x)$.
- *Fresh sessions.* Each tuple of runs has its own *session oracle* $g$. $\mathsf{Bind}$ reads the views, queries only $g$, and has no proof functionality. An oracle becomes available once its runs have been made. The string $aux$ is empty, and $msg$ is the tuple of commitments with $`v_{bal}`$, so hashing $msg$ counts as a query to $g$.
- *The verifier.* $\mathsf{V}$ queries $h_1,\ldots,h_n$ and $g$ adaptively, never twice at one point, and at most $z_V\ge 1$ times whatever the answers. The closing data $\sigma$ has exactly $s$ bits; strings of at most $s-1$ bits can be padded to that.

An honest bundle, verification included, makes at most $z$ queries, where $z\ge\max(q,z_V,n)$. The inequalities that we prove are linear in the errors, so we fix $pp$ and average over it at the end.

A scheme over a single random oracle fits the model if it separates domains with tags. Each commitment carries a random $\kappa$-bit tag. $\mathsf{Commit}$ prefixes its queries with a 0 and that tag, a session prefixes its queries with a 1 and the tuple of tags, and $\mathsf{V}$ uses only these prefixes. For our attackers the two models agree until two runs of $\mathsf{Commit}$ draw the same tag, which has probability at most $r^2/2^{\kappa+1}$ for $r$ runs. With $\kappa\ge 2\lambda+8$, Theorem 3, its corollary and the last claim of Theorem 3a hold as stated, since their proofs leave room for this term. The tag lengthens only the commitments, whose length does not enter the bounds.

**The honest world.** Fix two admissible value vectors $v^0,v^1\in\mathbb{Z}^n$ that have the same sum $`v_{bal}`$ and differ in every position. For even $n$, we can take $(0,1,0,1,\ldots)$ and its complement; for odd $n$, start them with $(0,0,2)$ and $(1,1,0)$. In the *honest world* we draw a bit $b$, commit to $v^b$, close and verify. The verifier rejects with probability at most $\gamma$.

**Two hiding games.** In the *plain* game, the observer sees all the $cv_j$ and $\sigma$ from the honest world, and queries the oracles. In the *observable* game, a query $p$ to $h_j$ also tells it whether $p\in Q(x_j)$, that is, whether the committer made the same query. We write $\beta(Q)$, $\varepsilon(Q)$ and $\varepsilon^{obs}(Q)$ for the best that an attacker with $Q$ classical queries and unlimited computation achieves in the balance game and in these two. Observable hiding is an extra hypothesis. It follows from plain hiding when each of a committer's queries is either public or hard to guess (Lemma 6).

### The bound

**Theorem 3 (late binding).** In the model above, suppose that $\gamma\le 1/64$, that $qz\le 2^{\lambda-21}$, and that $\beta(Q),\varepsilon^{obs}(Q)\le Q/2^{\lambda}$ for all $Q\ge z$, against attackers with $Q$ queries and unlimited computation. Put

```math
m=\Big\lfloor\frac{\lambda-7-\log z}{\log q}\Big\rfloor,\qquad M=(\lfloor n/2\rfloor+1)(m+1).
```

Then, whatever the length of the commitments,

```math
s\ge M\big(\lambda-6-\log(q+\lambda)-\log(ez/M)\big)-n-5.
```

For $z\le 2^{\lambda/8}$ and large $\lambda$, this is $\Omega(n\lambda^2/\log q)$ bits.

Read $M$ as a number of openings, and the factor beside it as the bits that each one costs. In a general scheme, call a point *opened* if both the committer and the verifier query it. The proof has two steps. First, the cheat on four cells extends to any hiding scheme in which closing can expose a party's points in only a few ways (Lemma 3). Second, short closing data leaves some party with only a few ways. That step needs care, since one seed can open a whole tree of points, and so we charge only for the opened points that come as a surprise (Lemma 4).

### Swapping a view for an invented one

Fix a party $i$, and write $x=x_i$ and $h=h_i$. The view $x$ holds the party's value, so it determines $b$. A *draw* $d$ is all the remaining randomness: that of the other parties and of $\mathsf{Bind}$, the other parties' oracles, and $g$. It is independent of $(x,h)$. A *world* is a triple $\omega=(x,h,d)$, and $Y(\omega)$ is the set of points at which $\mathsf{V}$ queries $h$ in it. Because $\mathsf{Bind}$ never queries $h$, the string $\sigma$ and the other commitments depend only on $(x,d)$.

In the cheat on four cells, the invented contents had to agree with the commitment and its two opened cells, and the attacker waited for one of six patterns to recur. The next two definitions generalize these.

- A *record* is a function $w_0(\omega)$ that contains $cv_i$ and a set of points $E_0\supseteq Y(\omega)$, with their values under $h$. It must not change when $h$ is changed outside $Q(x)\cup E_0$.
- A *type* is a function $\mathsf{ty}(\omega)$ with values in $`\mathcal{T}\cup\{\bot\}`$, where $|\mathcal{T}|\le K$. Another draw of the same type must open nothing outside the record. That is, if $\mathsf{ty}(x,h,d)=\mathsf{ty}(x,h,d'')\ne\bot$, then $\mathsf{V}$ accepts in $(x,h,d'')$ and $Y(x,h,d'')\cap Q(x)\subseteq E_0(x,h,d)$.

A general verifier might also stumble on a point of the real view that the record does not list. So the attacker first learns every point that is likely to be one, as [Barak and Mahmoody](https://eprint.iacr.org/2008/033) do in their attack on one-time signatures. For an integer $R\ge 1$, put $\eta=\sqrt{q/(z_VR)}$. The *learner* starts from $w_0$. While it has added fewer than $R$ points, and some unrecorded point $p$ has $\Pr[p\in Q(x)\mid\text{record so far}]\ge\eta$ in the honest world, it records the least such $p$ with $h(p)$. Let $w$ be the final record and $E$ its set of points. Call $w$ *saturated* if no such point remains.

The invented world is then a fresh sample that fits the record. Let $\omega'=(x',h',d')$ be drawn from the distribution of $\omega$ given $w$, independently of $(x,d)$ given $w$, and let $b'$ be its bit. The attacker needs this world to have a type and to hold the other value. Little else can go wrong, provided that its number of tries $N$ is well above $K$, and $R$ is well above $qz_V$.

**Lemma 3 (swap).** If $w_0$ is computable from an honest run without further queries, then for all $N,R\ge 1$,

```math
\beta\big((N+1)z+R\big)\ge\Pr[\mathsf{ty}(\omega')\ne\bot,\ b'\ne b]-\frac{K}{eN}-2\sqrt{qz_V/R}.
```

*Proof.* The attacker runs an honest world and the learner, and samples $(x',d')$ given $w$, which takes no queries. For $l=1,\ldots,N$ it makes a fresh draw $d_l$ on real oracles: new partners commit honestly to $v_j^{b'}$, and $\mathsf{Bind}$ runs on their views and $x'$. It runs $\mathsf{V}$ with the real $h$, and gives up on any try that would pass $z$ queries. It outputs the first accepted bundle with the real view $x$ in place of $x'$, since both have the same $cv_i$. The values then sum to $`v_{bal}-v_i^{b'}+v_i^b`$, so it wins if $b'\ne b$ and some try is accepted. We show that some try is likely to be accepted under the invented oracle $h'$, and that the verifier is unlikely to query a point where $h$ and $h'$ differ.

*The oracle $h'$.* Given $(x,d,w)$, the oracle $h$ is fixed on $Q(x)\cup E$ and uniform elsewhere, because changing it elsewhere changes none of $x,d,w$. Define $h'$ to equal $h$ on $E$, to equal $x'$ on $Q(x')$, to be fresh and uniform on $Q(x)\setminus(E\cup Q(x'))$, and to equal $h$ on the rest. Given $(x,d,w,x',d')$, it is uniform outside $Q(x')\cup E$. So $\omega'=(x',h',d')$ has the stated distribution, its record is $w$, and on its own it is distributed as an honest world. Moreover, $h'=h$ outside $(Q(x)\cup Q(x'))\setminus E$.

*A matching draw.* In this step we do not condition on $w$. Given $(x',h')$, the draws $d',d_1,\ldots,d_N$ are independent and identically distributed. Let $p_T$ be the probability that such a draw has type $T$. The probability that $\mathsf{ty}(\omega')\ne\bot$ and no $(x',h',d_l)$ has that type is

```math
\mathbb{E}\sum_{T\in\mathcal{T}}p_T(1-p_T)^N\le\frac{K}{eN},
```

since $pe^{-pN}\le 1/(eN)$. If there is a match, let $`l^{*}`$ be the first, and let $`Y^{*}=Y(x',h',d_{l^{*}})`$. By the definition of a type, $\mathsf{V}$ accepts that try under $h'$, and $`Y^{*}\cap Q(x')\subseteq E_0\subseteq E`$.

*Missing the real view.* It remains to keep $`Y^{*}`$ away from $Q(x)\setminus E$. Each point that the learner adds lies in $Q(x)$ with probability at least $\eta$ given the past, and at most $q$ of them do. So it adds at most $q/\eta$ points in expectation, and $w$ is unsaturated with probability at most $q/(\eta R)$. The set $`Y^{*}`$ has at most $z_V$ points, and it is a function of $(\omega',d_1,\ldots,d_N)$, so it is independent of $x$ given $w$. For saturated $w$, it therefore meets $Q(x)\setminus E$ with probability at most $z_V\eta$. These two errors sum to $2\sqrt{qz_V/R}$. Outside them $h$ and $h'$ agree on $`Y^{*}`$, so $\mathsf{V}$ makes the same run under $h$, and accepts. That try is an honest bundle under $h'$, so it stays within $z$ queries. ∎

### Many points must be opened

The simplest type is the set of opened points itself. The record is then public, so an observer can invent a world just as the attacker does, and hiding says that $b'\ne b$ about half the time. This already bounds the number of opened points, and it needs only plain hiding. Write $`\binom{q}{\le o}=\sum_{j\le o}\binom{q}{j}`$.

**Theorem 3a (opened points).** For any party $i$ and integer $o\ge 0$, let $\alpha=\Pr[|Y(\omega)\cap Q(x)|>o]$ be the probability that more than $o$ of its points are opened, and let $K=\binom{q}{\le o}$. For all $N,R\ge 1$,

```math
\beta\big((N+1)z+R\big)+\varepsilon(z_V+R)\ge\frac{1}{2}-\gamma-\alpha-\frac{K}{eN}-2\sqrt{qz_V/R}.
```

If $\gamma+\alpha\le 1/64$ and $\beta(Q),\varepsilon(Q)\le Q/2^{\lambda}$ for $Q\ge z$, then $\binom{q}{\le o}\ge 2^{\lambda-3}/z-1600q-1$.

*Proof.* Let $w_0$ consist of $cv_i$ and $E_0=Y(\omega)$, with the answers. Let the type be the set of positions of $Y(\omega)\cap Q(x)$ in $Q(x)$, if $\mathsf{V}$ accepts and this set has at most $o$ points, and $\bot$ otherwise. Draws of equal type open the same points of $Q(x)$, as a type requires. An observer computes $w$ with $z_V+R$ plain queries and outputs $b'$, so $\Pr[b'\ne b]\ge 1/2-\varepsilon$. Also $\Pr[\mathsf{ty}(\omega')=\bot]\le\gamma+\alpha$. Apply Lemma 3. For the last claim, take $N=2K$ and $R=1600qz$. The right side then exceeds $1/4+2^{-12}$, and the query counts sum to at most $(2K+2)z+3200qz$. If the claim failed, this sum would be below $2^{\lambda-2}$, and the left side below $1/4$. The sum also bounds the runs in all the games together, the honest world included, so tags of $2\lambda+8$ bits collide with probability below $2^{-13}$. ∎

For example, at $\lambda=128$, $q=300$ and $z=1024$, the last inequality fails for $o=23$. So each party has at least 24 points opened, with probability above $1/64-\gamma$.

### Counting surprises

Many opened points need not mean many bits. Suppose that a committer expands a secret seed into a tree of hashes, and the closing data reveals the seed. Nobody could have guessed the verifier's query at the root, but once it is made, all those below are predictable. We will track what is predictable about each party as the verifier runs, and count the times that the verifier beats the prediction.

Let $`\mathcal{P}_j`$ be the distribution of $x_j$ for a uniform bit. Put $\hat{x}(p)=x(p)$ for $p\in Q(x)$, and $\hat{x}(p)=\bot$ otherwise. A *state* $u$ is what we know of one view: its commitment $cv$, and a list of pairs $(p,\hat{x}(p))$. Write $dom(u)$ for its set of points, and $C(u)$ for the set of views consistent with it.

Fix a threshold $`0<\mu\le 1`$. To *saturate* $u$, repeat the following for as long as some $p\notin dom(u)$ has $`\mathcal{P}_j[p\in Q(x)\mid C(u)]\ge\mu`$: append the least such $p$, with $\hat{x}(p)$. Each of these steps is a *probe*. A probe learns whether the committer queried $p$, and that is why we will need observable hiding.

Along a run of $\mathsf{V}$, the state $u_j$ of party $j$ starts as the saturation of $(cv_j)$. A query $p$ to $h_j$ is a *surprise* if $p\in Q(x_j)\setminus dom(u_j)$. We then append $(p,x_j(p))$ and saturate $u_j$ again. The final state lists every opened point of $Q(x_j)$, and it is a function of $x_j$ and the sequence of its surprises. So a party with few surprises has few possible final states, however many of its points are opened.

Given a saturated state, any one point would be a surprise with probability below $\mu$. To do better, the verifier must be told where to look, and so the closing data pays about $\log(1/\mu)$ bits for each surprise, less a little because the verifier has many queries.

**Lemma 4 (short closing data has few surprises).** For every integer $M\ge 0$, the total number of surprises in the honest world is at least $M$ with probability at most $\nu=2^{s+n-1}\binom{z_V}{M}\mu^M$.

*Proof.* Let $Bad$ be the event that some string $`\sigma\in\{0,1\}^s`$ gives at least $M$ surprises. It depends only on the views and oracles. Let $\mathcal{P}^{\times}$ be the distribution in which each party uses its own uniform bit. The honest distribution is $\mathcal{P}^{\times}$ conditioned on the bits being equal, an event of probability $2^{1-n}$. So it suffices to show that $\mathcal{P}^{\times}[Bad]\le 2^s\binom{z_V}{M}\mu^M$.

By lazy sampling, $h_j$ equals $x_j$ on $Q(x_j)$, and equals an independent uniform function $r_j$ elsewhere. Fix $\sigma$, $g$, all the $r_j$, and a set $J\subseteq[z_V]$ of size $M$, which is a guess at where the surprises come. Consider a process that starts from the saturated states and runs $\mathsf{V}$. It answers query number $t$, at a point $p$, as follows.

- If $t\notin J$, it answers a session query from $g$. It answers a query to $h_j$ from $u_j$ if $u_j$ lists $p$ with a value, and with $r_j(p)$ otherwise.
- If $t\in J$, it fails unless the query goes to some $h_j$, with $p\notin dom(u_j)$ and $`\hat{x}_j(p)\ne\bot`$. In that case it answers $x_j(p)$, appends the pair and saturates.

The process succeeds on passing all of $J$. If the first $M$ surprises of the true run are at the indices $J$, then the process copies that run and succeeds. It is deterministic, and it reads the views only through the states. So the views that reach a given history form the product of the sets $C(u_j)$, and their conditional distribution is the product of the $`\mathcal{P}_j[\cdot\mid C(u_j)]`$. At each $t\in J$ the state is saturated, so the step passes with probability below $\mu$, and success has probability at most $\mu^M$. Take the union over $\sigma$ and $J$. ∎

We would like $\mu$ to be tiny, but the observer will have to make the probes, and a lower threshold means more of them. A probe hits $Q(x)$ with probability at least $\mu$, and there are at most $q$ points to hit, so we expect at most about $q/\mu$ probes. The closer knows $x$ and can steer the surprises, so the next lemma covers all short sequences of them at once. A *sequence of surprises* for $x$ is any list of points, each of which lies in $Q(x)\setminus dom(u)$ when its turn comes to be appended with its value. Its probes are those of all the saturations, the first included.

**Lemma 5 (few probes).** Let $m\ge 0$ and $\Lambda\ge 1$ be integers. For $x$ drawn from $`\mathcal{P}_j`$, the probability that some sequence of at most $m$ surprises causes $\Lambda$ or more probes is at most $\delta=q^m2^qe^{-\mu\Lambda/2}$.

*Proof.* Consider a random process that saturates $(cv)$ and then does the following $m$ times. It draws a uniform index in $[q]$, and stops if the index exceeds $|Q(x)|$. Otherwise it reveals that point of $Q(x)$, with its value but without its index, appends it if it is new, and saturates. For every $x$, each point of $Q(x)$ is revealed with probability exactly $1/q$. So a history with $c$ revealed points and state $u$ has probability $q^{-c}$ for $x\in C(u)$ and 0 otherwise, and the distribution of $x$ given the history is $`\mathcal{P}_j[\cdot\mid C(u)]`$. Each probe therefore lands in $Q(x)$ with some probability $\pi\ge\mu$, given the past.

Let $S_t$ count these hits among the first $t$ probes. Let $Z_t=2^{-S_t}(1-\mu/2)^{-t}$ if a $t$-th probe is made, and $Z_t=0$ otherwise. In expectation a probe multiplies $Z$ by $(1-\pi/2)/(1-\mu/2)\le 1$, so $`\mathbb{E}Z_{\Lambda}\le 1`$. Since $S_t\le q$, a $\Lambda$-th probe has probability at most $2^q(1-\mu/2)^{\Lambda}\le 2^qe^{-\mu\Lambda/2}$. Finally, if $x$ has a bad sequence, the process follows it with probability at least $q^{-m}$. ∎

### The length of the closing data

Now we join the two steps. If the closing data is short, then some party often has few surprises, and their sequence serves as its type.

**Theorem 3b (closing data).** For integers $m\ge 0$ and $`0\le c<n`$, put $M=(c+1)(m+1)$ and $\theta=1-c/n$. For all integers $N,R,\Lambda\ge 1$ and every threshold $\mu$, with $\nu$ and $\delta$ as in Lemmas 4 and 5,

```math
\beta\big((N+1)z+R\big)+\varepsilon^{obs}(z_V+\Lambda+R)\ge\frac{\theta(1-\gamma-\nu)-\delta}{2}-\frac{2q^m}{eN}-2\sqrt{qz_V/R}.
```

*Proof.* With probability at least $1-\gamma-\nu$, the verifier accepts and there are fewer than $M$ surprises, so that at most $c$ parties have more than $m$. Hence there is a fixed party $i$ for which acceptance, with at most $m$ surprises of its own, has probability at least $\theta(1-\gamma-\nu)$. Let $\mathcal{A}$ be that event, together with party $i$ having fewer than $\Lambda$ probes. The view $x_i$ is distributed as $`\mathcal{P}_i`$, so $\Pr[\mathcal{A}]\ge\theta(1-\gamma-\nu)-\delta$ by Lemma 5.

Let $w_0$ hold $cv_i$, the queries $Y(\omega)$ with their answers, the indicator of $\mathcal{A}$, and, on $\mathcal{A}$, the final state $u_i$. Let $E_0$ be $Y(\omega)$ together with, on $\mathcal{A}$, the points that $u_i$ lists with a value. This is a record, because it depends only on $x$ and the run of $\mathsf{V}$, and the holder of $x$ computes it with no further query. Let the type be the sequence of positions in $Q(x)$ of the surprises on $\mathcal{A}$, and $\bot$ otherwise, so that $`K\le\sum_{l\le m}q^l\le 2q^m`$. Two draws of equal type give the same final state, which lists every opened point, as a type requires.

Since $\omega'$ has record $w$, we have $\mathsf{ty}(\omega')\ne\bot$ exactly when $\mathcal{A}$ holds. In the observable game, an observer runs $\mathsf{V}$, sees which queries are surprises, and replays the saturations with at most $\Lambda$ queries. It thus obtains $w_0$, and then $w$. It outputs $b'$ on $\mathcal{A}$, and a random bit otherwise. So $\Pr[\mathcal{A},b'=b]+(1-\Pr[\mathcal{A}])/2\le 1/2+\varepsilon^{obs}$, which gives $\Pr[\mathcal{A},b'\ne b]\ge\Pr[\mathcal{A}]/2-\varepsilon^{obs}$. Apply Lemma 3. ∎

It remains to choose the parameters. Theorem 3 is the case $c=\lfloor n/2\rfloor$, $t=0$ of the corollary below, and counts the surprises of only about half the parties. A larger $c$ counts more of them, for a loss of $t$ bits on each surprise and a possibly smaller $m$.

**Corollary (tuned form of Theorem 3).** Let $\gamma\le 1/64$ and $\beta(Q),\varepsilon^{obs}(Q)\le Q/2^{\lambda}$ for $Q\ge z$. Take an integer $`0\le c<n`$ and a real $t\ge 0$ with $2^{-t}\le 2(1-c/n)$ and $qz\le 2^{\lambda-21-3t}$. Put $m=\lfloor(\lambda-7-2t-\log z)/\log q\rfloor$ and $M=(c+1)(m+1)$. Then

```math
s\ge M\big(\lambda-6-t-\log(q+\lambda)-\log(ez/M)\big)-n-5.
```

*Proof.* Let $\chi=2^{-t}$, so that $\theta\ge\chi/2$. Apply Theorem 3b for each $pp$ and average, with

```math
N=\lceil 8q^m/\chi\rceil,\qquad R=\lceil 2^{14}qz/\chi^2\rceil,\qquad\Lambda=\lceil\chi 2^{\lambda-5}\rceil,\qquad\mu=\frac{q+\lambda}{\chi 2^{\lambda-6}}.
```

Since $z\ge q\ge 2$, the condition on $qz$ gives $m\ge 0$, $q\le\chi 2^{\lambda-7}$ and $t\le(\lambda-23)/3$. Hence $\lambda\le 2^{(2\lambda+2)/3}\le\chi 2^{\lambda-7}$, and $\mu\le 1$. Also $\mu\Lambda/2\ge q+\lambda$, so $\delta\le q^m2^{-\lambda}\le\chi/64$.

Suppose that $`\nu<1/64`$. Then the right side of Theorem 3b is at least $\chi\big(\frac{31}{128}-\frac{1}{128}-\frac{1}{4e}-\frac{1}{64}\big)>\chi/8+\chi 2^{-10}$. On the left, the terms $2R$ and $3z$ and the roundings total at most $2^{16}qz/\chi^2$, so the query counts sum to at most

```math
8q^mz/\chi+\chi 2^{\lambda-5}+2^{16}qz/\chi^2\le\chi 2^{\lambda-3}.
```

That makes the left side at most $\chi/8$, a contradiction. (The same sum bounds the runs, so tags of $2\lambda+8$ bits collide with probability at most $\chi^22^{-15}$, and the contradiction stands.) So $\nu\ge 1/64$. Take logarithms, and use $\binom{z_V}{M}\le(ez/M)^M$. ∎

### A scheme that meets the hypotheses

Observable hiding is less demanding than it looks. Learning whether a point was queried is no help to an observer that can predict the answer.

**Lemma 6 (from plain to observable hiding).** Suppose that sets $O_j\subseteq Q(x_j)$ are computable from the public data with $z'$ plain queries. Let $\mathsf{hit}(Q)$ bound the probability that a plain observer with $Q$ queries asks some $h_j$ at a point of $Q(x_j)\setminus O_j$. Then $\varepsilon^{obs}(Q)\le\varepsilon(Q+z')+\mathsf{hit}(Q+z')$.

*Proof.* A plain observer computes the sets, runs the observer of the observable game, and reports that $p$ was queried exactly when $p\in O_j$. The report is right unless $p\in Q(x_j)\setminus O_j$, so the two games are identical until a hit. ∎

If $z'\le z$ and $\varepsilon(Q),\mathsf{hit}(Q)\le Q/2^{\lambda}$, then $\varepsilon^{obs}(Q)\le 4Q/2^{\lambda}$ for $Q\ge z$, and Theorem 3 applies with $\lambda-2$ in place of $\lambda$.

**Salted shares.** Here is our opening example at full size, a standard cut-and-choose of the kind that [Cascudo et al.](https://eprint.iacr.org/2018/983) use to make commitments homomorphic. The admissible values are the integers in $[0,W]$, into which signed values are shifted by a public offset. Take $D$ with $\binom{2D}{D}\ge 2^{\lambda+2}$, and a prime $\varpi>\max(nW,2D)$. Each $h$ outputs $\lambda+2$ bits, and $g$ outputs a uniform $D$-subset of $[2D]$.

- $\mathsf{Commit}(v)$ draws a uniform polynomial $f$ over $`\mathbb{F}_{\varpi}`$ of degree at most $D$ with $f(0)=v$, and $\lambda$-bit salts $\zeta_l$. It outputs the cells $y_l=h(l,\zeta_l,f(l))$ for $l\in[2D]$.
- $\mathsf{Bind}$ puts $U=\sum_jf_j$ and $A=g(U)$. It outputs $A$, and the openings $`(\zeta_{j,l},f_j(l))`$ for all $j$ and all $l\in A$.
- $\mathsf{V}$ checks that $`0\le v_{bal}\le nW`$, that $|A|=D$, and that the openings match their cells. It interpolates the polynomial $U'$ of degree at most $D$ through $`(0,v_{bal})`$ and the sums of the opened shares on $A$, and checks that $g(U')=A$.

**Proposition 2 (salted shares).** The scheme is in the model, with $q=2D$, $z=3nD+2$, $s=2D+nD(\lambda+\lceil\log\varpi\rceil)$ and $\gamma=0$. It has $\beta(Q),\varepsilon^{obs}(Q)\le Q/2^{\lambda}$ for $Q\ge z$.

*Proof.* In an honest bundle, $U'=U$ by interpolation.

*Balance.* A query $(l,\zeta,\xi)\notin Q(x_j)$ to $h_j$ has a fresh answer, which equals $`y_{j,l}`$ with probability $2^{-\lambda-2}$. The attacker and $\mathsf{V}$ make at most $Q+z_V$ such queries. If none matches, the opened shares are the true ones, so $U'-U$ vanishes on $A$. In a win, $U'(0)\ne U(0)$ by the range checks, so $A$ is exactly the set of roots of $U'-U$. The tuple of runs fixes $U$, so each of the at most $Q+1$ queries to a session oracle is answered by that set with probability at most $2^{-\lambda-2}$. The total is $(2Q+z_V+1)/2^{\lambda+2}\le Q/2^{\lambda}$.

*Hiding.* The cells are uniform and independent of all polynomials and salts, and $h_j$ equals an independent uniform function $r_j$ outside $Q(x_j)$. Change the game so that every point other than an opened one is answered by $r_j$, and reported as not queried. The games agree until the observer asks an unopened point of $Q(x_j)$. In the new game the unopened salts are independent of what it sees, so this has probability at most $Q/2^{\lambda}$. There, $U$ is uniform with $`U(0)=v_{bal}`$ and independent of $`(b,f_1,\ldots,f_{n-1})`$, and $A$ depends only on $(U,g)$. For either $b$, the values of $`f_1,\ldots,f_{n-1}`$ on $A$ are uniform by interpolation, and those of $f_n$ follow from $U$. So what the observer sees is independent of $b$. ∎

When $\log\varpi=O(\lambda)$, this gives $s=O(n\lambda^2)$ at $q=O(\lambda)$, within a factor $O(\log\lambda)$ of Theorem 3. At $\lambda=128$ we can take $D=67$ and $\varpi=2^{64}-59$, which allows $W=2^{52}$ and $n\le 4095$. Then $q=134$, a commitment has 2,178 bytes, and the closing data has 1,608 bytes per commitment and 17 per bundle. These sizes are for separate oracles, and leave out the tags.

The proposition covers only honest randomness, one closing per commitment, and an ideal closer, which is trusted with all the polynomials. That makes our scheme a toy.

It also covers only classical queries. A guess at a value, with the $D$ opened shares, fixes the unopened ones, and Grover's search over their salts tests the guess in about $2^{\lambda/2}$ queries. A search over pairs $`(A,v_{bal})`$ for one with $g(U')=A$ defeats balance in about as many. So against $2^{128}$ quantum queries the scheme needs salts and $D$ near those for $\lambda=256$, where $D=132$, a commitment has 8,514 bytes and the closing data 5,280 per commitment. Our lower bound uses classical attackers, so it stays at $\lambda=128$. With $q=264$ and $z=3nD+2$ it is 187 bytes per commitment for $n=2$ and 153 for $n=2048$.

A committer that chooses its randomness defeats balance as follows. It takes a polynomial $f$ that holds one value, and the polynomial $f'$ that holds another and agrees with $f$ on the first $D$ cells. For each of $j$ further cells $l$, it looks for salts with $h(l,\zeta,f(l))=h(l,\zeta',f'(l))$, by growing a list for each side until the two lists meet. After $k$ queries on each side they are still disjoint with probability about $e^{-k^2/2^{\lambda+2}}$, so one cell takes about $\sqrt{\pi 2^{\lambda+2}}$ queries. It submits the cells with the view that holds $f$, and closes with $f'$. The verifier accepts if $A$ lies within the $D+j$ cells that open both ways, which has probability $\binom{D+j}{D}/\binom{2D}{D}$, and each try with a new partner takes $2D+1$ queries. At $\lambda=128$ the best choice is $j=24$, for $2^{70.4}$ queries in all. With $j=D$ every closing succeeds, after $2^{71.9}$. [A script](../../code/commitments/value-commitment-barriers/chosen_randomness.py) evaluates these costs, and runs the attack at $\lambda=16$, 20 and 24, where its mean cost is within 5% of the formula.

Proposition 7 of [the barriers for mergeable digests](../sets/mergeable-digest-barriers.md) is a variant that allows chosen randomness, given an ideal proof that each commitment is well formed. Its commitments have 32 bytes, and it closes with 5,312 bytes per party and 1,072 per bundle.

### Sizes

The table gives the corollary's bound in bytes per commitment, $s/(8n)$ rounded down, with the best $c\ge n/2$ and with $t=\log(n/(2(n-c)))$ ([script](../../code/commitments/value-commitment-barriers/closing_size.py)).

| Security $\lambda$ | Queries to commit, $q$ | All queries per commitment, $z/n$ | Bytes at $n=2$ | At $n=16$ | At $n=2048$ |
| --- | --- | --- | --- | --- | --- |
| 128 | 134 | 256 | 216 | 197 | 177 |
| 128 | 300 | 512 | 186 | 168 | 149 |
| 128 | $2^{12}$ | $2^{13}$ | 110 | 107 | 91 |
| 128 | $2^{16}$ | $2^{17}$ | 78 | 72 | 62 |
| 128 | $2^{20}$ | $2^{21}$ | 50 | 49 | 47 |
| 128 | $2^{22}$ | $2^{23}$ | 48 | 46 | 35 |
| 128 | $2^{24}$ | $2^{25}$ | 36 | 35 | 33 |
| 192 | 600 | 1,024 | 401 | 373 | 356 |
| 192 | $2^{22}$ | $2^{23}$ | 142 | 131 | 118 |
| 256 | 600 | 1,024 | 758 | 720 | 681 |
| 256 | $2^{22}$ | $2^{23}$ | 284 | 254 | 249 |

The first row applies to salted shares, whose closing data is about 7.5 to 9 times the bound. The rows with small $q$ take the action proof as ideal. The queries of a hash-based proof count in $q$, because the closing data may open its points too.

To see how large that makes $q$, we [counted the distinct hash calls](../../code/commitments/value-commitment-barriers/prover_calls.out) that [our BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md) makes. Every proof makes 2.46 million calls outside grinding, most of them for the leaves of its Merkle trees. Grinding adds $2^{18}+2^{19}$ on average, for 3.24 million in all. Since $q$ bounds every run, let the prover stop at $q$ calls, with $q$ large enough that a bundle fails with probability at most $1/64$. That takes $q=5.4$, $6.5$ and $9.0$ million for $n=2$, $16$ and $2048$, and with $z/n=2q$ the bounds are 47, 40 and 34 bytes. That proof computes BLAKE3 from its code inside the circuit, so it is outside the model, and its count serves only as a typical size for $q$.

### What the bound leaves open

Theorem 3 bounds the closing data read by a verifier that must not learn the values. That data need not stay on chain. If an aggregator checks it inside a proof of its own, the bound covers only what wallets send to the aggregator.

The model leaves out correlated seeds, as in a single wallet or between partners who share a key. It also leaves out proofs made after composition, proof strings that depend on the hash's code, and any computational assumption beyond the oracle. We do not know whether the bound survives without observable hiding, without separate domains, or for a closer that may query the commitments' own oracles, for instance to expand only the part of a huge tree of secrets that a session needs.

The closest result is for signatures. [Chayet, Haitner, Marty and Yogev](https://eprint.iacr.org/2026/2237) prove that many-time signatures from a random oracle need $\Omega(\lambda^2/\log\lambda)$ bits, whatever the length of the key, under two hypotheses. The verifier fixes its queries before seeing any answer, or nearly so, and the scheme has *salted soundness*, meaning that it resists a forger who may resample some oracle answers. Their proof has the same two steps. A short signature gives a verifier with few queries, by a lemma of [Haitner, Nukrai and Yogev](https://eprint.iacr.org/2022/178), and Barak and Mahmoody's attack then applies. Theorem 3 trades their two hypotheses for observable hiding and fresh sessions. It gives no bound for signatures, because a signer's queries need not be fresh. On their open question about fully adaptive verifiers, see instead [our bound for adaptive verifiers with few queries](../signing/plain-signature-floors-adaptive.md).

A cost for every party also appears when parties build one hash-based proof or signature together, using the hash as a black box, and all but one of them may be corrupt. [Doerner, Kondi and Rosenbloom](https://eprint.iacr.org/2023/1381) prove such a barrier for straight-line extractable proofs, and [Kondi and Kumar](https://eprint.iacr.org/2026/2194) for standard hash-based signatures. [Carozza and Couteau](https://eprint.iacr.org/2024/1897) build threshold MPC-in-the-head signatures that grow by about $\lambda^2$ bits per party.
