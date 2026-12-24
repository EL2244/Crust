# A bound on how often a seed can sign unlinkably from ideal primitives

In [Tachyon](../../01-tachyon.md), a proposed protocol for Zcash, the *device* that holds the seed signs each payment under a [shifted curve key](../../03-keys.md) that looks fresh. The device [proves nothing](../../goals.md#r5). The *host*, the untrusted computer that drives it, makes the zero-knowledge proof, and [can do so before the device replies](../../goals.md#r6). Could a hash function take the place of the shifted key?

Used as a black box, it could do so only for a limited number of payments. Suppose that the host proves only from what the device told it during its first $Q$ queries to a random oracle, and that a public, deterministic verifier checks each reply with $v$ queries, and with no further proof or later ledger data. We show that a complete scheme of polynomial cost, secure against forgers with few queries but unlimited computation, then supports only $O(vQ)$ unlinkable payments. Beyond that, an observer can tell two payments of one account from payments of two independent accounts, with advantage $\Omega(1/(vQ))$.

The same bound applies to black-box ring signatures over a fixed ring of independent keys, and it still holds when an ideal cipher, or ideal public-key encryption with sparse ciphertexts, is added. The latter half of the page applies the same method to obtain lower bounds on threshold signatures and on the length of a device's reply. All proofs are on paper.

## 1. The idea and the results

Start with a toy. The device derives a secret $x$ and gives the host $y=f(x)$, where $f$ is the oracle. To pay, the host publishes $y$ with a zero-knowledge proof that $y$ belongs to the owner of the funds. The device approves by revealing $x$, and the verifier checks that $f(x)=y$. (A real one-time key has many such secrets, so that it can bind a message.) Each $y$ costs the device one query in advance and is good for one payment, since a second would show the same $y$.

Disguising $y$ would not help. The verifier would still query $f$ at $x$ in both payments, and anyone can run the verifier and watch its queries.

Every scheme in our model has something like $x$. Following [Barak and Mahmoody](https://eprint.iacr.org/2008/033), let a forger invent a device that fits everything it has seen, and have that device approve a payment. The invented device is wrong about $f$ only at the oracle inputs, or *cells*, that it imagines having queried in secret. If the verifier seldom looked at such cells, the forgery would pass. So in a secure scheme, most successful verifications read a *hidden cell*, one that the real device queried earlier and nobody else did.

An account has at most $Q$ hidden cells. Once its payments far outnumber them, a random pair of payments shares one with probability about $1/Q$ or more, while an independent account never reads them. The observer may not know which of the verifier's $v$ cells are hidden ones, so it counts all the cells that two verifications share. That costs the factor $v$.

### The rate

Whatever the messages, most verifications must read a hidden cell. For long random messages they must read several, and we call their number $r$.

**Main theorem.** Take a perfectly complete scheme in the model of Section 2, with $\lambda$ bits of security, counted in the queries of a forger with unlimited computation. Its verifier makes $v$ queries. The whole way from approval to verification takes $z$ queries, including whatever the host must redo for a new message, and $Qz\le 2^{\lambda/2}$.

- **(a) Payments** (Theorems 4 to 6). Let $N$ payments of a stateless device each use nothing that it sent after its first $Q$ queries, except their own reply. Against independent accounts, they can be linked with advantage $\Omega(r^2/(vQ))-1/(N-1)$. If the observer also watches far more than $vQ/r$ exchangeable accounts, then keeping the advantage at $o(r/Q)$ forces $N=O(Q/r)$. Both hold with $r=1$. If each payment signs a uniform message of at least $\lambda$ bits, drawn independently of all that came before, they hold for some $r$ with $r\log(e^2Qv/r^2)\ge\lambda-\log(Qz)-O(1)$.
- **(b) Rings and richer oracles** (Theorems 8 to 10). With $r=1$ and polynomial costs, the first bound also holds for ring signatures over a fixed ring of independent keys. For payments and for rings, it still holds when the scheme has an ideal cipher with even block lengths, or ideal encryption with sparse ciphertexts. For ciphers this is an asymptotic statement, which is void at the round values below.

To illustrate, assume uniform messages and the round values $\lambda=128$, $Q=2^{20}$, $v=2^{10}$ and $z=2^{18}$, which do not come from any particular scheme. Setting the error parameter to $\delta=2^{-5}$, we [compute](../../code/keys/unlinkable-signing-rates/figures.py) that $r=4$. Look next at two copies of the same wallet. Neither copy can keep count of the other's payments, so one payment from each amounts to two independent draws and the term $1/(N-1)$ becomes negligible (Theorem 6(c)). An observer links those two payments with advantage at least $2^{-26.6}$, or at least about $2^{-18.6}$ if far more than $2^{28.6}$ exchangeable accounts are in view. As a point of comparison, the same $Q$ is enough for about 7,100 one-time keys in the pool of Section 4, and two random picks from that pool collide with probability $2^{-12.8}$. The pool's tail does not fit $z=2^{18}$. With $v\le 2^{10}$ and $2^{64}$ approvals it [takes](../../code/keys/unlinkable-signing-rates/practical.py) about $z=2^{23}$, which changes neither $r$ nor the two advantages.

A scheme can get past the bound by leaving the model. The device or the host can make a non-black-box proof in or after the reply. The verifier can hold a secret or look up later ledger data, and accounts can share a key or a server. Or the scheme can use algebra, as our [rerandomizable lattice signatures](rerandomisable-lattice-signatures.md) and [shifted Module-LWE keys](rerandomized-lattice-signature.md) do. Section 9 has more examples.

### Quorums and replies

Now share the key among a *quorum* of $t$ signers, of whom only one need be honest. Any of them might be that one, so the verifier has to read hidden cells of each, and our lower bound on its work grows $t$-fold. Replies have a similar price. In a scheme built from hash chains and trees, the host cannot guess its way into a hidden part of the structure, so each point of entry costs a block of the reply.

**Main theorem (continued).** These bounds are asymptotic, for perfectly complete schemes that keep level $\lambda$ for $q_s$ signatures on uniform messages of $2\lambda$ bits.

- **(c) Quorums** (Theorems 14 and 15). A dealer sets up $t$ signers with $Q_0\ll q_s/t$ queries, where $Q_0zt=2^{o(\lambda)}$. The host that coordinates them and $t-1$ signers are passively corrupt, and no secure computation among them queries the oracle. Then $v=\Omega(t\lambda/\log(2Q_0zt))$. Suppose further that nobody keeps state, that each signer makes $q$ queries per signature, and that a cell shows when it was first read. Then in the main range of Section 6, which needs $\lambda\ge 256$, we have $`v\ge(1-o(1))tv^{*}`$, where $`v^{*}=2\lambda\Lambda/\log^2q`$ and $\Lambda=\log(q_s/Q_0)$.
- **(d) Hashing inside secure computation** (Theorem 16). Under those further conditions and in the same range, let a secure computation query the oracle after all. To reach $`v\le tv^{*}/2`$, it must make $\Omega(\lambda\Lambda/\log\Lambda)$ queries per signature.
- **(e) Replies** (Theorem 17). Take a stateless device that makes $q$ queries per approval and lies in the class of Section 8, which includes chains and trees over $\kappa$-bit blocks. Its host can be reset to the moment after the device's first $Q_0$ queries. In the same range, the device needs replies of $`(1-o(1))\kappa v^{*}`$ bits.

## 2. The model

**The oracle.** Each cell $x$ has an independent value $f(x)$, with its own distribution $\mu_x$ on a finite set. Every party is an oracle algorithm, whose queries we count and whose computation is unlimited. All hardness therefore comes from the oracle, and the results concern ideal primitives rather than any concrete hash. Queries are classical. Since our attackers need nothing more, the lower bounds also bind classical schemes that resist quantum attackers.

Throughout, $\log$ has base 2, $a^{+}=\max(a,0)$, and $\delta\in(0,1)$ is an error parameter.

**Uses.** An account's device is a randomized interactive machine. An issuer or a two-party functionality that serves it counts as part of it, and anything that it sends is a *reply*. The *outside* is everything else: hosts, provers, payers, the ledger, and other accounts with their devices.

A *use* is one payment, and has two parts.

1. In the *plan*, the outside makes a statement $\mathsf{st}$ and a witness, and runs on them a relation $\mathsf{R}^f$ that names the owner. This may take any number of queries. An ideal proof shows that $\mathsf{R}$ accepted $\mathsf{st}$, and nothing else.
2. In the *tail*, the device is told to approve a message $m$ and talks with the host for any number of rounds. The host outputs a signature $\sigma$, and the verifier $\mathsf{Ver}^f(\mathsf{st},m,\sigma)$ runs. The whole tail makes at most $z$ queries.

The use is *accepted* if $\mathsf{R}$ and $\mathsf{Ver}$ both accept. The verifier is deterministic, holds no secret and makes at most $v$ queries, so every observer can compute the set $V$ of its cells. The statement may contain $m$. Key blinding is the case where $\mathsf{st}$ is a key derived from a master key.

**Security definition.** Run an honest execution, then hand the outside $a$ more approvals and $T$ more queries. The quantity $`\mathrm{Adv}_a(T)`$ is its best probability of producing an accepted use of the account on a message that has not been approved. The scheme achieves *level* $\lambda$ if $`\mathrm{Adv}_a(T)\le T2^{-\lambda}`$ for all $T\ge 1$, for the $a$ and the executions at issue. When the uses rest on a prefix, as defined next, the execution comprises the prefix followed by the plans and messages of the uses, stopping before their tails. The forger is not charged for that execution's queries. Under a definition that charges for them, add them to $T$.

**The prefix.** Stop an honest execution, and call what has happened the *prefix*. Two views record all of it. The device's view $W$ has read a set $G$ of at most $Q$ cells. The outside's view $c_0$ holds the rest, including every message sent to the device. The *hidden cells* $Y$ are those of $G$ that are not in $c_0$.

The choice of $c_0$ leaves some freedom. The view $c_0$ may absorb anything the outside can do unaided, which can only make $Y$ smaller. If this costs $T_0$ queries on top of the honest execution, the forger bears them, and in every bound $`\mathrm{Adv}_a(T)`$ becomes $`\mathrm{Adv}_a(T+T_0)`$. The view $c_0$ may also leave out a reply unread; the reply and whatever was computed from it then count toward $W$ and $Q$.

Uses *rest on* the prefix if their messages are not yet approved and they meet three conditions.

- **(C1)** Their plans, $\mathsf{R}$ included, and their messages are made one after another. The only inputs of each are $c_0$, the earlier ones and fresh randomness. So neither a plan nor a message carries anything that the device sent after the stop.
- **(C2)** The only inputs of a tail are $c_0$, $W$, these plans, its message and fresh randomness.
- **(C3)** Besides its arguments and its $v$ queries, $\mathsf{Ver}$ consults only public data determined by $c_0$ and these plans.

By (C1) and (C2), $Q$ counts all of the device's work up to the last reply that the uses rely on, other than their own: setup, top-ups of keys, certificates and earlier approvals. If each reply carries the key for the next payment, then $Q$ grows with every payment.

Condition (C3) is what we mean by a device that proves nothing. An ideal proof vouches for oracle values that the verifier never queries, so an invented device could not imitate one. The verifier may check the proofs that the outside already holds and those that the plans make. It makes none itself, and checks none that is made in or after the reply. Nor does it check an earlier proof of the device's that only the reply reveals, or whose statement only the reply reveals. A black-box proof about committed data is allowed, since it is part of $\sigma$ and is checked by counted queries. The condition also keeps the verifier from reading ledger data later than $c_0$. So a payment's *anchor*, the ledger state to which its proof refers, must date from the prefix.

We write $\alpha$ for the completeness, the probability that a uniformly chosen one of the uses is accepted.

**State.** Condition (C2) makes the device stateless. If it keeps state, or if tails read one another, we treat the tails of $N$ uses as one long tail. The results then hold with $Nz$ for $z$, $`\mathrm{Adv}_N`$ for $`\mathrm{Adv}_1`$, and $|\mathcal{M}|/N$ for the size of the message space $\mathcal{M}$.

For rings and in Sections 6 to 8, the forger's view of the setup plays the part of $c_0$. For rings and quorums nobody proves, and $\mathsf{Ver}$ is a stateless oracle algorithm whose only inputs are the message, the signature and public data from the setup. Section 8 alone lets the host prove after the reply.

## 3. Three tools

The forger's invented device uses the real oracle wherever it has no invented value. It expects a fresh value there, but at a cell that the real device has read, the value may be correlated with what the forger has seen. So the forger first queries every cell that the device is likely to have read. This is the learning step of [Barak and Mahmoody's](https://eprint.iacr.org/2008/032) bound on key agreement.

A *view* $c$ is what the forger knows, and $L$ is the set of its cells. It starts as $c_0$ and grows in three ways: by drawing randomness, by querying a cell determined by $c$, and by receiving a hint whose distribution depends only on $(c,W)$. Given $(c,W)$, the oracle is still fresh outside $G\cup L$, because $(c,W)$ is a leaf of a decision tree that has read only those cells.

The view is $\tau$-*closed* if $\Pr[x\in G\mid c]\le\tau$ for every $x\notin L$. To *close* it at $\tau$, keep querying cells above that threshold until none is left. Each such query finds a new cell of $G$ with probability above $\tau$, and there are only $Q$ to find, so we expect at most $Q/\tau$ queries.

**Lemma 1 (closing).** For $y\ge 0$, all the closings at $\tau$ of one growing view together make more than $(y+1)Q/\tau+2$ queries with probability at most $e^{-y}$.

*Proof.* Let $E_i$ be the event that there is an $(i+1)$-th closing query. Put $a_i=\mathbb{E}[|G\setminus L|;E_i]\le Q\Pr[E_i]$, where $L$ is taken just before that query and the semicolon restricts the expectation to an event. The queried cell lies in $G$ with probability above $\tau$, so

```math
a_{i+1}\le a_i-\tau\Pr[E_i]\le(1-\tau/Q)a_i.
```

Summing the first inequality over $j=\lceil Q/\tau\rceil$ steps gives $`j\tau\Pr[E_{i+j}]\le a_i\le Qe^{-i\tau/Q}`$. Take $i=\lceil yQ/\tau\rceil$. ∎

When closing needs more queries than this we say that it *overruns*, and our forgers give up.

A *continuation* is a run on $(c_0,W,f)$ with its own randomness and at most $z$ queries. It ends with a verdict and a set $C$ of *checked* cells. The main example is a tail, with $C=V$.

A *retry* is the forger's imitation of a continuation. At a closed view, draw a device view $W'$, with cells $G'$, from the distribution of $W$ given $c$. Run the continuation on it, answering the cells of $G'$ from $W'$ and all others by real queries. Then add those queries and the randomness to the view, and close it again.

The retry *passes* if its verdict is yes and $C\cap G'\subseteq L$, for the set $L$ of the view at which it started. Every checked cell then held its true value, so a tail that passes would convince the real verifier. For comparison, let $\chi(c)=1$ if the true continuation has verdict yes and $C\cap G\subseteq L$, and $\chi(c)=0$ otherwise. The imitation is at least half as good as the original.

**Lemma 2 (retries).** At $\tau=1/(2z)$, we have $\Pr[\text{pass}\mid c]\ge\frac{1}{2}\mathbb{E}[\chi(c)\mid c]$. So if $c_i$ is the view at retry $i$, then

```math
\sum_i\mathbb{E}[\chi(c_i);\text{no pass before }i]\le 2\Pr[\text{some pass}].
```

*Proof.* Let $f_0$ be $f$ with the cells of $G\setminus L$ redrawn. Given $c$, the retry on $f_0$ is distributed like the true continuation, so it passes with probability $\mathbb{E}[\chi\mid c]$. It is also independent of $W$. Whatever its outcome, each of its queries outside $L$ therefore lies in $G$ with probability at most $\tau$. With probability at least $\frac{1}{2}$ none does, and then the retry on $f$ is the same run. The sum follows because first passes are disjoint events. ∎

The lemma needs the closing: without it, a retry in one [small example](../../code/keys/unlinkable-signing-rates/retries.py) is only a tenth as good as the original.

Redrawing also shows that others seldom stumble on the cells that closing leaves hidden.

**Lemma 3 (others miss the hidden cells).** Let $W$ be a run that has no input and outputs $pk$, and let $L$ be the cells found by closing the view $pk$ at $\tau$. Take a process whose only inputs are $pk$ and fresh randomness, and which makes $T$ queries, those of every run that feeds it included. It meets $G\setminus L$ with probability at most $T\tau$.

*Proof.* Given the closed view, its run on $f_0$ is independent of $W$. That run equals the true one up to the first cell of $G\setminus L$. ∎

## 4. The rate of unlinkable uses

### The verifier must read hidden cells

**Theorem 4 (one hidden cell).** Let $N$ uses rest on a prefix, and put $T_1=z(\lceil 2/\delta\rceil+2Q(1+\ln\frac{1}{\delta}))+2$. A uniformly chosen use is accepted and has $V\cap Y\ne\emptyset$ with probability at least $`\alpha-\mathrm{Adv}_0(T_1)-2\delta`$.

*Proof.* The forger's view starts with $c_0$ and the plans and messages, which by (C1) are randomness and queries determined by the view. It closes at $1/(2z)$ and makes $K=\lceil 2/\delta\rceil$ retries of the chosen tail, with $C=V$. A pass is a forgery that needed no approval. If the true use is accepted and $V$ misses $Y$, then $\chi=1$ at every view. By Lemma 2, this happens without any pass with probability at most $2/K\le\delta$. An overrun, at $y=\ln\frac{1}{\delta}$ in Lemma 1, costs another $\delta$. ∎

A few hidden cells are not enough either. A forger who gets one approval sees $V$, and can try each small subset of it as a guess at the hidden cells. With the right guess, it retries on new messages until an invented device needs no hidden cells but those. The work grows with the number of small subsets, so we write $`B(a,j)=\sum_{i\le j}\binom{a}{i}`$.

This argument needs random messages. Call a plan *new* if it depends on the message $m$ of the chosen use, directly or through another plan, and *old* otherwise. Here the choice of another use's message counts as a plan. We require $m$ to be uniform in a set $\mathcal{M}$ of unapproved messages, independently of the oracle, the prefix and the old plans. The execution that is free to the forger now holds only the old plans, and we count the queries of the new plans in $z$. A *rival* runs the new plans and the tail again, from the same state, with a newly drawn $m$. The checked cells of a use or a rival are those of its verifier and its new plans, and its verdict is yes if it is accepted.

**Theorem 5 (many hidden cells).** In this setting let $r\ge 1$, $B_Q=B(Q,r-1)$ and $K=\lceil 2B_Q/\delta\rceil\le\delta|\mathcal{M}|$, and put

```math
T_2=z+\frac{Qz}{\delta}\Bigl(1+\ln\frac{1}{\delta}\Bigr)+2+B(v,r-1)\Bigl(Kz+2Qz\Bigl(1+\ln\frac{B_Q}{\delta}\Bigr)+2\Bigr).
```

Then a uniformly chosen use is accepted and has $|V\cap Y|\ge r$ with probability at least $`\alpha-\mathrm{Adv}_1(T_2)-5\delta`$. At level $\lambda$, with constant $`\delta<\alpha/6`$ and $Qz\ll 2^{\lambda}\le|\mathcal{M}|$, the largest $r$ with $T_2\le\delta 2^{\lambda}$ satisfies

```math
r\log(e^2Qv/r^2)\ge\lambda-\log(Qz)-O(1).
```

*Proof.* Put the old plans in the view, and let the continuation be a rival. First close at $\delta/z$, and call the view's cells $L_1$. This overruns with probability at most $\delta$. As in Lemma 3, the new plans meet $G\setminus L_1$ with probability at most $\delta$. It remains to bound the event $E$ that the true use is accepted and that $S=(C\cap G)\setminus L_1$ lies in $V$ and has fewer than $r$ cells.

On $E$, a view that contains $S$ has $\chi=1$. But $S$ depends on the true use, so it is not a hint that Lemma 2 allows. We therefore compare two processes. Process $\mathbb{P}$ picks a uniform set of fewer than $r$ positions in the order in which $W$ read its cells, and takes as its hint those cells that lie outside $L_1$. It queries them, closes at $1/(2z)$ and makes $K$ retries. Process $`\mathbb{P}^{*}`$ takes $S$ as its hint and then follows the same rules. On $E$ the random hint equals $S$ with probability at least $1/B_Q$, so $`\mathbb{P}^{*}\le B_Q\mathbb{P}`$ path by path.

Under $\mathbb{P}$, the probability that $\chi=1$ throughout and no retry passes is at most $2/K\le\delta/B_Q$, by Lemma 2. So is that of an overrun, at $y=\ln(B_Q/\delta)$ in Lemma 1. Under $`\mathbb{P}^{*}`$, each therefore happens together with $E$ with probability at most $\delta$.

The forger closes at $\delta/z$, makes the new plans, gets one approval, and runs a branch for each subset of $V$ with fewer than $r$ cells. A branch starts from the view with cells $L_1$. It takes its subset as the hint of $\mathbb{P}$, with the values there, and keeps nothing else of the approved use: not its message, its new plans or its tail. On $E$ one branch is $`\mathbb{P}^{*}`$, and its retries draw the approved $m$ again with probability at most $\delta$.

For the last claim, take the largest such $r$. A use then reads at least $r$ hidden cells with probability at least $\alpha-6\delta>0$, so $r\le\min(v,Q)$. At $r+1$ the budget $T_2=O(Qz)B(v,r)B(Q,r)$ exceeds $\delta 2^{\lambda}$, and $B(a,r)\le(ea/r)^r$. ∎

### Hidden cells link uses

Let accounts 0 and 1 each have $N\ge 2$ uses, resting on prefixes of at most $Q$ device queries. We take the accounts to be independent in the following sense.

- **(Sep)** The accounts are stopped at the same moment, and their devices are disjoint. Nothing that one account does depends, even through a third party, on what the other does after the stop: its plans, messages and tails. On a shared ledger, all uses take their anchor from the moment of the stop.

Under (Sep), the honest execution can include a run of account $1-u$ to completion, and all of its actions can go into account $u$'s view $c_0$. Account $u$'s uses continue to rest on this larger prefix. With that, the hidden-cell sets $Y_0$ and $Y_1$ are disjoint, and none of the verifications of account $1-u$ intersects $Y_u$.

A *same pair* is two distinct uniform uses of a uniform account, and a *cross pair* is a uniform use of each. Let $\varepsilon$ be the best advantage in telling them apart, the difference between the two probabilities of saying "same". Suppose that a uniform use of either account $u$ has $|V\cap Y_u|\ge r$ with probability at least $p$, as Theorem 4 or 5 provides.

The theorem starts with the plain count of shared cells. Part (b) gains a factor $v/r$, by using other accounts to recognize the cells that everyone reads. Part (c) is for hosts that cannot keep count of their uses, and part (d) lets other devices supply decoys.

**Theorem 6 (rate).** Write $V$ and $V'$ for the verifier's cells in the two uses of a pair.

(a) The test that says "same" with probability $|V\cap V'|/v$ makes $2v$ queries and shows that

```math
v\varepsilon\ge\frac{p^2r^2}{Q}-\frac{v}{N-1}.
```

(b) Take same pairs from account 0. Let the observer also see a use of each of $\nu$ *reference accounts*. These uses lie in the view $c_0$ of account 0, and form, with a uniform use of account 1, an exchangeable family given everything that account 0 does. Let $\varepsilon$ be the best advantage of this observer. With $\varepsilon'=\varepsilon+v/(\nu+1)$,

```math
pN\le Q/r+N\sqrt{Q\varepsilon'/r}.
```

(c) Given the oracle and the prefix, let all uses be independent, and those of each account identically distributed. Then $\varepsilon'\ge p^2r/Q$ in (b). In (a), $\varepsilon$ does not depend on $N$, so we may take $N$ as large as the bound $p$ allows.

(d) In place of (Sep), stop $U\ge 2$ accounts with disjoint devices at one time. Let tails read later replies of other devices, while plans and messages depend on no later reply of any device. Treat all that follows the plans as one long tail of $z$ queries, so that $p$ and $r$ fall as $UN$ grows. In Theorem 5 take $NK\le\delta|\mathcal{M}|$, and let $`\mathrm{Adv}_N`$ be the best success after one honest run of the long tail, in which the account's device approves its $N$ messages and answers the other tails. Let a same pair come from a uniform account, and a cross pair from two distinct uniform accounts. Then

```math
v\varepsilon\ge\frac{1}{Q}\Bigl(\frac{(prU-v)^{+}}{U-1}\Bigr)^2-\frac{v}{N-1}.
```

*Proof.* Let $\phi_u(x)$ count the uses of account $u$ with $x\in V$, and let $\phi_u(X)$ be its sum over a set $X$ of cells.

(a) A same pair of account $u$ has mean overlap $\sum_x\phi_u(\phi_u-1)/(N(N-1))$, and a cross pair $\sum_x\phi_0\phi_1/N^2$. Average over $u$. Since $\sum_x\phi_u\le vN$, the difference is at least

```math
\frac{\Vert\phi_0-\phi_1\Vert^2}{2N^2}-\frac{v}{N-1}.
```

The other account's count vanishes on $Y_u$, so $\Vert\phi_0-\phi_1\Vert^2\ge\sum_u\phi_u(Y_u)^2/Q$ by Cauchy–Schwarz. Now use $\mathbb{E}\phi_u(Y_u)\ge prN$ and Jensen's inequality.

(b) Say "same" if $V\cap V'$ has a cell that no verification of a reference use reads. In a cross pair, these uses and that of account 1 are exchangeable given the use of account 0. So each cell of the latter is read by account 1 and by no reference with probability at most $1/(\nu+1)$, and the test says "same" with probability at most $v/(\nu+1)$.

For same pairs, let $a$ uses of account 0 read at least $r$ cells of $Y_0$, and fix $r$ such cells in each. No reference reads them. They make at least $(ar)^2/Q-ar$ coincidences among ordered pairs of uses, and one pair accounts for at most $r$. By convexity, $\bar{a}=\mathbb{E}a\ge pN$ satisfies $\bar{a}^2r/Q-\bar{a}\le N^2\varepsilon'$, which gives the bound.

(c) For (b), fix the oracle and the prefix, and let $p'$ be the probability that a use of account 0 reads at least $r$ cells of $Y_0$. Let $\pi(x)$ be the probability that it does and that $x$ is among the first $r$. Two uses share $\sum_x\pi(x)^2\ge(p'r)^2/Q$ of these cells on average, and at most $r$. So the test of (b) says "same" with probability at least $\mathbb{E}p'^2r/Q\ge p^2r/Q$. For (a), the distribution of a pair does not depend on $N$. The view $c_0$ holds the other account's $N$ uses, so $p$ is the bound for that execution.

(d) Let the view $c_0$ of account $u$ hold the others' prefixes. The old plans of all accounts lie in the forger's view. A retry simulates the whole long tail, with the other devices run from $c_0$ and device $u$ from $W'$, so Theorems 4 and 5 apply. The sets $Y_u$ are disjoint, so the mean of $`\phi_{u'}(Y_u)`$ over $u\ne u'$ is at most $`(vN-\phi_{u'}(Y_{u'}))/(U-1)`$. Also $`Q\Vert\phi_u-\phi_{u'}\Vert^2`$ is at least the sum of $`(\phi_u(X)-\phi_{u'}(X))^2`$ over $X=Y_u$ and $`X=Y_{u'}`$. Finish as in (a). ∎

Part (b) starts to matter at $\nu\gg vQ/r$, and says that hidden cells get used up, $r$ at a time. Its observer makes $(\nu+2)v$ queries, [over](../../code/keys/unlinkable-signing-rates/practical.py) $2^{38.6}$ at the round values of Section 1, and must know that no reference use belongs to account 0. Part (c) covers cloned wallets, a disk that rolls back, a new note spent on two forks of the chain, and a host that picks its key at random. For these, two uses already link with advantage of order $r^2/(vQ)$, or $r/Q$ with references. In part (d), a decoy is convincing only if the verifier reads its hidden cells too. For constant $p$, $N\gg vQ/r^2$ and $\varepsilon\ll r^2/(vQ)$, the bound forces $prU-v=o(rU)$, so the anonymity set has at most about $v/(pr)$ accounts.

### A pool of keys comes near the bound

The standard scheme that grows out of the toy is as follows. A one-time key has values of $\lambda_0$ bits and $w$ secrets. Here $w$ is the smallest even number such that $\binom{w}{w/2}\ge 2^{\lambda_0}$, approximately $\lambda_0+\frac{1}{2}\log\lambda_0$. For each $j\le N$, a single query $f(\mathsf{sd},j)$ on the device's $\lambda_0$-bit seed yields three things: the secrets of key $j$, a second seed, and a *tweak* of $2\lambda_0$ bits. Each of the other cells of key $j$, those of its tree below included, contains the tweak and a tag for its kind and position. The device hashes each secret, hashes the $w$ images to a root of $\lambda_0+\log N$ bits, and exports the roots to its host. A statement is a root, and $\mathsf{R}$ checks that it is among the account's roots.

A stateless device cannot prevent its host from requesting a key twice. Each key therefore always signs one fixed value: the public key of a stateless tree signature derived from the second seed. The tree then signs $m$. The device hashes the tree's public key to $\lambda_0$ bits, interprets them as a set of $w/2$ positions, and opens the secrets at those positions. The tree is the subset tree of Proposition 22 of [the page on forgers that redraw the oracle](../signing/signature-redraw-floors.md), with its parameters $b$, $k$, $L$, $L_0$ and $r_0$, and with seed and values of $\lambda_1\ge\max(k,L)\log b$ bits. It is built in the tail and contributes nothing to $Q$.

**Unforgeability.** Consider a forger that makes $T$ queries, receives at most $b^{L-L_0}$ approvals in total, and is given the tweaks. The probability that two tweaks coincide is at most $N^22^{-2\lambda_0}$. The verifier's queries are counted together with the forger's. A query at a cell of a tree is bad in the sense of that proposition. Any other query is bad in three cases:
- it is a cell $f(\mathsf{sd},\cdot)$ at the device's seed;
- it contains an unopened secret at its position;
- a cell other than the honest one returns the honest image at its position, one of the $N$ roots, or the digest of the honest tree's key.

Since each query has a single kind and a single tweak, it is bad with probability at most $\beta=\max(2^{1-\lambda_0},2^{1-\lambda_1}+(r_0/b)^k)$. The proposition's bound on crowded indices is superadditive in the number of signatures, so a single term $b^{-k-1}$ covers every tree. If no bad event occurs, an accepted use exhibits an honest key. Any other digest would open a secret that is still unopened. The use therefore also exhibits the honest tree, and that tree has signed $m$. It follows that

```math
\mathrm{Adv}_a(T)\le(T+v)\beta+b^{-k-1}+N^22^{-2\lambda_0}.
```

With $N\le 2^{\lambda/2}$ and at most $b^{L-L_0}$ approvals, the bound yields level $\lambda$ for $\lambda_0=\lambda+\lceil\log(v+1)\rceil+3$ and a tree with $k\log(b/r_0)\ge\lambda_0$. At $\lambda=128$ and $v\le 2^{10}$, the values $\lambda_0=142$ and $w=146$ suffice. Take $b=64$, $k=42$, $L=22$, $L_0=11$, $r_0=6$ and $\lambda_1=252$. This [allows](../../code/keys/unlinkable-signing-rates/practical.py) $2^{66}$ approvals, with $v=L(k+1)+w/2+2=1{,}021$ and $z\approx 2kb^2L\approx 2^{22.9}$.

Here $\mathsf{R}$ names the owner by the list of its roots. If it names it by a $\lambda_0$-bit digest of the list, under a tag of its own, a second preimage is one more kind of bad query, $\beta$ is unchanged, and the queries of $\mathsf{R}$ count in $T$.

**Unlinkability.** Until some query contains a device's seed, the cells $f(\mathsf{sd},j)$ are independent and uniform, regardless of the accounts they belong to. Consider an observer that makes $T$ queries and sees the uses but not the exports. Its advantage in linking two uses under different keys is therefore at most $(2T+1)2^{-\lambda_0}$. If two uses choose their keys at random, they land on the same key with probability $1/N$.

The prefix consists of $Q=N(w+2)$ queries, which makes $1/N=(w+2)/Q$. As $r$ is roughly $\lambda/\log(Qv)$ and $w=\lambda+O(\log(\lambda v))$, Theorem 6(b) and (c) fall short of this scheme by a factor of about $\log(Qv)$. Theorem 6(a) falls short by an additional factor of $v/r$. The export is $N(\lambda_0+\log N)$ bits long. Our bounds are on the number of queries. We do not settle whether the export must also grow by nearly $\lambda$ bits per use.

The count $w+2$ relies on cells and values of any length, since $f(\mathsf{sd},j)$ returns over 21,000 bits. If each secret, the second seed and the tweak took a query of their own, a key would cost $2w+3$ queries, and the pool would be about half as large. The pool's two bounds hold for classical queries only. A quantum search finds the seed in about $2^{\lambda_0/2}$ queries, which is $2^{71}$ at $\lambda_0=142$. Raising $\lambda_0$ to 256 makes $w=262$, and $Q=2^{20}$ is then enough for about 4,000 keys.

For the number of uses, though not for random picks, the factor $\log(Qv)$ disappears in a class of schemes. The next theorem does not assume unlinkability. It asks instead that no use draw on secrets made in another's tail, and that the outside can recognize the hidden cells of the prefix, as tags allow. Section 6 proves it.

**Theorem 7 (queries per use).** Put all old plans in $c_0$, and let $N$ uses run in turn. Each draws a new uniform message from one set $\mathcal{M}$, none of whose messages the prefix approved, and makes its new plans and its tail in at most $z$ queries. Its inputs are $c_0$, the earlier uses, the message, fresh randomness and, for the tail, $W$. So state is allowed. The verifier obeys (C3), for $c_0$ and the use's own plans. Let $\alpha\ge\frac{1}{2}$ and $|\mathcal{M}|\ge 2^{2\lambda}$. Suppose that the outside can tell which checked cells of accepted uses lie in $Y$. Suppose also that no use or rival checks a cell that an earlier tail was the first to read and that the outside had not seen before this use. If the scheme has level $\lambda$ for $q_s$ approvals and $`N\le N_{\mathrm{max}}=\min(q_s,2^{\lambda}/(200\lambda z^2\ln(120\lambda)))`$, then

```math
Q/N\ge\min\bigl(z,\ \alpha(\lambda-\log(160\lambda z))\bigr).
```

## 5. Rings and richer oracles

### Ring signatures

In a ring signature, $k\ge 2$ members generate their keys alone, in at most $Q$ queries each. A use consists of signing for this fixed ring and verifying, and $`\mathrm{Adv}_0`$ is the probability of forging from the public keys. A member signs from its own key, state and randomness, the ring and the message. Its messages depend on no signature, and on nothing of the other members' but their public keys. Any queries made to choose a message count in $z$.

Any member can sign for the ring, so Theorem 4 says only that the verifier reads a hidden cell of *some* member. But the signer cannot find the other members' hidden cells, by Lemma 3. The cell must be its own, and gives it away.

**Theorem 8 (rings).** For $a\ge 1$, put

```math
\tau=\frac{\delta}{kv(kQ+az)},\qquad T=\frac{kQ}{\tau}\Bigl(1+\ln\frac{k}{\delta}\Bigr)+2k+T_1,
```

with $kQ$ for $Q$ in $T_1$, and with $az$ for $z$ there if members keep state.

(a) Let members 0 and 1 sign $N=a\ge 2$ times each, and let $\alpha$ be the lesser of their completenesses. The bound of Theorem 6(a) holds with $r=1$ and $`p=\alpha-\mathrm{Adv}_0(T)-5\delta`$, provided that $p\ge 0$.

(b) Let signing be stateless, with messages drawn independently from one distribution, and let $\alpha$ be the completeness of member 0. Give an observer $\nu_0=\lceil Q/\delta\rceil$ signatures known to be by member 0, and $a-1=\lceil v\nu_0/\delta\rceil$ known to be by member 1. It can tell which of them made a new signature with advantage at least $`\alpha-\mathrm{Adv}_0(T)-7\delta`$.

*Proof.* Let $G_u$ be the cells of member $u$'s key generation, $L_u$ the cells found by closing the view $pk_u$ at $\tau$, and $Y_u=G_u\setminus L_u$. Treat all the members as one device, and let $c_0$ hold the keys and every $L_u$. One of these closings overruns with probability at most $\delta$. Count the signer's choice of message, and its earlier uses if it keeps state, as part of the tail. A pass is still a forgery, since no message is approved. By Theorem 4, a verification for signer $u$ meets some $`Y_{u'}`$ with probability at least $`\alpha-\mathrm{Adv}_0(T)-3\delta`$. By Lemma 3, it meets one with $u'\ne u$ with probability at most $\delta/v$.

(a) Lemma 3 also gives $`\mathbb{E}\phi_{1-u}(Y_u)\le N\delta`$. The sets $Y_0$ and $Y_1$ may overlap, but the parts of them where $`\phi_u>\phi_{1-u}`$ are disjoint. So $`Q\Vert\phi_0-\phi_1\Vert^2\ge\sum_u((\phi_u(Y_u)-\phi_{1-u}(Y_u))^{+})^2`$, and we finish as in Theorem 6(a).

(b) Answer 0 if the new verification shares a cell with a known signature of member 0, and no known signature of member 1 has that cell. If member 1 signed, this has probability at most $v\nu_0/a\le\delta$, by exchangeability. If member 0 signed, every cell of $V\cap Y_0$ occurs in a known signature of member 0, except with probability $Q/(\nu_0+1)\le\delta$. And member 1 never meets $Y_0$, except with probability $\delta$. ∎

When the scheme's costs are polynomial, so are the observer's. In this model, then, no stateless many-time ring signature that uses a random oracle as a black box is unlinkable against an observer with a signing oracle. Members who keep their own state can sign unlinkably only $O(vQ)$ times. A single use is possible: [Scafuro and Zhang](https://eprint.iacr.org/2021/1054) build a simple and fast one-time traceable ring signature from a random oracle alone. Linkable schemes do not claim what the theorem rules out, and schemes with a public bulletin board lie outside the model.

We anticipate the same rate for group signatures in which members get no further messages from the issuer after joining, and an informal argument follows. Secrets from the issuer may be shared among the members, and a cell that all of them know does not link anyone. However, the eavesdropper from [Barak and Mahmoody's](https://eprint.iacr.org/2008/032) key-agreement bound, applied between a single member and all the others, finds the cells read by both sides. Were those cells sufficient for signing, that member and the issuer could each produce the same forgery, whose opening would then allow the member to escape or the issuer to frame someone. A traceable and non-frameable scheme therefore has the verifier read cells that the other members do not, and the counting of Theorem 8(a) can be repeated.

### Ciphers and permutations

Real hash functions are assembled from block ciphers and permutations, which raises the question of whether those primitives would help. An *ideal cipher* assigns to each key and each even block length a uniform permutation that answers queries in both directions. An ideal permutation is the special case with one key.

Our strategy is a reduction to the random oracle. By a result of [Dai and Steinberger](https://eprint.iacr.org/2015/1069), an 8-round Feistel network with random round functions is indifferentiable from a random permutation $E$ on $2\kappa$-bit blocks. Spelled out, there exist a constant $c$ and a simulator $\mathsf{Sim}$ such that no distinguisher making $T$ queries can tell the network and its round functions from $E$ and $`\mathsf{Sim}^E`$ with advantage above $cT^82^{-\kappa}$. The simulator queries $E$ at most $cT^4$ times.

Let $\kappa$ be fixed. A block length is *short* when it is less than $2\kappa$. We *compile* a scheme into one over a random oracle by treating long and short blocks differently. On a long block, all parties evaluate the Feistel network, and its round $i$ queries cells tagged with the key, the length and $i$. On a short block, each key and length gets one cell, which holds its whole permutation.

**Theorem 9 (ideal ciphers).** Take an experiment of Theorem 4, 6 or 8 on the compiled scheme, in which all parties, the ideal proofs, the forger and the observer make at most $`T^{*}`$ queries together. Put $`\xi=3c(T^{*})^92^{-\kappa}`$ and $`T'=2c(T^{*})^5+2^{2\kappa}T^{*}`$. The compiled scheme has $8Q$, $8v$ and $8z$ for $Q$, $v$ and $z$. Its completeness is at least $\alpha-\xi$, and its forger succeeds with probability at most $`\mathrm{Adv}_a(T')+\xi`$. If its observer has advantage $\varepsilon$, then an observer of the original scheme with $T'$ queries has advantage at least $\varepsilon-2\xi$.

*Proof.* Compiling keeps the inputs of every plan, tail and verifier, so the conditions of Section 2 and (Sep) still hold. View the experiment as one distinguisher. Its honest parties, the relation $\mathsf{R}$ and the final verification query the permutation. Its forger or observer queries the round functions, and recovers the round values in $c_0$ by asking for them again. That makes at most $`\frac{9}{8}T^{*}`$ queries. At most $`T^{*}`$ pairs of a key and a long length are used. Replace them one at a time, in the order of first use, by $E$ and a copy of the simulator. Each step costs at most $`3c(T^{*})^82^{-\kappa}`$, and each copy makes at most $`2c(T^{*})^4`$ queries. At the end we have the original scheme, attacked by the forger or observer together with its simulators. A cell for a short block costs at most $2^{2\kappa}$ queries to read. An advantage compares two experiments, and so loses $2\xi$. ∎

Suppose all costs are polynomial, and let $\kappa=O(\log\lambda)$ be large enough that $\xi\ll 1/(vQ)$. This choice keeps $T'$ polynomial, and, as before, Theorems 6 and 8 cap the scheme at $O(vQ)$ unlinkable uses. The forger of Theorem 5 uses nearly $2^{\lambda}$ queries, more than this reduction can accommodate, so it gives only $r=1$.

At the round values of Section 1 the reduction gives nothing. Theorem 1 of Dai and Steinberger has $c=7{,}400{,}448\approx 2^{22.8}$. After compiling, $T_1$ alone [is](../../code/keys/unlinkable-signing-rates/practical.py) $2^{47.2}$, so $\xi\le\delta$ needs $\kappa\ge 454$, and then $T'\ge 2^{955}$. A block of 128 bits is short for every useful $\kappa$, and reading one such cell takes up to $2^{128}$ queries. The term $`2^{2\kappa}T^{*}`$ drops out if the scheme uses no short block, as with a single permutation of 1,600 bits, since forger and observer query only the lengths that honest parties do. But the paper's bound of $32T^4+8T^3$ on one simulator's queries already exceeds $2^{128}$ at $T=2^{31}$.

### Public-key encryption

A wallet also has a KEM, and encryption does not reduce to a random oracle. It does not help either. *Ideal encryption* provides, for each length $\kappa$, three oracles in addition to $f$. The key map $\mathsf{gen}(sk)=pk$ is a uniformly random injection of $\kappa$-bit strings into strings of a single length between $\kappa$ and $2\kappa$. For every such string $pk$, the map $\mathsf{enc}(pk,y,y')$ is a uniformly random injection that sends a $\kappa$-bit plaintext $y$ together with $\kappa$-bit randomness $y'$ to a $3\kappa$-bit ciphertext. The third oracle, $\mathsf{dec}(sk,\cdot)$, inverts $\mathsf{enc}(\mathsf{gen}(sk),\cdot,\cdot)$. It outputs $y$, or $(y,y')$ in one variant, and it outputs $\bot$ when no preimage exists. Because ciphertexts are sparse, finding a valid one means encrypting.

Since the answers of these oracles are correlated, we count *names* instead of cells. We require every query $\mathsf{dec}(sk,y'')$ to be preceded by the query $pk=\mathsf{gen}(sk)$. These added queries are not counted in $Q$, $v$ or $z$. A query's name is one of $(\mathsf{gen},sk)$, $(\mathsf{enc},pk,y,y')$, $(\mathsf{dec},pk,y'')$, or a cell of $f$. Queries to $\mathsf{gen}$, $\mathsf{enc}$ and $f$ are called *forward*, and each one *covers* its own name. An $\mathsf{enc}$ query answered with $y''$ covers $(\mathsf{dec},pk,y'')$ as well. In this setting, $G$ consists of the names covered by the device's forward queries, hence $|G|\le 2Q$. For a view, $L$ consists of the names it has queried or covered. $L$ also contains $(\mathsf{enc},pk,y,y')$ whenever a decryption has returned $(y,y')$. As earlier, $Y$ consists of the names in $G$ that are not in the set $L$ of $c_0$. $V$ is the set of names that the verifier queries, and it has at most $2v$ of them.

Choose $\kappa_0$. Taken together, the tables for lengths below $\kappa_0$ contain $t_0=O(2^{4\kappa_0})$ entries, which we include in $c_0$. In every experiment that follows, queries at those lengths are answered from these tables. Let $`T^{*}`$ bound the number of all remaining queries in the setting of the theorem under consideration. These are the queries of the entire honest execution, of the forger and of the closings, plus the added ones. Set $`\xi=4(T^{*})^22^{-\kappa_0}`$.

**Theorem 10 (ideal encryption).** Let $`T'_1=t_0+z+\frac{4Qz}{\delta}(1+\ln\frac{1}{\delta})+2`$.

(a) A uniformly chosen use is accepted and has $V\cap Y\ne\emptyset$ with probability at least $`\alpha-\mathrm{Adv}_0(T'_1)-2\delta-2\xi`$. Theorem 6 holds with this $p$, with $r=1$, and with $2Q$ and $2v$ for $Q$ and $v$.

(b) Theorem 8 holds with $2Q$, $2v$ and $2z$ for $Q$, $v$ and $z$, with $`T'_1`$ at $kQ$ (and at $az$, with state) for $T_1$, and with $(k+2v+2)\xi$ subtracted from $p$ and from the advantage.

*Proof.* We compare the true tables with answers made *on demand*. There a covered name is answered consistently with the query that covered it. Any other forward query gets a uniform new value, and any other $\mathsf{dec}$ name gets $\bot$. Call it a *clash* if a new value of $\mathsf{gen}$ or $\mathsf{enc}$ already occurs, as a public key or a ciphertext, in an earlier name or answer of the same length $\kappa$. Each new value clashes with probability at most $`T^{*}2^{-\kappa_0}`$. Sample the true tables lazily. Short of a clash, they differ from the answers on demand only if an uncovered $\mathsf{dec}$ name is valid, which has probability at most $2^{1-\kappa_0}$ per query. So in any experiment, the two can be coupled to agree, with no clash, except with probability $\xi$.

(a) Let $\mathbb{H}$ be the experiment on demand that runs the prefix and the plans, and then closes the view at $\tau=\delta/(2z)$. The closing is over the names that the view can query: forward names, and $\mathsf{dec}$ names under a key whose $\mathsf{gen}$ name is in $L$. Probabilities given $c$ are those of $\mathbb{H}$. Lemma 1 holds with $2Q$ for $Q$, since each queried name lies in $G\setminus L$ with probability above $\tau$ and then joins $L$. With true tables, the closing can be put before the true tail without changing it. So the true use is accepted with $V\cap Y=\emptyset$ with probability at most $\mathbb{E}\chi(c)+\delta+\xi$, where $\chi$ refers to a tail on demand after $\mathbb{H}$, and $\delta$ pays for an overrun.

The forger makes one retry. It draws $W'$ given $c$, and answers each name from $L$, from $G'$, or from what the retry has covered. It answers the other forward names by real queries, even encryptions under the device's key, and the other $\mathsf{dec}$ names by $\bot$ without a query. That takes at most $z$ queries. Compare the *ideal* retry, which takes new values in place of real queries. Given $c$, this is distributed like the true tail on demand, so it passes with probability $\mathbb{E}[\chi\mid c]$, and it is independent of $W$.

Sort the at most $2z$ names that the ideal retry answers with a new value or with $\bot$. Forward names, and $\mathsf{dec}$ names under keys in $L$, each lie in $G$ with probability at most $\tau$. A $\mathsf{dec}$ name under a key that the retry has just made lies in $G$ only after a clash. The remaining $\mathsf{dec}$ names are under keys whose $\mathsf{gen}$ name lies in $G'\setminus L$, and on a pass the verifier queries none of them. So, except with probability $\delta$ and short of a clash, the real retry on demand is the same run, and every name in its $V$ has the answer that the oracles give. Returning to true tables costs $\xi$, which covers the clash.

Theorem 6 adds only counting with the true tables. The view $c_0$ of account $u$ holds all the queries of account $1-u$, so $`G_{1-u}`$ and the names of its verifications miss $Y_u$.

(b) For each member $u'$, run on demand its key generation first, then its closing, then all the rest. There Lemma 1 bounds the overrun, and Lemma 3 holds for names. A forward name of the process, or a $\mathsf{dec}$ name under a key in $`L_{u'}`$, lies in $`Y_{u'}`$ with probability at most $\tau$. Any other key comes from a forward query of the process, and if that query misses $`Y_{u'}`$, a $\mathsf{dec}$ name under the key lies there only after a clash. Passing to true tables costs $\xi$ for each of the $k$ members. Part (a) costs $2\xi$, and the bound on $`\mathbb{E}\phi_{1-u}(Y_u)`$, a count of up to $2v$ names per use, costs $2v\xi$. ∎

If every cost is polynomial, including the cost of the honest execution, one can choose $\kappa_0=O(\log\lambda)$ big enough for $(k+2v+2)\xi\le\delta$ to hold. With that choice $t_0$ is polynomial, and the limit of $O(vQ)$ unlinkable uses still applies.

At the round values of Section 1, $`T^{*}>2^{47.1}`$, so $\xi\le\delta$ [needs](../../code/keys/unlinkable-signing-rates/practical.py) $\kappa_0\ge 102$, and tables for all shorter lengths would hold more than $2^{404}$ entries. But closings and retries query only lengths that honest parties use, so $t_0$ need count only those. For a scheme with the single length $\kappa=128$, take $\kappa_0=128$. Then $t_0=0$, and part (a) loses only $2\xi\le\delta$ as long as $`T^{*}\le 2^{60}`$.

The picture changes for trapdoor permutations, which have dense images. With $O(k)$ queries, the ring signature of [Rivest, Shamir and Tauman](https://doi.org/10.1007/3-540-45682-1_32) (Asiacrypt 2001) conceals a signer among $k$ such permutations, however many signatures are made. The standard example of a trapdoor permutation, RSA, is broken by [Shor](https://arxiv.org/abs/quant-ph/9508027)'s algorithm.

## 6. Signing histories

So far we have stopped an account once. But a many-time signer keeps making hidden cells, and the verifier of a tree signature reads cells of every age: old ones near the root, and new ones near the leaves. To count them all, we run the forger against a whole history of $q_s$ signatures.

Ask how many bits it takes to say which hidden cells signatures $n$ to $2n$ reveal. If $b$ bits per signature are enough, then a new signature has probability around $2^{-b}$ of needing no others, and about $2^b$ retries give a forgery. So a secure scheme must spend about $\lambda$ bits per signature at every scale $n$. After a setup of $Q_0$ queries, the scale doubles $\Lambda=\log(q_s/Q_0)$ times.

Now let a stateless signer make $q$ queries per signature. A cell from the first $n$ signatures is one of $qn$. If the next $n$ signatures reveal a few each, pointing one out takes about $\log q$ bits. Each doubling of the scale reveals twice as many cells of that age, and saves a bit. Over all scales, a cell is therefore worth about $\frac{1}{2}\log^2q$ bits, and the number of cells that a verification needs is about

```math
v^{*}=\frac{2\lambda\Lambda}{\log^2q}.
```

The precise argument adapts the bounds for one stateless signer in [the page on redraws](../signing/signature-redraw-floors.md), whose forger may redraw oracle answers. We add a forger for a fixed oracle whose cells show their age, and a description in which the setup's cells cost nothing.

### Runs and games

A setup reads at most $Q_0$ cells that the forger does not see. Then each *run* signs a uniform $m\in\mathcal{M}$, where $|\mathcal{M}|\ge 2^{2\lambda}$, and verifies the signature, in at most $z$ queries. Signers may keep state unless we say otherwise. The verifier keeps none: it is one function of $m$, $\sigma$ and setup data that the forger sees. The *history* $H_i$ records the setup and the first $i$ runs: their randomness, their cells $D_i$ and the values. Given $`H_{i-1}`$, run $i$ is a *fresh run*, with the cells of $`D_{i-1}`$ answered from the history and all others by new draws.

The forger sees part of the setup and of each run, always including $m$, $\sigma$ and $V$. Write $O_i$ for the cells *seen* by the end of run $i$, and $P_i=D_i\setminus O_i$ for those still hidden. We number the cells that are ever hidden in the order of the runs that first read them, and call these numbers *ranks*.

Each application designates some accepted runs as *good*, by a test that the forger can carry out and that does not depend on $i$. The indicator of a good run is $A$, and $\alpha$ denotes its mean over the runs that we describe. This mean must be at least $\frac{1}{2}$. In each run the application also selects a set $\tilde{V}$ of seen cells. The cells that run $i$ *reveals* are $`Z_i=\tilde{V}_i\cap P_{i-1}`$, and $H_i$ must determine them. Before Section 8, every accepted run is good and $\tilde{V}=V$. The ranks revealed by the good runs of a *block* $\mathcal{B}$ of consecutive runs form the set $`\Sigma_{\mathcal{B}}`$.

Level $\lambda$ is now for $q_s$ signatures, in one of two games. The *plain game* is the usual one, with $f$ fixed. In the *late game*, from Section 2 of [the same page](../signing/signature-redraw-floors.md), the forger has more power after its last signature: for one query, it can redraw a cell or restore one of its earlier values. Fewer schemes withstand this, so a lower bound in the late game says less. It also binds schemes that resist quantum attackers with the same redraws.

### Short descriptions give forgeries

The first lemma turns a short description of $`\Sigma_{\mathcal{B}}`$ into a good chance that a fresh run needs nothing more. A forger in the plain game makes queries of its own, and these change what is fresh. So we allow a *reader*. Given a set $\Sigma$ of ranks, it makes extra queries before each run $i\in\mathcal{B}$, chosen from $`H_{i-1}`$, $\Sigma$, its randomness and its earlier answers.

**Lemma 11 (chain rule).** Fix a block and a reader. Let $\beta_i(\Sigma)$ be the probability that a fresh run, on $`H_{i-1}`$ and the reader's answers so far, is good and reveals only ranks in $\Sigma$. For every distribution $\Pi$ on sets of ranks,

```math
\mathbb{E}\sum_{i\in\mathcal{B}}A_i\ln\frac{1}{\beta_i(\Sigma_{\mathcal{B}})}\le|\mathcal{B}|\ln 2+\mathbb{E}\ln\frac{1}{\Pi(\Sigma_{\mathcal{B}})}.
```

*Proof.* For fixed $\Sigma$, let $X_i$ be $\frac{1}{2}+1/(2\beta_i)$ if run $i$ is such a run, and $\frac{1}{2}$ otherwise. Its conditional mean is at most 1, so $`\mathbb{E}\sum_{\Sigma}\Pi(\Sigma)\prod_iX_i\le 1`$. Keep only the term of $`\Sigma_{\mathcal{B}}`$, and use Jensen's inequality. ∎

The last term is the length, in nats, of a description of $`\Sigma_{\mathcal{B}}`$. We say that $N$ runs have *cost* $h$ if a random block of them, drawn independently of everything else and with a fixed distribution $`\Pi_{\mathcal{B}}`$ for each block, achieves $`\mathbb{E}[\ln(1/\Pi_{\mathcal{B}}(\Sigma_{\mathcal{B}}))/|\mathcal{B}|]\le\alpha h`$. Here $\alpha$ is the mean of $A$ over a uniform run of the random block. The next lemma bounds the cost of a stateless signer, by averaging over $J$ scales.

**Lemma 12 (scales).** Let runs be stateless, so that they are independent and identically distributed given $f$ and the setup, and let the ranks in $P_i$ be at most $Q_0+qi$, with those of $D_0$ first. For $`0<s\le q`$, let $n_0\ge\max(1,1.4Q_0J/s)$ be an integer, and put $N=n_02^J$. Take one extra run $\rho$, and let $Z_i(\rho)$ be what it would reveal in place of run $i$. If $`\mathbb{E}[A\,|\bigcup_{i\le N}Z_i(\rho)\setminus D_0|]\le\alpha s`$, then $N$ runs have cost

```math
h=\frac{s\ln^2(16qJ/s)}{2J\ln 2}.
```

*Proof.* Take $\mathcal{B}=(n_j,2n_j]$, where $n_j=n_02^j$ and $`j<J`$ is uniform. Put $\theta=s/(2J\ln 2)$, $\Delta=3q/\theta$ and $a_j=\theta n_j\ge Q_0$, so that the block reveals no rank above $\Delta a_j$. Let $\Pi$ include each rank $y\le\Delta a_j$ independently, with odds of $o_y=\min(1,a_j/y)$ to 1. Comparing with an integral gives $`\sum_y\ln(1+o_y)\le a_j\ln 2+a_j\ln\Delta`$. So

```math
\ln\frac{1}{\Pi(\Sigma)}\le\sum_{y\in\Sigma}\Bigl(\ln\frac{y}{a_j}\Bigr)^{+}+a_j\ln(2\Delta),
```

and the cells of $D_0$ add nothing to the sum. Runs are independent given $f$ and the setup, so we may replace run $i$ by $\rho$ and follow each cell of $\rho$ through all the scales. As $a_j$ doubles, the cell pays at most $`\sum_{i\ge 0}(\ln\Delta-i\ln 2)^{+}\le\ln^2(\sqrt{2}\Delta)/(2\ln 2)`$ in total. So the mean per run is at most $\alpha\theta(\ln^2(\sqrt{2}\Delta)+2\ln(2\Delta))\le\alpha\theta\ln^2(e\sqrt{2}\Delta)$, and $`6e\sqrt{2}\ln 2<16`$. ∎

The same proof works unchanged for a class of cells, ranked among themselves, provided that the run that first reads a cell determines whether the cell belongs to the class. In that case $Q_0$, $q$ and $s$ count only cells in the class. For disjoint classes over the same random block, the descriptions multiply and the costs add.

A late forger can make fresh runs by redrawing. A plain forger has to forget instead, keeping only the earlier runs and the old cells that the block reveals. So it must know which cells are old. Cells are *typed* if anyone can tell, for each cell of $V$, whether the setup or which run first read it. This is natural in a tree, where a cell names its node and each signature shows its path.

**Theorem 13 (two forgers).** Let $N$ runs have cost $h$, where $Q_0\le zN$ and $`N\le N_{\mathrm{max}}=\min(q_s,2^{\lambda}/(200\lambda z^2\ln(120\lambda)))`$. Then $h\ge\lambda\ln 2-\ln(160\lambda z)$ in each of two cases.

(a) The scheme has level $\lambda$ in the late game, and $\tilde{V}=V$.

(b) It has level $\lambda$ in the plain game, and two conditions hold, as they do if $\tilde{V}=V$ and cells are typed.

- (i) For each $i$, the forger can tell which cells of $`D_{i-1}`$ have their rank in $`\Sigma_{\mathcal{B}}`$.
- (ii) These cells and what it saw before run $i$ determine further queries, at most $Q_0+zN$ in all. After them, its view contains $`V\cap D_{i-1}`$ for every good run that reveals only these cells.

*Proof.* Put $h'=h+2\ln 2+1$ and $K=2e^{h'}$. If the claim fails, then $`h'<\lambda`$ and $`Kz<0.14\cdot 2^{\lambda}/\lambda`$. By Lemma 11 and Markov's inequality, for any reader, a uniform run of the block has $`\beta_i(\Sigma_{\mathcal{B}})>e^{-h'}`$ with probability at least $p'=1/(2h')$. Each forger below makes at most $K+N$ tries, so one of them draws a signed message with probability at most $`(K+N)N2^{-2\lambda}<2\cdot 10^{-4}/\lambda`$.

(a) This forger needs no reader. It watches $N$ runs, draws a history $`H'_N`$ given what it saw, and picks the best $i$. It then makes $\lceil K\rceil$ fresh runs on $`H'_{i-1}`$, redrawing all other cells. A good run on a new $m$ with $`V\cap D'_{i-1}\subseteq O_N`$ is a forgery, since its verifier reads only true values. The forger finds one with probability at least $(1-e^{-2})p'-2\cdot 10^{-4}/\lambda>0.4/\lambda$.

(b) The forger watches $N$ runs, draws $\mathcal{B}$, and builds one growing view. For each $i\in\mathcal{B}$ in turn, it adds what it saw before run $i$, the cells of (i) and the queries of (ii). It closes at $1/(2z)$ against the cells of $H_N$ outside the seen part of the setup, at most $2zN$ in number. Then it makes $K'=\lceil K/|\mathcal{B}|\rceil$ retries, each on a history $`H'_{i-1}`$ drawn given the view.

For fixed $j\le K'$, the queries made before retry $(i,j)$ are those of a reader, which defines $`\beta_{i,j}`$. Redrawing $D_N\setminus L$, as in Lemma 2, shows that this retry passes with probability at least $`\frac{1}{2}\mathbb{E}[\beta_{i,j}\mid c]`$. Summing within each block, the probability $\pi$ of some pass has $Ke^{-h'}(p'-\pi)\le 2\pi$, so $\pi\ge p'/2$. With $y=\ln(40\lambda)$ in Lemma 1, an overrun costs $1/(40\lambda)$, and the forger succeeds with probability above $0.22/\lambda$.

Neither forger makes more than $`(2N+K)z+2zN(1+2z(y+1))+2<0.18\cdot 2^{\lambda}/\lambda`$ queries, so each contradicts level $\lambda$. ∎

*Proof of Theorem 7.* We may assume that $Q\le zN$. Apply Theorem 13(b) to $H_0=(W,c_0)$, whose unseen cells are $Y$, so that $Q_0=Q$. Run $i$ is use $i$ with its message, new plans and tail, its rivals are the fresh runs, and checked cells serve as $V$. By hypothesis only cells of $Y$ are revealed, and the forger can tell which. A single block, with the uniform distribution on the subsets of $Q$ ranks, has cost $h=Q\ln 2/(\alpha N)$. ∎

Lemma 12 and Theorem 13 combine into one inequality. Put $\lambda'=\lambda-\log(160\lambda z)$. With the least $n_0$ that the lemma allows, write $\mathcal{F}(s,q)$ for the statement that every $J\ge 1$ with $`n_02^J\le N_{\mathrm{max}}`$ has

```math
s\log^2(16qJ/s)\ge 2J\lambda'.
```

It simplifies in the *main range*, where $\lambda\le q$, $\log^2q\le\lambda/4$, $\log z=o(\lambda)$, $`q_s=N_{\mathrm{max}}`$ and $\Lambda\gg\log\lambda$. The first two conditions need $\lambda\ge 256$. The largest $J$ is then at least $\Lambda-O(\log\lambda)$. For $s\ge 1$ the inequality forces $s\ge J$, and hence $`s\ge(1-o(1))v^{*}`$, even with $\max(q,s)$ for $q$.

## 7. Quorums with a dealer

The plainest way to require $t$ signers is to give each a tree of its own, which multiplies the verifier's work by $t$. Our lower bound grows by the same factor, provided that the setup makes far fewer than $q_s/t$ queries and nobody hashes inside secure computation.

A *dealer* makes $Q_0\ge 1$ queries. It hands out a verification key $vk$, a cache, and shares that may be correlated in any way. A run is a session of a host and $t$ fixed signers, the *members*, followed by $\mathsf{Ver}$. A session may have any number of rounds, with randomness, memory, private channels, and ideal functionalities that do not query the oracle. Each member makes at most $q$ queries in it. The forger sees the host and $t-1$ members, who are chosen at the start and follow the protocol. It must sign a message that had no session.

**Theorem 14 (verifier queries).** Let nobody keep state across sessions, and let $\alpha\ge\frac{1}{2}$. Suppose that $V$ has at most $v_1\le v$ cells outside $D_0$ that were read by one member alone in the first session to read them. Let the scheme have level $\lambda$ in the late game, or in the plain game with typed cells. Then $\mathcal{F}(s,\max(q,s))$ holds for $s=\max(1,v_1/t)$. In the main range, $`v_1\ge(1-o(1))tv^{*}`$.

*Proof.* Draw the honest member uniformly. The history does not depend on this choice. A cell outside $D_0$ is ever hidden only if that member alone read it first, which has probability at most $1/t$. Now apply Lemma 12 and Theorem 13, noting that $Q_0\le n_0s\le zN$. ∎

Separate trees are off by at most a factor of 2. Let each member hold a subset tree of the first shape given after Proposition 22 of [the page on redraws](../signing/signature-redraw-floors.md). In the main range, with $\log v=o(\log q)$ and $\log(qQ_0)=o(\log q_s)$, these trees have $`v=(2+o(1))tv^{*}`$ altogether.

For one signer in the late game, that page has sharper bounds. Its Theorem 13 has $\log^2(q/v)$ for our $\log^2q$, and its Corollary 9 has up to $\Lambda+\log q$ for $\Lambda$. A perfectly complete quorum is also one stateless signer. At $q=\lambda^3$, $z=O(q)$ and $\Lambda=\Theta(\lambda)$, that theorem has about $\log^2\lambda$ where $\mathcal{F}$ has $\log^2(16qJ/s)\approx 4\log^2\lambda$, so there the late form of Theorem 14 gives no better bound on $v$ for $t\le 4$.

Without typed cells, or with state, the single stop of Theorem 5 still gives the factor $t$, though not the factor $\Lambda$. If the signature spells out the verifier's cells, we also get a bound on its length: a short signature cannot name hard-to-guess cells of every member.

**Theorem 15 (plain game, any cells, state allowed).** Let $N=\lceil Q_0/\delta\rceil\le q_s$ and $Q=Q_0+qN\ge 2$. The following forgers use $N$ sessions.

(a) Take $K$ and $T_2$ from Theorem 5 at $r=\min(\lfloor v/t\rfloor,Q)+1$, and let $NK\le\delta|\mathcal{M}|$. A forger with $Nz+T_2$ queries wins with probability at least $(\alpha-\delta)/t-5\delta$.

(b) Let $(vk,m,\sigma)$ fix $V$, with $v\ge 2$ and $|\sigma|\le\ell$. Let $r\ge 1$ and $\eta>0$ satisfy $tr\log(1/(v\eta))\ge\ell+1+\log\frac{1}{\delta}$, and let $K=\lceil 2Q^r/\delta\rceil\le\delta|\mathcal{M}|/N$. A forger wins with probability at least $(\alpha-2\delta)/t-4\delta$, and its queries number at most

```math
Nz+v^r\Bigl(Kz+\Bigl(r\ln Q+2+\ln\frac{1}{\delta}\Bigr)\Bigl(\frac{Q^2}{\delta\eta}+2Qz\Bigr)\Bigr).
```

So let the scheme have level $\lambda$ and constant $\alpha$, with $|\mathcal{M}|\ge 2^{2\lambda}$ as before. Take $\delta=\alpha/(8t)$, which needs $q_s\ge 8tQ_0/\alpha$, and suppose that $\log(Qz)\le\lambda/8$ and $\log t=o(\lambda)$. Then $v\ge t$, and

```math
\frac{v}{t}\log\frac{e^2Qt^2}{v}\ge\lambda-\log(Qzt^2\log(2t))-O(1),
```

where the left side becomes $Q\log(e^2v/Q)$ if $v>tQ$. A verifier as in (b) also needs $\ell=\Omega(t\lambda^2/\log(Qv))$.

*Proof.* Draw a run $i\le N$ and the honest member $u$ uniformly. The prefix is everything before run $i$, and the device is the dealer together with $u$. Write $Y_u$ for its hidden cells. At most $Q_0$ runs are the first to check some cell of the dealer's, so run $i$ checks no hidden cell of $D_0$, except with probability $\delta$. Outside $D_0$, the sets $Y_u$ are disjoint.

(a) Since also $|Y_u|\le Q$, some $u$ has $`|V\cap Y_u|<r`$, and if we drew it, the forger of Theorem 5 applies. For the closed form, suppose that $Nz+T_2\le\delta 2^{\lambda}$. Then $N,K\le\delta 2^{\lambda}$, so $NK\le\delta|\mathcal{M}|$, and the forger's success of at least $2\delta$ contradicts the level. Hence $Nz+T_2>\delta 2^{\lambda}$, and we bound $T_2$ as in Theorem 5.

(b) In the prefix, let $c^u$ be the views of the host and members $1,\ldots,u-1$, and $G^u$ the cells that $u$ read. An $r$-tuple of cells is *light* for $u$ if it lies in $G^u$ with probability at most $\eta^r$, given $c^u$. At most $(Q/\eta)^r$ tuples are not light. Fixing $m$, $\sigma$ and positions in $V$ fixes a tuple for each member. The $c^u$ are nested and $c^{u+1}$ determines $G^u$, so the members' probabilities multiply. Hence the probability that every $V\cap Y_u$ holds a light tuple is at most $2^{\ell+1}(v\eta)^{tr}\le\delta$. Take a $u$ for which it holds none.

We compare two processes again. A step of $\mathbb{P}$ closes at $\tau=\min(\delta\eta/Q,1/(2z))$, and takes as its hint the cell of $W$ at a uniform one of $Q$ positions. Such a hint says only that the cell lies in $G$. A step of $`\mathbb{P}^{*}`$ takes instead the first cell of $V$ in $G\setminus L$, while there is one. After $j$ steps, $`\mathbb{P}^{*}\le Q^j\mathbb{P}`$ path by path. At a closed view, the hint of $\mathbb{P}$ is a given cell outside $L$ with probability at most $\tau/Q$. So $`\mathbb{P}^{*}`$ outputs any fixed $r$-tuple with probability at most $\tau^r$. For our $u$ its tuple is not light, and $c^u$ is part of the forger's view, so it lasts $r$ steps with probability at most $(Q\tau/\eta)^r\le\delta$. If it stops after $`j<r`$ steps, argue as in Theorem 5, with the ratio $Q^j$ for $B_Q$. For the bound on $\ell$, take $r=\lfloor\lambda/(4\log(Qv))\rfloor$ and $v\eta=2^{-\lambda/4}$. ∎

Here $Q=O(Q_0zt)$ and $t\le v\le z$, so for $Q_0zt=2^{o(\lambda)}$ both cases give the main theorem's $v=\Omega(t\lambda/\log(2Q_0zt))$. [A script](../../code/keys/unlinkable-signing-rates/quorum.py) compares these forms with the exact count of (a).

At practical sizes Theorem 15 is weak. Take $\lambda=128$, $\alpha=1$, $t=2$, $Q_0=2^{20}$, $q=2^{17}$ and $z=2^{19}$. Then $N=2^{24}$ and $Qz\approx 2^{60}$, so the condition $\log(Qz)\le\lambda/8$ fails, and would need $\lambda>480$. The forger of (a) [makes](../../code/keys/unlinkable-signing-rates/practical.py) about $2^{109}$ queries at $v=5$ and $2^{150}$ at $v=6$, so it forces only $v\ge 6$.

### Hashing inside secure computation

A cell that is read inside secure computation is hidden from all the members at once, so it counts against every choice of the honest one. Give the members an ideal *box* that queries $f$ at secret-shared inputs, at most $g$ times per session. The box and the verifier must then supply the $\lambda$ bits between them.

**Theorem 16 (queries inside secure computation).** Let $\alpha=1$, and let the scheme have level $\lambda$ in either game of Theorem 14. Let $Q_0\le zN$ and $`N\le N_{\mathrm{max}}`$. Without state, for $N=n_02^J$ with any $n_0,J\ge 1$, and $q'=\max(q,v/t)$,

```math
\Bigl(2g+\frac{Q_0}{n_0}\Bigr)\frac{\log(eJ)}{J}+\frac{v}{t}\cdot\frac{\log^2(16q'Jt/v)}{2J}\ge\lambda'.
```

So in the main range, $`v\le(1-\delta)tv^{*}`$ forces $g\ge(\delta/2-o(1))\lambda\Lambda/\log\Lambda$. With state, $g+Q_0/N+v_2\log(eq/v_2)\ge\lambda'$, where $v_2=\min(v/t,q)$.

*Proof.* Split the hidden cells into two classes: those that the dealer read, or the box read in the first session to read them, and those that the honest member alone read first. The classes enter only the description, so typed cells still give conditions (i) and (ii) of Theorem 13(b). Describe the member's by Lemma 12 for that class, with $s=v/t$, $q'$ for $q$ and no setup, so that every $n_0$ is allowed. As in Theorem 14, a cell of $V$ is in the class with probability at most $1/t$. This gives the second term.

For the others, fix $f$ and the dealing. Let a session read a given cell outside $D_0$ in $\mathsf{Ver}$ with probability $a'$, and in the box but not in $\mathsf{Ver}$ with probability $a$. After $i$ sessions, it is a hidden cell of the box with probability at most $(1-a')^i-(1-a-a')^i$, and the next session reveals it with probability $a'$. That session has weight $1/(Jn_j)\le 2/(Ji)$ in the cost, and

```math
\sum_{i\ge 1}\frac{(1-a')^i-(1-a-a')^i}{i}=\ln\Bigl(1+\frac{a}{a'}\Bigr)\le\frac{a}{a'}.
```

The probabilities $a$ sum to at most $g$, and each of the dealer's cells is revealed only once. So with $g'=2g+Q_0/n_0$, a session reveals on average at most $g'/J$ such cells, of rank at most $g'n_j$. Odds of $1/J$ describe them at cost $(g'/J)\ln(eJ)$. Apply Theorem 13, and in the main range take $n_0=Q_0$ and $J=\lfloor\Lambda\rfloor$. With state, take all $N$ runs as one block, with odds 1 for these cells and $v_2/q$ for the member's. ∎

[Kondi and Kumar](https://eprint.iacr.org/2026/2194) ask of such a box, "how many times would a threshold signing protocol need to invoke such an oracle?" Theorem 16 bears on their question without settling it. It needs a verifier with few queries, since $t$ separate trees have $g=0$.

At the other end, one tree can run wholly inside the box. Take the stateless tree in Proposition B′(ii) of [the supplement on few signatures](../signing/signature-redraw-floors-anytime.md), whose root takes $Q_0=O(\lambda)$ queries. It has $\log q_s+O(\sqrt{\lambda})=\Lambda+O(\sqrt{\lambda})$ levels at $O(\lambda)$ queries each, and its leaf keys take $O(\lambda^{3/2})$. So $g$ and $v$ are $O(\lambda(\Lambda+\sqrt{\lambda}))$. For $\Lambda\ge\sqrt{\lambda}$ this meets our bound up to $\log\Lambda$, and it has $`v\le tv^{*}/2`$ once $t\gg\log^2q$. The stateful scheme sketched in Section 9 of [the page on redraws](../signing/signature-redraw-floors.md) would have $g=O(\lambda)$.

## 8. The length of a reply

A host can cache what the device has told it, and can prove things on its behalf, so a reply might be much shorter than a signature. For a stateless device built from chains and trees, we show that asymptotically it still needs $`v^{*}`$ hash-sized blocks.

The forger resets the host to one prefix, in which the device made $Q_0$ queries, so that $H_0=(W,c_0)$. A run is a tail on a uniform $m$. In it the device makes at most $q$ queries and sends at most $\ell$ bits, in any number of rounds, with framing and timing counted. The host, but never the device, may prove a relation after the reply. We count that relation and $\mathsf{Ver}$ as part of the host, and the forger sees all of the host's cells.

Think of a hash chain made after the prefix. The first input that the host hashes is new to it, and must come from the reply. Every later input is a value that it has just computed. Our class captures this all-or-nothing behavior.

In a *tagged scheme*, the device is a function of a seed and the requests. Each cell carries a tag, such as its position in a tree. The tag fixes $\mu_x$, and may contain $m$ and requests.

- **(T1)** The device's tags are partially ordered. Each has one *honest* cell, a fixed function of the seed and the values at lower tags. The device reads only honest cells. Before it reads one, it has read those of all lower tags, in the prefix or in the same run. At the device's tags, the host reads only honest cells that the device has already read, in the prefix or in this run.
- **(T2)** The host's view determines which tags the device reads, and $c_0$ determines which it read in the prefix.
- **(T3)** List the honest cells that the host reads in a run, those of $D_0$ first, in any order that extends the order of tags. The *surprise* of a cell $x\notin D_0$ is $-\log$ of the probability that $x$ is its tag's honest cell, given $c_0$ and the cells and values listed before it. In every such order, every surprise is either 0 or at least $\kappa$.

Chains, trees, seed trees and $`\mathbb{F}_{2^{\kappa}}`$-linear labels over $\kappa$-bit blocks are in the class when their cells name their positions, as the addresses of SPHINCS+ do, even with adaptive hosts. Schemes with short inputs, or whose hosts search for a cell, are not.

**Theorem 17 (replies).** Let a tagged scheme have completeness at least $\frac{5}{8}$ and level $\lambda$ in the plain game.

(a) $\mathcal{F}(s,q)$ holds for $s=\max(1,\min(q,(\ell+4)/\kappa))$. In the main range,

```math
\ell\ge(2-o(1))\frac{\kappa\lambda\log(q_s/Q_0)}{\log^2q}.
```

(b) Let the scheme be a quorum as in Theorem 14, tagged when all its parties are read as the device and $\mathsf{Ver}$ as the host, with the public data of the setup as $c_0$ and $\ell=|\sigma|$. Then $\mathcal{F}(s',\max(q,s'))$ holds for $s'=\max(1,\min(z,(\ell+4)/(\kappa t)))$, where $q$ counts one member's queries.

*Proof.* We first show that the reply pays for the sum $S$ of a run's surprises. By (T1), the values of honest cells are independent draws, indexed by tags. So a value outside $D_0$ is independent of $c_0$, of its cell and of all that is listed before it. A host transcript whose part in $D_0$ is $\zeta_0$ therefore has its cells and values with probability

```math
\Pr[\zeta_0\mid c_0]\cdot 2^{-S}\cdot\mu(\text{values outside }D_0),
```

which also shows that $S$ does not depend on the order. By (T2), $c_0$ and the tags fix which part of a transcript is $\zeta_0$. Now fix $m$, the randomness and the reply. Run the host on a draw of $H_0$ given $c_0$, stopping if it queries a wrong cell at a tag of the prefix, and on new values elsewhere. Transcripts then get these probabilities without the factor $2^{-S}$, and they sum to at most 1. Summing over replies gives $\mathbb{E}2^S\le 2^{\ell+1}$. Call a run good if it is accepted and $S\le\ell+4$. By Markov's inequality, $\alpha\ge\frac{1}{2}$.

(a) Rank cells by their first run, and then by a fixed extension of the order of tags. By (T1) a cell is first read no earlier than those below it, so (T3) covers this order. Call a cell a *root* if its surprise in this order is positive, and let $\tilde{V}$ hold the roots and the host's cells in $D_0$. Let run $j$ be the first to read a cell $x$ of the extra run $\rho$. Wherever $\rho$ is placed after $j$, the same cells are listed before $x$, so whether $x$ is a root does not depend on the place. A good run placed after all $N$ has at most $s$ roots, so Lemma 12 applies.

By (T2) the forger can tell goodness, ranks and roots, which is condition (i) of Theorem 13(b). For (ii), it keeps querying any cell at a tag of $`D_{i-1}`$ that is certain to be honest, given its view. In the order of ranks, a fresh run lists its cells in $`D_{i-1}`$ before its new ones. Each is in $\tilde{V}$, and so seen or revealed, or else has surprise 0 given those before it. By induction along the order, the forger reaches them all.

(b) Surprises, roots and good runs do not depend on which member is honest, since $c_0$ does not. As in Theorem 14, a root outside $D_0$ is ever hidden only if the honest member alone read it first, which has probability at most $1/t$. So Lemma 12 applies with $s'$. The forger sees all that $\mathsf{Ver}$ sees, and knows which tags its own parties read, so (i) and (ii) hold as in (a). ∎

A cache therefore subtracts only $\log Q_0$ from $\log q_s$. The following scheme, given in outline only, comes within a factor of 2 when $\kappa\approx\lambda$. With arity $a$ and chain length $y$, the chain tree of Proposition 23(i) in [the page on redraws](../signing/signature-redraw-floors.md) has $\ell=(1+o(1))\lambda^2\log q_s/(\log a\log y)$. Choosing $ay=q/\lambda^{O(1)}$ and $a\approx y$ lets the device rebuild its path in $q$ queries. We have the host cache the signatures in the top levels of the tree, as many as $Q_0$ queries produce. The remaining levels carry $\Lambda+O(\log q)$ bits of index, and the bottom key contributes $O(\lambda^2)$ bits. When $\log\lambda=o(\log q)$ and $\log^2q\ll\min(\lambda,\Lambda)$, the total is $\ell=(4+o(1))\lambda^2\Lambda/\log^2q$.

At practical sizes the bound is weak. Take $\lambda=128$, $q=2^{17}$, $z=2^{18}$, $Q_0=2^{20}$ and $q_s=2^{64}$, which is outside the main range. We [compute](../../code/keys/unlinkable-signing-rates/figures.py) that $\mathcal{F}$ gives only $s>16$. That is about 256 bytes at $\kappa=128$, against 17 kB for a whole SLH-DSA-128f signature.

## 9. Ways out, and open problems

The ideas below, given without proofs, are for schemes that rely on ideal primitives and yet escape the limit that Theorems 6(a) and 8 place on unlinkable uses. There are many ways for a protocol with proofs and a ledger to fall outside their model, and this list makes no claim to be complete.

- **The device proves.** The statement is $f(y,f(sk))$ for a random $y$, and the device proves that it knows $sk$. It can make the proof in the reply, or make it earlier and reveal it in the reply.
- **The signature is hidden.** The host proves after the reply that it holds an ordinary signature, or the verifier is a garbled circuit whose queries no observer sees.
- **Accounts share a key,** so that their hidden cells are the same.
- **The primitive derives unlinkable keys itself.** With anonymous, key-binding identity-based encryption, the statement is a ciphertext and the reply is the identity key that opens it.
- **Ring keys are chained.** Each one-time ring signature also signs its author's key for the next ring, as [Scafuro and Zhang](https://eprint.iacr.org/2021/1054) suggest in their Section 1.1. The ring is then no longer fixed.
- **Other devices supply decoys.** In each time slot, every device of a ring certifies the masked hash of a fresh one-time key. The plan commits to the owner's mask, and for each other member makes a commitment that opens to anything. So the owner's one-time key can be shown to fit every member's reply.

That last scheme has the verifier check the certificate of every member, so the verifier reads the hidden cells of all of them. When the trees have depth $D$, one certificate needs about $Dr$ queries, and the $r$ of them at the root's key are hidden cells of the prefix. For $U$ members this comes to $v\approx UDr$, which matches the limit of Theorem 6(d) except for the factor $D$. In [a toy version](../../code/keys/unlinkable-signing-rates/slot_ring.py) with two accounts, pairs from different slots share the same number of cells whether they are same pairs or cross pairs.

Several questions remain.

- Can the factor $\log(Qv)$ between Theorem 6 and the pool of keys be closed? Can the factor 2 between our bounds and the trees of Sections 7 and 8?
- For rings and the richer oracles of Section 5, is there a bound with $r>1$, or one that counts bits?
- What can be said of groups in which the manager generates every key? The argument sketched in Section 5 requires non-frameability.
- How long must a reply be outside tagged schemes, and a quorum's signature for a general adaptive verifier? Against members who lie, do the late-game lengths in Corollaries 17 and 21 of [the page on redraws](../signing/signature-redraw-floors.md) multiply by $t$?
- Is the factor $\log J$ in Theorem 16 needed?

## 10. Prior work

Theorems 5 and 9 have relatives in [Barak and Mahmoody's](https://eprint.iacr.org/2008/033) bound for one-time signatures, which treats verifiers with few queries in its Section 6.4 and extends to ideal ciphers.

**Threshold signatures.** [Doerner, Kondi and Rosenbloom](https://eprint.iacr.org/2023/1381) show that distributing a proof that is straight-line extractable in the random-oracle model, with the oracle as a black box and all but one party corrupt, makes the verifier's queries grow linearly with the number of parties, even for relations outside the oracle. [Kondi and Kumar](https://eprint.iacr.org/2026/2194) build on this to rule out black-box key generation without a dealer for extractable signatures, beyond some number of signers. Both treat efficient attackers, and are incomparable with Section 7. Doerner et al. also show by a construction that their barrier does not extend in general to a constant fraction of corrupt parties.

[Kelsey, Lang and Lucks](https://eprint.iacr.org/2022/241) and [Boneh et al.](https://eprint.iacr.org/2026/2142), in PRAWNS, keep an ordinary hash-based verifier by having the dealer make all the one-time keys, which our $q_s\gg tQ_0$ excludes. In their Section 3.4, Boneh et al. also make later trees by secure computation, as our box could. [Carozza and Couteau](https://eprint.iacr.org/2024/1897) and [Feneuil, Rivain, Vergnaud and Warmé-Janville](https://eprint.iacr.org/2026/1125) distribute proofs about a one-way function, which lie outside our model.

**Derived keys and groups.** [Mizuno and Emura](https://eprint.iacr.org/2026/922) build public-key encryption from signatures with publicly derived, unlinkable keys. Theorem 10(a) limits a black-box converse in the same way, if the observer sees signatures under the challenge key and payers count as forgers. [Yehia, AlTawy and Gulliver](https://eprint.iacr.org/2021/1497), [Fadavi, Karati, Erfanian and Safavi-Naini](https://eprint.iacr.org/2024/1942) and [Fadavi, Azimi, Karati and Jaques](https://eprint.iacr.org/2025/760) build group signatures from symmetric primitives, with members who return to the manager for more keys or certificates.

**Other separations.** The learning step of Section 3 goes back to the attack on key agreement by [Impagliazzo and Rudich](https://doi.org/10.1145/73007.73012), whose query count Barak and Mahmoody improve. Ideal proofs about relations that query the oracle follow the augmented black-box model of [Brakerski, Katz, Segev and Yerukhimovich](https://doi.org/10.1007/978-3-642-19571-6_34). Close to our theme, [Katz, Schröder and Yerukhimovich](https://doi.org/10.1007/978-3-642-19571-6_37) rule out black-box constructions of blind signatures from one-way permutations. [Boneh, Papakonstantinou, Rackoff, Vahlis and Waters](https://doi.org/10.1109/focs.2008.67) separate identity-based encryption, which one of the ways out in Section 9 uses, from trapdoor permutations. Black-box barriers are also known for oblivious PRFs ([Barnum et al.](https://eprint.iacr.org/2025/1947)), round-optimal pairing-free blind signatures ([Dietz, Kastner and Tessaro](https://eprint.iacr.org/2026/090)) and verifiable random functions ([Fiore and Schröder](https://eprint.iacr.org/2010/648)).

**One signer.** [The lower bounds under ordinary unforgeability](../signing/plain-signature-floors.md) address a single stateless signer in the plain game. For cells that show their age, Corollary 9′ of that page yields a bound similar to Theorem 14's, though with a smaller constant. For arbitrary cells, part (b) of that page's main theorem provides such a bound up to an absolute constant.

[The scripts](../../code/keys/unlinkable-signing-rates/) compute this page's figures, evaluate its constants, and try steps of the proofs on small cases.
