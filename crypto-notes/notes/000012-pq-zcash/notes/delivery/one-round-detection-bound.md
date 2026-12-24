# With an ideal KEM, private one-round detection costs most of a ciphertext per entry

A wallet can find its payments by downloading every encrypted entry on the chain and trying to decrypt each one ([Chapter 9](../../09-delivery.md)). It would rather have a server do the search and send one short response, without learning which entries are the wallet's. [Liu and Tromer](https://eprint.iacr.org/2021/1256) achieve that with homomorphic encryption. Could a KEM and a hash be enough?

We prove a lower bound for the case where both are ideal black boxes and all algorithms are classical. Our KEM has sparse ciphertexts, at least three times as long as the randomness that makes them. Suppose that the wallet has only its key and the response, that it seldom errs, and that the server learns nothing about who was paid, even with the wallet's address and unlimited computation between its queries. Then, for each entry of a long list, the server must send about the length of a KEM ciphertext, less the length of the KEM's randomness and the logarithm of the wallet's query count (Theorem 4).

For example, give the ideal KEM 1,088-byte ciphertexts made from 32 random bytes, as in ML-KEM-768, and allow the wallet $2^{32}$ queries. The bound is then about 1,052 bytes per entry, against 1,120 for a server that forwards everything. Only the lengths are borrowed: the theorem gives no bound for ML-KEM or any other real KEM.

## The idea

In the simplest scheme, an entry is a ciphertext together with the key that it encapsulates. The wallet recognizes its own entries by decapsulating and comparing.

A curious server would like to run that test itself. It has no secret key, so it invents one and pretends that it matches the wallet's public key. It runs the wallet's program, and makes up a random answer whenever the program decapsulates. For someone else's entry this is a fine imitation, since the real wallet would get an unrelated random value too. It goes wrong only when the program decapsulates a ciphertext that a sender really made for this wallet. Call that a *hit*.

With more care, any scheme can be imitated in this way. If the imitation could recognize a payment without a hit, the server would learn who was paid. So privacy forces a hit on the wallet's entry. The server cannot tell whether the other entries are the wallet's too, so that hit still happens when they all are. A single response then leads the program to name a sender's ciphertext for nearly every entry.

But the program's only link to the senders is the response, and valid ciphertexts are scattered thinly among all strings. If an $l_c$-bit ciphertext is made from $l$ random bits, a guess is valid with probability at most $2^{l-l_c}$, and $Q$ guesses do at most $Q$ times better. So the response has to supply about $l_c-l-\log_2 Q$ bits for each hit.

## 1. The model

**The KEM.** Fix a length $l$, and take three independent, uniformly random functions. The function $g$ maps an $l$-bit secret key to a $3l$-bit public key. The function $e$ maps a public key and $l$ random bits to a ciphertext of $l_c\ge 3l$ bits, and $f$ maps a public key and a ciphertext to an $l$-bit shared key. Algorithms can query a random oracle $H$ and the three operations

```math
\mathrm{gen}(s)=g(s),\qquad \mathrm{enc}(p;\rho)=(c,f(p,c))\ \text{ with } c=e(p,\rho),\qquad \mathrm{dec}(s,c)=f(g(s),c).
```

A *point* is an input of $g$, $e$, $f$ or $H$, and a query *touches* the one or two points that it evaluates. Adversaries are limited in queries but not in time. Probabilities are over the oracles as well as the algorithms' randomness.

**Detection.** A key generator draws $(PK,SK,DK)\gets G$, where $DK$ is a detection key for the server. A sender posts an entry $C\gets E(PK)$ to a public board, without reading the board. Each of $G$ and $E$ touches at most $q$ points. Entries not for $PK$ are *foreign*, and each goes to a fresh key from an independent run of $G$.

The server holds $PK$ and $DK$, and with $q_S$ queries it maps a board $C_1,\dots,C_N$ to a response $d$ of $\beta$ bits. The wallet maps $(SK,d)$ to a set $I$ of indices. It makes at most $Q\ge 1$ queries, all distinct, whatever answers it gets, and it has no state, setup or hint. The foreign generators, senders, server and wallet together touch at most $T=2(Nq+q_S+Q)$ points.

We need correctness only for a wallet that is paid at most once. For each $i$, if $C_i$ alone is for $PK$, then $i\in I$ except with probability $\delta$. If no entry is for $PK$, then $i\notin I$ except with probability $\phi$.

Privacy asks that the server cannot tell an entry for $PK$ from an entry for a fresh key $PK_1$. Theorem 4 states this in the manner of Liu and Tromer's one-challenge game, with an advantage that is a difference of two probabilities. Their adversary runs in polynomial time. It also gets the detection key for $PK_1$, and on that point our game asks less of a scheme. They allow shared public parameters, while our $G$ takes no input.

**Inventing a key.** In a general scheme, $G$ may touch points that the senders or the server also touch, and a carelessly invented key would disagree with them there. So we first ask every query that $G$ is likely to have made, as [Barak and Mahmoody](https://eprint.iacr.org/2008/032) do in their quadratic bound for key agreement from a random oracle.

Let $V$ be the view of $G$, meaning its randomness and the points that it touched, with their values. Let $P=(PK,DK)$. A *learner* keeps a set $W$ of points with their values, which it may start from any queries that it makes on input $P$. A point is *open* if the learner can reach it at will: these are the points of $g$, $e$ and $H$, and the $f$-points $(g(s),c)$ with $s\in W$. While some open point outside $W$ lies in $V$ with probability at least $\eta$ given $(P,W)$, the learner takes a step, querying that point and adding it to $W$. An $e$-point always brings its $f$-point with it, in $W$ as in any view.

The learner then draws a view $V'$, with secret key $SK'$, from the distribution of $V$ given $(P,W)$. Let $R$ be a uniformly random table of values for all points. We write $\Omega=(V,W,R)$ and $\Omega'=(V',W,R)$ for the oracles that answer from the first listed part that holds the point. Think of $\Omega$ as the real world, and of $\Omega'$ as a world in which the invented key is the true one.

The real oracle is no help in decapsulating under an invented secret. We call a query $\mathrm{dec}(s,c)$ *blind* if $s\in V'\setminus W$ and its $f$-point under $\Omega'$ is not in $V'$, $W$ or the caller's run so far.

**Rare events.** We write $\nu$ for the total probability of three kinds of coincidence, in runs that touch at most $T$ points. The making of $W$ does not count toward these points, since all our oracles agree on $W$.

- The function $g$ is not injective. This has probability at most $2^{-l}$ in each of $\Omega$ and $\Omega'$.
- A query names a value that $g$ or $e(p,\cdot)$ takes at a point that is still uniform for the run. This has probability at most $2^{-2l}$ for each string named.
- A fresh value of $g$ or $e$ equals a string of $V$, of $V'$ or of an earlier query. This has probability at most $2^{-3l}$ for each of $O(T^2)$ pairs.

The sum is $\nu=O(2^{-l}+T2^{-2l}+T^22^{-3l})$, which Theorem 4 loosens to $O(T^22^{-l})$.

**Lemma 1 (the learner).** (a) The expected number of steps is at most $q/\eta$. (b) Both $(V,W,\Omega)$ and $(V',W,\Omega')$ have the true joint distribution of the view, the learner's set and the oracles. (c) Let a run on $(W,R)$ or on $\Omega'$ take its input from $(P,W,V')$ and touch at most $T$ points. Blind queries on $\Omega'$ aside, it reads $R$ at a point of $V$ with probability at most $T\eta+\nu$.

*Proof.* (a) Each step finds a new point of $V$ with probability at least $\eta$, and there are at most $q$ of them.

(b) Values at different points are independent, so given $(V,W)$ all other values are uniform, and $(V',W)$ is distributed as $(V,W)$. Here it matters that the KEM rejects implicitly: $\mathrm{dec}$ returns a value of $f$ whether or not the ciphertext is valid, and so says nothing about $e$.

(c) The run is independent of $V$ given $(P,W)$, and the learner has stopped. So each open point that the run reads from $R$ lies in $V$ with probability below $\eta$. Any other point is an $f$-point $(p,c)$, reached by $\mathrm{enc}$ or $\mathrm{dec}$ through an $e$-point or $g$-point that was itself read from $R$. Then $c$ or $p$ is a value of $R$, and only rarely equals a string of $V$. ∎

## 2. Two tools

The first tool is the imitation of the wallet. A simulator $A$ is given $PK$, $DK$, the board and a parameter $`0<\varepsilon<1`$. It runs the learner with $\eta=\varepsilon/T$, giving up after $qT/\varepsilon^2$ steps, and draws $V'$. It then runs the server to get $d$, and the wallet on $(SK',d)$. These two count as one caller.

The simulator answers a blind query with a fresh random value. It answers any other query from $V'$, $W$ and the caller's run where these hold its points, and by a real query otherwise. In answering $\mathrm{enc}$, it ignores the values that it gave to blind queries. A *hit* is a blind query whose $f$-point was touched by a sender or a foreign generator.

**Lemma 2 (public simulation).** Fix which entries are for $PK$. The simulator makes $O(T^2/\varepsilon^2)$ queries besides those that start $W$. Its fresh values can be coupled with $R$ so that, except with probability $3\varepsilon+O(\nu)$, all of the following hold.

- (i) The foreign generators, the senders and the server run alike on $\Omega$ and $\Omega'$, and every query of the wallet other than a hit gets its value under $\Omega'$. So $A$ follows the wallet on $(SK',d)$ over $\Omega'$, with fresh values at the hits. Until the first hit, this experiment has the true distribution.
- (ii) Each hit names a ciphertext that $\mathrm{enc}$ made at an $e$-point outside $V'$ and $W$, which the caller has not yet touched. Different hits have different $e$-points.
- (iii) No hit is at a point of a foreign generator or of a foreign entry's sender.

*Proof.* (i) Take $\Omega$ as the real oracle. Apart from rare events, three things can go wrong, each with probability at most $\varepsilon$. First, $A$ may give up, which Lemma 1(a) and Markov's inequality bound. Second, the foreign generators, senders and server, run on $(W,R)$, may touch $V'\setminus W$. This is Lemma 1(c) with $V$ and $V'$ swapped. Third, run those parties on $\Omega'$, and then the wallet on $\Omega'$ with fresh values for its blind queries. This run may read $R$ at a point of $V$, but it is independent of $V$ given $(P,W)$, so the proof of Lemma 1(c) applies.

Otherwise the parties' run on $(W,R)$ avoids $V'\setminus W$, so it is also their run on $\Omega'$. That run reads $R$ at no point of $V$, so it avoids $V\setminus W$ too, and it is also their run on $\Omega$. So the board and $d$ are the same under $\Omega$ and $\Omega'$, and real queries return the values of $\Omega'$. That leaves the blind queries that are not hits. No run has read $R$ at the $f$-point of such a query, so $R$ is uniform there and can supply the fresh value. The point is only rarely met again. To meet it by $\mathrm{dec}$ takes a second preimage under $g$, since the wallet's queries are distinct. To meet it by $\mathrm{enc}$ means that the blind query named a value of $e(p,\cdot)$ at a point where $R$ was unread. The experiment has the true distribution by Lemma 1(b).

(ii) Let $\mathrm{dec}(s,c)$ be a hit at $(p,c)$. The party that touched this $f$-point did not touch $s$, and $g$ is injective, so it got there by $\mathrm{enc}$. If its $e$-point were in $V'$, $W$ or the caller's run, the $f$-point would be too, and the query would not be blind. Different blind queries have different $f$-points, and an $e$-point determines its $f$-point.

(iii) A foreign generator and its sender together form a run on $\Omega'$ with no input. To touch the $f$-point of a blind query, this run must name $g(s)$ without touching $s$, which is rare. ∎

We will count one hit for each sender, so we need different senders to touch different points. The second tool arranges that, by putting their popular points into $W$ in advance.

**Lemma 3 (senders seldom meet).** (a) Let each of $M+1$ independent runs produce a fixed item $z$ with the same probability $\pi$. The probability that a given run produces $z$ and no other does is $\pi(1-\pi)^M\le 1/(M+1)$. (b) Fix the oracles and $PK$, and let $W$ hold the points of $M$ independent runs of $E(PK)$. Among $N$ further such runs, the probability that some two share a point outside $W$ is at most $N^2q/(M+1)$.

*Proof.* (a) These $M+1$ events, one for each run, are disjoint and equally likely. (b) For each pair, fix one run and one of its at most $q$ points $z$, and apply (a) to the other run and the $M$ runs in $W$. ∎

## 3. The bound

The scheme to beat is the simplest one, with a server that forwards the board. It has $SK=s$, $PK=g(s)$, no detection key, and entries $\mathrm{enc}(PK;\rho)=(c,\kappa)$. The wallet keeps $i$ if $\mathrm{dec}(s,c_i)=\kappa_i$. Then $\delta=0$, $\phi=O(2^{-l})$, $Q=N$ and $\beta=N(l_c+l)$. Forwarding only $n$ bits of each $\kappa_i$ gives $\phi=2^{-n}+O(2^{-l})$ and $\beta=N(l_c+n)$. In our opening example, $n=16$ makes that 1,090 bytes per entry, 38 above the bound.

This server learns nothing, up to an advantage of $O(2^{-l})$ per query. An entry looks uniform, even given the public keys, until someone queries a preimage of a key under $g$ or of $c$ under $e$. ([Xagawa](https://eprint.iacr.org/2021/1323) uses such pseudorandomness to prove real KEMs anonymous.) The theorem limits what any other private scheme can save.

**Theorem 4 (length of the response).** Let $\Delta=l_c-l-\log_2 Q>0$ and $`0<\varepsilon<1`$. Suppose that an adversary who is given $PK$, $DK$ and a fresh public key $PK_1$, and who makes $O(T^2/\varepsilon^2)$ queries, can tell $E(PK)$ from $E(PK_1)$ with advantage at most $\alpha$. Then

```math
\beta\ge N\big(1-\delta-\phi-N\alpha-O(\varepsilon+T^22^{-l})\big)\Delta-l.
```

*Proof.* Run the simulator $A$, starting $W$ from the points of $\lceil N^2q/\varepsilon\rceil$ runs of $E(PK)$. These take $O(T^2/\varepsilon)$ queries. By Lemma 3(b), no two senders to $PK$ share a point outside $W$, except with probability $\varepsilon$. From here on we omit terms $O(\varepsilon+\nu)$ from probabilities, and $N$ times as much from expectations. Let $h_i$ be the event that there is a hit at a point of sender $i$.

*A lone payment causes a hit.* An adversary puts the entry that it wants to classify at position $i$, among foreign entries. It runs $A$ and accepts if $i\in I$. By Lemma 2(i) and (iii), it accepts an entry for $PK$ with probability at least $1-\delta-\Pr[h_i]$, and an entry for $PK_1$ with probability at most $\phi$. So when $C_i$ alone is for $PK$, we have $\Pr[h_i]\ge 1-\delta-\phi-\alpha$.

*Many payments cause many hits.* An adversary who runs both sender $i$ and $A$ can see whether $h_i$ happens. So readdressing one of the other entries to $PK$ changes $\Pr[h_i]$ by at most $\alpha$. Readdress all $N-1$ of them, and let $X\le N$ count the $i$ for which $h_i$ happens. Then

```math
\mathbb{E}[X]\ge N(1-\delta-\phi-N\alpha).
```

A hit's $f$-point lies outside $W$, so it belongs to only one sender, and there are at least $X$ hits.

*Many hits need a long response.* For any string $d$ and set $J$ of query numbers, let $B(d,J)$ be the wallet's run on $(SK',d)$ over $\Omega'$, with fresh values for the queries in $J$. Suppose that $X\ge t$, and let $J$ number the first $t$ hits. By Lemma 2(i), the simulated wallet agrees with $B(d,J)$ up to its $t$-th hit. By Lemma 2(ii), the $k$-th hit names a ciphertext $c_k=e(p_k,\rho_k)$, where the query itself determines $p_k$. The points $(p_k,\rho_k)$ are distinct and lie outside $V'$ and $W$, and $B$ has not touched any of them before its hit.

Now fix $d$, $J$ and $\rho_1,\dots,\rho_t$ in advance, and reveal the value of $R$ at $(p_k,\rho_k)$ only when $B$ names $c_k$. All $t$ values match with probability at most $2^{-tl_c}$. A union bound over the choices, with $\binom{Q}{t}\le Q^t$, gives

```math
\Pr[X\ge t]\le 2^{\beta}\binom{Q}{t}2^{t(l-l_c)}\le 2^{\beta-t\Delta}.
```

At $t=\lceil(\beta+l)/\Delta\rceil$ this is at most $2^{-l}$, so $`\mathbb{E}[X]\le t-1+N2^{-l}<(\beta+l)/\Delta+N2^{-l}`$. The two bounds on $\mathbb{E}[X]$ give the theorem. ∎

## 4. Ways around the bound, and related work

A scheme might escape the bound with a homomorphic KEM, or a dense one, in which every string is a valid ciphertext. It might also use a computational assumption besides the oracles, two servers, or interaction. Three weaker forms of privacy do escape it.

*The server is not given $PK$.* A short hash of the address and the payment then serves as a tag, as in the first route for a stateless wallet in [Chapter 9](../../09-delivery.md#the-download). Whoever holds the address sees every payment to it.

*The adversary makes few queries.* The adversaries in the proof make $O(qT/\varepsilon^2+N^2q^2/\varepsilon)$ queries, so privacy against that many is enough for the bound. For a fixed $N$ the count has to grow as $q^2$, because of Merkle's puzzles. Let $PK$ list the hashes of about $q$ secret points from a domain of size about $q^2$. A sender finds one such $x$ by trying random points, and posts $l$ random bits $r$ with $\log_2q+16$ bits of $H(x,r)$. The wallet tries each of its points. These entries are short, and $m$ queries give an advantage of only about $m/q^2$.

*The server learns much.* It can then send less, as in the fuzzy message detection of [Beck, Len, Miers and Green](https://eprint.iacr.org/2021/089). A form with a fixed rate works in our model. Let $G$ make a second KEM key, with its public half in $PK$ and its secret half as $DK$. Each entry gains a ciphertext for that key and $n$ bits of the shared key that it encapsulates. The server decapsulates, compares, and forwards the entries that pass, with their indices. A foreign entry passes with probability about $2^{-n}$, so $\alpha\approx 1-2^{-n}$, and only about $2^{-n}N$ foreign entries are forwarded.

The hypotheses are averaged over the oracles at a single length $l$. An oracle separation would need a form of the theorem for one fixed oracle and all $l$, which we leave open. We also leave open schemes with more rounds, schemes that make quantum queries, and servers that leak a little: the bound is vacuous once $\alpha\ge 1/N$.

[Gertner, Malkin and Myers](https://eprint.iacr.org/2006/447) use a similar ideal encryption oracle to study chosen-ciphertext security. Private information retrieval (PIR) from a single server has lower bounds in the same spirit as ours. [Haitner, Hoch and Segev](https://eprint.iacr.org/2007/351) prove a linear bound on the server's communication, for a class of black-box constructions from trapdoor permutations. [Dujmovic and Hajiabadi](https://eprint.iacr.org/2024/694) prove one on the number of public-key operations, without preprocessing. [Fisch, Liu, Tromer and Wang](https://eprint.iacr.org/2026/910) build PIR from oblivious message retrieval, which is private detection that also returns the messages, provided that its detection keys are strongly unlinkable. The learner also drives the one-round lower bound for password-protected secret sharing in [note 000009](../../../000009-hash-based-ppss/README.md).
