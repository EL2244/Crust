# A mercurial commitment from run-length hash chains

Can the maker of a one-time key prove that even they can sign only one message with it, while the key looks ordinary to everyone else? Hash chains allow this with no trapdoor. A signature takes 3,520 bytes, and a circuit checks it in 259 hash calls.

The idea is to make the signature first. A Winternitz signature reveals one value on each of several hash chains, and the verifier hashes each value forward to its chain's end ([note 000011](../../../000011-bitcoin-upgrade/11-shrincs.md#a-key-that-must-sign-only-once) has a small example, which numbers the values from the start of the chain). The message decides the numbers of steps, called *digits*, and we fix their sum. Take three chains and the digits $(2,0,1)$. Any other digits with sum 3 are larger somewhere, so signing them takes a preimage of a revealed value.

The maker of an ordinary key knows the earlier values on each chain. But a maker can instead draw the three values from a hash under a different tag, and hash forward from them to get the key. A preimage would now be a collision between the two tags. The maker can show where the values came from inside a zero-knowledge proof, and outside it they look as random as before.

Section 6 of [deferred authorization](../keys/deferred-authorization-debts.md) has a use for such keys. There a proof reads only part of a transaction, and names a one-time key that later signs the whole. A proof that awaits no signature names a dummy key, so that the two cases look alike. If the dummy were an ordinary key, its maker could rewrite the rest of the transaction.

## 1. Binders

A *binder* is what [Dodis](https://eprint.iacr.org/2005/438) calls a plain mercurial commitment, with a public label $P$ added. We call the commitment $lk$ a key, and its *opening* $op$ plays the part of a signature.

From a secret seed $ls$, Soft makes a *soft* key, which Open can open at any message. From a secret seed $sd$ and a message $m$, Hard makes a *hard* key and its opening at $m$. Open and Hard may fail with a small probability, and then output only $\bot$. Ver accepts every opening that they output.

Circuits use two relations on $(P,lk,m)$. An accepting run of Ver yields a witness of Vr. Hard yields a witness of Hd, which is never published. A witness of Hd also yields one of Vr, so a key cannot be hard at two messages either (Dodis calls such a scheme *proper*).

There are three games, and each name also stands for the attacker's advantage. The keys that a game hands out have fresh seeds, and the attacker sees each answer before it makes its next request.

- **Bind.** The attacker chooses $P$ and $lk$, and must give witnesses of Hd at one message and of Vr at another.
- **Hide.** It names $U$ pairs $(P,m)$. For each it gets a key and an opening, or only $\bot$ if the opening fails. The keys are all soft or all hard, and the advantage is the difference between the probabilities that it says "soft" in the two cases.
- **One.** It names $U$ labels and gets a soft key for each. It may ask to have each key opened at one message. For some key and its label, it must give a witness of Vr at another message.

**Lemma 1 (a binder is a one-time signature).** Change One so that the attacker names each message together with its label, and is answered as in Hide. In this form, $\mathsf{One}\le\mathsf{Bind}+\mathsf{Hide}$.

*Proof.* Run the attacker on the answers of Hide, and say "soft" if it gives a witness of Vr for one of the keys at a message other than the one named. This test needs no secret. With soft keys it passes with probability $\mathsf{One}$, so with hard keys it passes with probability at least $\mathsf{One}-\mathsf{Hide}$.

Now make the hard keys ourselves, from seeds that we draw. We then hold a witness of Hd on $(P,lk,m)$ for every key shown. Whenever the test passes, one of these and the attacker's witness on $(P,lk,m')$ win Bind. No key has to be guessed, so there is no factor $U$. ∎

## 2. Run-length chains

A parameter set $(k,v,w,N)$ has $v$ chains of $w$ points each. Checking the chains takes $N$ calls, where $`N+v<2^9`$, and $k$ selects a code for the digits. Write $H_t$ for one hash function from two 32-byte inputs to a 32-byte output, under a tag $t$. Each tag also names the parameter set, so different sets share no tag. Labels, messages and seeds have 32 bytes, and seeds are uniform. The string $\langle i\rangle$ holds the number $i$ in the low bits of 32 bytes. The digest $y$ of a message, with a counter $c$, and the chain step $F$ are given by

```math
f=H_{\mathsf f}(P,m),\qquad y=H_{\mathsf e}(f,\langle c\rangle),\qquad F(x)=H_{\mathsf b}(x,P).
```

A circuit has a fixed shape, while the digits vary. So we lay the chains end to end in one loop, and a bit $b_j$ says whether call $j$ takes a step (0) or *closes* its chain (1). The digits $(2,0,1)$ become the bits 001 1 01. In the simplest code these bits, apart from the last, are the digest itself. The loop needs no chain addresses, and with this code the verifier's loop never counts or range-checks the digits.

**The relation Vr.** Start with a free value $x$ and $acc=0$, and make $N$ calls. A step sets $x:=F(x)$. A close sets $`acc:=H_{\mathsf b}(x,acc)`$ and takes a new free $x$. Require that each $b_j$ is 0 or 1, and that $b_N=1$, $lk=acc$ and $y=\mathrm{Dec}(b)$, with $c$ free. The digit $a_i$ is the number of steps in chain $i$.

**The code Dec.** For $k=0$ we take $N=257$ and emit $`b_1,\dots,b_{256}`$. For $k>0$ we use a Rice code, which suits fewer and longer chains. Each chain but the first emits a 0 for every $2^k$ steps, and at its close a 1 and the $k$ bits of $a_i \bmod 2^k$. The first digit makes up the sum.

The circuit collects the emitted bits in a 256-bit shift register $Z\in K^4$, where $K$ is the binary field of 64-bit words, read as polynomials in $X$. It starts at 0, a bit $\beta$ takes $(z_0,z_1,z_2,z_3)$ to $(Xz_3+\beta,z_0,z_1,z_2)$, and $\mathrm{Dec}(b)$ is its final value. After 256 shifts $Z$ holds exactly those 256 bits, and we read a digest's bits in the same order.

A digest is *valid* if some $v$ digits below $w$ with sum $N-v$ emit exactly its 256 bits. Open, Hard and Ver each search for the least $`c<2^{17}`$ that gives a valid digest, and fail if there is none. So $c$ is not sent, and Ver leaves a signer no choice of it. Ver then runs the loop on the opening's values, and accepts only if there are exactly $v$ of them, each of 32 bytes, and the loop ends with $acc=lk$.

**Soft keys.** Chain $i$ starts at $`H_{\mathsf s}(ls,P\oplus\langle i\rangle)`$, and $lk$ comes from closing all $v$ chains at their ends. The opening is $(x_1,\dots,x_v)$, where $x_i$ lies $w-1-a_i$ steps from the start of chain $i$.

**Hard keys and the relation Hd.** The loop now has $N+v$ calls. The first call, and each call after a close, sets $`x:=H_{\mathsf x}(sd,P\oplus\langle j\rangle)`$, where $j$ is its position. These values are the opening. The other calls are steps and closes, whose bits make up $b$. The checks are those of Vr, and the last call must close. One more register $W\in K$ starts at 1, is multiplied by $X$ at each step or close, and must end at $X^N$.

This forces the steps and closes to number exactly $N$, because $X$ has order greater than $N+v$. Indeed $X$ generates $K$ as a field, so its order divides $2^{64}-1$ but not $2^{32}-1$, and is a multiple of 641 or 6,700,417, the prime factors of $2^{32}+1$. The other $v$ calls each begin a chain, so a hard key has $v$ chains.

### Security

Let $\mathsf{Col}$ be the probability of finding a collision of $H$, within or across tags, or a preimage of 0, at about the cost of the whole game. Let $\mathsf{prf}$ be the advantage against $H$ as a PRF keyed by one secret 32-byte input. The reductions to these two work for classical and quantum attackers alike.

**Lemma 2 (binding).** $\mathsf{Bind}\le\mathsf{Col}$, even though the attacker chooses $P$, $c$ and $sd$, and the parameter set of each witness. The same bound holds for finding a second opening of a hard key at its own message.

*Proof.* Take witnesses of Hd and Vr for one key, with digits $a$ and $a'$, whose calls contain no collision or preimage of 0. Both end in a close with output $lk$, so they have the same tags and the same parameter set. Undo the closes one at a time from $lk$. Their inputs agree, and both sides reach $acc=0$ together. So they have the same number of chains, with the same ends. Both make $N$ steps and closes, so $a$ and $a'$ have the same sum.

If $a\ne a'$, then some $`a'_i>a_i`$. Undoing $a_i$ steps of that chain reaches an output of both $`H_{\mathsf x}`$ and $`H_{\mathsf b}`$, which is a collision. So $a=a'$. Then $b$, $y$, $f$ and $m$ agree in turn, and undoing the steps shows that the openings agree. ∎

The next two lemmas are for keys of one parameter set. Their random-oracle bounds ask that the labels named lie in different *classes*, where a class is a set of strings that agree outside the nine low bits. A query then concerns only one key, so the main terms have no factor $U$. After Lemma 4 we price labels that share a class. The query count $Q$ is the attacker's number of queries plus $N$ for each key handed out.

**Lemma 3 (hiding).** $`\mathsf{Hide}\le U(2+vw)\,\mathsf{prf}`$. If $H$ is a random oracle and the labels lie in different classes, put $`\delta=U(Nw)^2\,2^{-256}`$. Then $`\mathsf{Hide}\le\delta+Q(vw+2)\,2^{-256}`$ for a classical attacker, and for a quantum one

```math
\mathsf{Hide}\le\delta+2Q\left(2+\sqrt{vw}+\sqrt{(N-v)w}\right)2^{-128}.
```

*Proof.* The digits, and whether the search fails, are functions of $(P,m)$, and $lk$ is a function of $(P,m,op)$. So it is enough that $op$ looks uniform in both modes. A hard key needs one PRF hop, on $sd$, since the positions $j$ differ. A soft key needs one on $ls$, and then one for each step before $x_i$, taken in order, whose input is by then a uniform secret used once.

*The unlinked game.* Now let $H$ be a random oracle. Call a point of a chain a *source* if a step starts from it, and say that a key *repeats* if two of its sources are equal. We compare both modes with a game in which the seeds and all chain points are uniform and independent of the oracle. When this game hands out an opening, it adds the sources from each $x_i$ onward to a list, each with its label and the next point. A query $`H_{\mathsf b}(x,P)`$ that is on the list is answered from its first entry, and any other query goes to the oracle. The game makes the closes as ordinary queries, which $Q$ counts. The attacker's view is independent of the seeds and of the points not yet revealed.

*Classical attackers.* Draw a key's two seeds and $vw$ points when its label is named, let a hard key use those from each $x_i$ onward, and sample the oracle lazily. All three games then run identically until a key repeats, or one of the $Q$ queries, early or late, holds a key's seed and a string of its class, or holds its label and a source that is not on the list at that time. We bound this one event in the unlinked game. Repeats cost at most $\delta$, and each query at most $(vw+2)\,2^{-256}$.

*Quantum attackers.* We use the one-way-to-hiding theorem of [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904) (Theorem 3). Let two oracles $G$ and $G'$ differ only on a set $S$, all drawn in advance along with any side information. An algorithm with $Q$ queries outputs 1 with probabilities $p$ and $p'$. Then $|p-p'|$ and $|\sqrt p-\sqrt{p'}|$ are at most $2Q\sqrt{r}$, where $r$ is the probability that measuring a random one of its queries to $G'$ gives an input in $S$. In each of four hops, the algorithm is the attacker together with the game. The oracle is $H$ under one tag, and the side information holds the other tags and all the secrets.

1. *The seed $ls$.* Draw one $ls$ per class, which suffices because no class is named twice. Let $S$ hold the inputs $(ls,R)$ with $R$ in the class of $ls$. The game reads the true values on $S$ from the side information, and $G'$ has fresh values there. A measured query lies in $S$ with probability $2^{-256}$. After this hop the starts of the chains are independent of the oracle.
2. *The seed $sd$.* The same.
3. *Soft chains.* Draw a uniform $G'$ and, independently, $vw$ points for every 32-byte string $P$. Let $S$ hold all sources with their labels, and let $G$ send each source to the next point, where the first of two equal sources wins. Then $G$ is uniform, since each changed value is a fresh draw at an input fixed by earlier draws. Given $G$, each tuple of chains that follows $G$ at $P$ without repeating has probability $2^{-256v}$, as when the starts are uniform and the chains are computed. So the game with $G$ and the list is the real one unless a named key repeats, and the game with $G'$ is the unlinked one. On a listed input the algorithm queries a dummy input, added to the domain with the value 0, and adds the listed answer. This takes one query, and only unlisted sources are left to measure, so $r\le vw\,2^{-256}$.
4. *Hard chains.* Their lengths are not known in advance, so draw for every $P$ a stock of $\lfloor(N-v)/\ell\rfloor$ chains with $\ell$ steps, for each $`0<\ell<w`$. At most that many digits equal $\ell$, so an opening can take an unused chain for each nonzero digit, and a fresh value for each zero. The stock has fewer than $(N-v)w$ sources, and we argue as in hop 3.

It remains to charge for repeats. With the seeds removed by hops 1 and 2, apply hop 3 to the event that the attacker says "soft" or a named key repeats, and hop 4 to the event that it says "soft" and no named stock repeats. Neither event depends on what happens after a repeat. In the unlinked game a label's points are still independent of the view when it is named, so repeats have probability at most $`U\left(\binom{vw}2+\binom{(N-v)w}2\right)2^{-256}\le\delta`$. Exchanging the two answers gives the other direction. ∎

For set 0 below and $Q=2^{64}$, [the quantum bound](../../code/commitments/hash-chain-binder/counts.out) is below $2^{-56.5}$.

**Lemma 4 (messages chosen after the key).** $`\mathsf{One}\le\mathsf{Col}+Uvw\,(\mathsf{Col}+(w+1)\,\mathsf{prf})`$. If $H$ is a random oracle and the labels lie in different classes, put $`e=vw\,2^{-256}`$. Then $\mathsf{One}\le\mathsf{Col}+(Q+v)e$ for a classical attacker, and for a quantum one

```math
\mathsf{One}\le\mathsf{Col}+4(Q+v)^2\left(1+\sqrt{vw}\right)^22^{-256}.
```

The same bounds hold for strong unforgeability, where every witness of Vr for a key wins, under any label, except the one behind its opening.

*Proof.* Show the attacker the ends of the chains along with each key, which can only help it. For a key that has been opened at $m$, let $a$ and $x_i$ be the digits and values of the opening. For any other key, let $a=0$ and let $x_i$ be the ends.

*What a forgery contains.* Take a forgery with digits $a'$, and suppose that its calls and the game's own calls hold no collision or preimage of 0. Undoing the closes as in Lemma 2 shows that it has $v$ chains with the key's ends, so $a'$ has sum $N-v$. Its label is the key's: under another label $P'$, the last step of a chain with $`a'_i>0`$ would be a call $`H_{\mathsf b}(x,P')`$ whose output is that chain's end, which is a collision. If the key was opened and $a'=a$, then $b$, $y$, $f$, $c$ and $m$ agree in turn, and so do the values, which a forgery excludes. So some $`a'_i>a_i`$. Undo the forgery's steps on that chain from its end. They follow the key's chain, and cannot pass its start, which is an output of $`H_{\mathsf s}`$. So the forgery's value $x'_i$ is a point of the chain before $x_i$, and its calls include a preimage of $x_i$ under $F$.

*The PRF bound.* For a key, a chain $i$ and $`0<j<w`$, let $E$ be the event that $x_i$ ends up $j$ steps from the start and the forgery has a preimage of it under $F$. There are fewer than $Uvw$ such events, and one of them holds unless there is a collision. Fix one, and stop the game if an opening would reveal an earlier point of that chain, which rules out $E$ anyway. The earlier points are now used only to compute point $j$, and $E$ can be tested from point $j$. One hop on $ls$ and $j$ hops along the chain make point $j$ uniform. One more replaces it by an output of $`H_{\mathsf x}`$ on a fresh seed. There $E$ gives a collision of $`H_{\mathsf b}`$ with $`H_{\mathsf x}`$, so $\Pr[E]\le\mathsf{Col}+(w+1)\,\mathsf{prf}$.

*The random-oracle bounds.* A real key that repeats has a collision among its own calls: undo the steps behind two equal sources until the inputs differ or one chain is at its start. So $\mathsf{One}\le\mathsf{Col}+p$, where $p$ is the probability that no key repeats and the forgery has $v$ values, one of which is an unlisted source of its key. We bound $p$ with the unlinked game of Lemma 3, in which a key's list is filled when it is opened.

For a classical attacker, count the forgery's values as $v$ more queries. The real and unlinked games run identically until a key repeats or a query holds a seed or an unlisted source. A query has one tag, so in the unlinked game it does so with probability at most $e$.

For a quantum attacker, apply hops 1 and 3 in their square-root form, to the event that defines $p$. The algorithm tests this event from its side information. In the unlinked game it has probability at most $ve$, so $`\sqrt p\le2Q\,2^{-128}+2Q\sqrt e+\sqrt{ve}`$. ∎

For set 0 and $Q=2^{64}$, the [second term](../../code/commitments/hash-chain-binder/counts.out) of the quantum bound is below $2^{-115}$. The first term is far larger. Let $T$ count all calls to the random oracle, by the attacker and the game. Then $\mathsf{Col}$ is at most about $`T^2\,2^{-257}`$ for a classical attacker and $`\frac83T^3\,2^{-256}`$ for a quantum one, by K4 of [the toolkit for quantum oracles](../quantum-proofs/quantum-oracle-kit.md#k4-the-compressed-oracle). The latter is about $2^{-62.6}$ at $T=2^{64}$.

So with a random oracle, Lemmas 2 and 4 [give](../../code/commitments/hash-chain-binder/counts.out) 128 [bits](../../conventions.md#bits) classically and 84.5 against quantum queries. No proof can do much better, since two messages with $`H_{\mathsf f}(P,m)=H_{\mathsf f}(P,m')`$ win both Bind and One. The PRF bound of Lemma 4 multiplies $\mathsf{Col}$ by about $Uvw$. At the values above, that term alone leaves set 0 with 122.7 and 81.0 bits for one key, and 107.7 and 71.0 for $2^{30}$ keys.

**Shared labels.** Let at most $\rho$ keys have labels in any one class. Among the random-oracle bounds, the classical one of Lemma 3 and the second terms of Lemma 4 then grow by a factor $\rho$, and Lemma 4 adds $`U\rho\,2^{-256}`$ for equal seeds. In the quantum bound of Lemma 3, $\delta$ grows by $\rho$ and the other term by $\sqrt\rho$. To see this, draw $\rho$ seeds of each kind for each class, and $\rho$ sets of points and stocks for each label, which the keys use in order, with earlier sets winning ties. Count as a repeat two equal sources under one label, or two equal seeds in one class. Each $r$ grows by $\rho$, and repeats cost at most $\rho\delta$.

With $2^{30}$ keys under one label, $2^{-56.5}$ and $2^{-115}$ [become](../../code/commitments/hash-chain-binder/counts.out) $2^{-41.5}$ and $2^{-85}$. For Hide the loss is real: one call of $F$ tests a guess against the values that all these keys reveal, and finds a preimage about twice as often if the keys are soft.

**Reused keys.** A soft key is for one message. After $n$ openings, anyone can open it at digits that nowhere exceed the largest already opened on the same chain. Let $p_n$ be the number of such new digit vectors with sum $N-v$, divided by $2^{256}$. With set 0, this is the probability that a fresh digest lands on one, so a forgery against our reused key takes about $1/p_n$ classical hash calls. For random messages, [the median](../../code/commitments/hash-chain-binder/counts.out) of $p_n$ is about $2^{-111}$ after two openings and $2^{-55}$ after four. After 32 openings, [our test](../../code/commitments/hash-chain-binder/test.out) forges with $2^{13.1}$ calls on average, where the mean of $1/p_n$ is $2^{12.9}$. Adding $p_n$ to the $e$ of Lemma 4 is only a heuristic for a reused key, since an attacker can search for messages that raise it.

### Costs

[Our reference implementation](../../code/commitments/hash-chain-binder) takes $H_t$ to be BLAKE3 in its key derivation mode, with the tag as the context, so that a call is one compression under a constant key. The table gives [its sizes and hash calls](../../code/commitments/hash-chain-binder/test.out) for three sets. Vr and Hd include the two calls that compute $y$. Open adds one call for $f$ and the search for $c$, and so do Hard and Ver, whose loops take $N+v$ and $N$ calls.

| $k,v,w,N$ | Opening (bytes) | Vr | Hd | Soft | Open | Mean search | Cycles to open |
|-|-|-|-|-|-|-|-|
| Set 0: 0, 110, 14, 257 | 3,520 | 259 | 369 | 1,650 | 1,393 | 349 | 1.85 million |
| Set 1: 1, 88, 16, 287 | 2,816 | 289 | 377 | 1,496 | 1,209 | 1,017 | 3.12 million |
| Set 2: 2, 68, 32, 373 | 2,176 | 375 | 443 | 2,244 | 1,871 | 985 | 3.74 million |

We [compute](../../code/commitments/hash-chain-binder/counts.out) the mean search for uniform digests, for which it fails with probability below $2^{-185}$ per message. The [cycles](../../code/commitments/hash-chain-binder/device.out) are for an emulated Cortex-M4, with a search of the mean length, in under 1.5 kB of RAM. Sets 1 and 2 take longer mainly because they try more digests, and must put the bits of each in order before testing it.

## 3. How few calls could do?

Our key is the root of a graph of hash calls, and an opening gives a *frontier*: $v$ values from which $N$ calls compute the root. Could another graph do with far fewer calls? A small $N$ allows few frontiers, and then two messages soon share one.

**Proposition 5 (counting frontiers).** Fix a label $P$ and an acyclic graph of calls, which may read $P$ but not the message or the counter. Let a public map take $(m,c)$ to a frontier with $v$ values and $N$ calls, or fail. Let Ver and Hard take the least $c$ that succeeds, and let Ver accept any values at that frontier from which the calls compute $lk$. Then there are at most $`C=\binom{N+v-1}{v}`$ frontiers. Suppose that Hard succeeds on $M$ messages, and that finding a uniformly random one of them with its frontier takes $2^g$ evaluations of the map on average. With $`t=\lceil1.2\sqrt C\,\rceil+1`$, a classical maker wins Bind with probability at least $1/2-t^2/2M$, using $2^gt$ evaluations on average.

*Proof.* Walk from the root in a fixed order. Each node needed is either computed or given, and the root is computed. So $N+v-1$ choices, of which $v$ are "given", describe the frontier.

Draw $t$ messages independently. The chance that their frontiers all differ is largest when the frontiers are equally likely, and so is at most $`e^{-t(t-1)/2C}<1/2`$. The chance that two messages are equal is at most $t^2/2M$. Outside both events, two different messages have the same frontier, and Hard's opening at one also opens the other. ∎

Take set 0's $v=110$ and its search of $2^g=349$ calls. Then [the attack's cost](../../code/commitments/hash-chain-binder/counts.out) reaches $2^{128}$ only if $N\ge136$. If the frontier must determine the digest, as in Lemma 2, then $2^{256-g}$ frontiers are needed and $N\ge147$. The proposition allows calls of any width, and set 0 would make 148 calls if a single call hashed all 110 chain ends. Our 257 is larger by about $v$ because a call has two inputs, so that each chain needs a close of its own, which offers no choice.

A call in a [keyed mode](../../conventions.md#hashes) reads three words, and could close two chains at once, with $acc$ as its key and the tag in its counter. Set 0 would then make 147 steps and 55 closes, so that $N=202$. The price is free-start collision resistance, a register for the first chain's end, and a code that emits two bits on some calls.

With two-input calls, trees recover part of the gap. Put binary trees over the ends of the chains, close the trees' roots into $acc$, and let an opening give a tree node in place of everything below it. If the loops follow one fixed shape, binding carries over: neither of two different frontiers with $N$ calls can compute only nodes that the other computes, so Vr computes some node that Hd draws. Tree calls and closes together still number $v$, but there are more frontiers. We [count them](../../code/commitments/hash-chain-binder/counts.py) for $v=110$ and chains of any length, and ask for as many as set 0 has valid digests. With a code that uses every frontier, $N$ falls from 257 to 220 at height 1, and to 169 at height 6. But the key grows to 130 or 640 chains, the circuit needs a register per level, and the search must fix both the number of values and the number of calls.

## 4. Related work

[Chase, Healy, Lysyanskaya, Malkin and Reyzin](https://doi.org/10.1007/s00145-012-9122-9) introduced mercurial commitments. [Dodis](https://eprint.iacr.org/2005/438) (Section 3) generalizes their construction from claw-free permutations, and builds plain ones with no trapdoor from any bit commitment. A hard commitment to a bit is a pair of commitments to 0 and 1, in an order set by the bit, and a soft one commits to 0 twice. A soft opening opens the 0 at the place that the bit names. If a commitment to $b$ is a hash under a tag for $b$, this is the idea of two tags in the form of a Lamport signature, and our scheme is its Winternitz form. For a 256-bit digest and a 32-byte key, we count 16,384 bytes and 768 calls for that scheme, against 3,520 and 259.

The single-point binding signatures of [Guan, Wichs and Zhandry](https://eprint.iacr.org/2021/1679) (Definition 13) and the splittable signatures of [Koppula, Lewko and Waters](https://eprint.iacr.org/2014/925) also have keys that accept only one message, when their maker is honest.

[Steinwandt and Villányi](https://doi.org/10.1016/j.ipl.2008.05.004) (Information Processing Letters, 2008) proposed signing by run lengths. [Villányi](https://eprint.iacr.org/2026/142) analyzes that scheme under key reuse, as [Groot Bruinderink and Hülsing](https://eprint.iacr.org/2016/1042) and [Fluhrer](https://eprint.iacr.org/2023/1905) do for Winternitz signatures. [Zhang, Cui and Yu](https://eprint.iacr.org/2023/850) and [Khovratovich, Kudinov and Wagner](https://eprint.iacr.org/2025/889) study digits with a fixed sum. We take the search for a counter that gives such digits from the SPHINCS+C of [Kudinov, Hülsing, Ronen and Yogev](https://eprint.iacr.org/2022/778), and [the page on our 17 kB signer](../signing/stateless-hash-signer.md#related-work) traces earlier encodings.

The graphs and frontiers of Section 3 are the model of [Bleichenbacher and Maurer](https://doi.org/10.1007/3-540-48658-5_9), which Zhang, Cui and Yu recall in their Section 4. There they show that chains joined by one call of any width index the most messages among trees with a given number of nodes, whereas we fix the opening's size and count the verifier's calls.

[Barak and Mahmoody](https://eprint.iacr.org/2008/033) (Theorems 4.1 and 6.11) give lower bounds on the calls of one-time signatures from a random oracle. A scheme for $n$-bit messages that makes $q\le n$ calls in all has security at most $2^{(1+o(1))q}$, counted in the queries of an attacker with unlimited computation (Theorem 1.1). Their attacker's message does not depend on the key, so Lemma 1 carries the bounds to binders whose Open never fails. [Chayet, Haitner, Marty and Yogev](https://eprint.iacr.org/2026/2237) give a lower bound on size, for a class of verifiers that leaves out long chains.
