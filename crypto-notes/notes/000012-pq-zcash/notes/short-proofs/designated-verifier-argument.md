# A designated-verifier argument of knowledge from one ciphertext

In [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, each wallet proves that its own transaction is valid, and elliptic-curve commitments let one short proof stand for many of these *wallet proofs*. [Hash-based proofs](../../06-short-proofs.md) can do the same job, but they are much longer. How short could a proof be if it had to convince only one validator, a *designated verifier* who may keep secrets and ask questions?

Here a server convinces one validator, interactively and without recursion, that it knows the wallet proofs of a block. Its whole commitment to them is one homomorphic ciphertext, and soundness needs nothing of the encryption beyond IND-CPA security. For a block of 7,500 transactions, the validator downloads 6.1 kB and uploads 53 kB, where we estimate that a public, non-recursive hash-based proof would take 250–370 kB, from WHIR's figures (Section 11). In exchange, the server works hard for each validator, and our bound on the statistical error is as large as $2^{-64}$ per session.

## The idea

The server checks the wallet proofs and records that computation in a *trace*, a table of $N=2^a$ elements of a field $F$. It regards the table as the values on $`\{0,1\}^a`$ of a *multilinear* polynomial $f$, one of degree at most 1 in each variable. An inner protocol, such as a sumcheck, reduces the statement that the trace is correct to a single claim $f(q)=y$. It remains to fix $f$ in advance and to check that claim.

Suppose that the validator knew $f(z)$ at a secret random point $z$. It could then check the claim by *walking* it from $q$ to $z$, one coordinate at a time. With two variables, the walk goes like this.

1. The server sends the line $l(X)=f(X,q_2)$. The validator checks that $l(q_1)=y$, and only then reveals $z_1$. The claim is now that $f(z_1,q_2)=l(z_1)$.
2. The server sends the line $r(X)=f(z_1,X)$. The validator checks that $r(q_2)=l(z_1)$, and compares $r(z_2)$ with the value that it knows.

A server that starts from a false claim must send a wrong line. Two different lines meet at most once, so the next claim is false too, unless they happen to meet at the secret coordinate. Almost always, the lie is carried all the way to $z$, where it is caught.

To learn $f(z)$ without seeing $f$, the validator encrypts $z$, and the server evaluates $f$ under the encryption. But a cheating server can send any ciphertext that it is able to compute. Why should that hold the value of a polynomial at all? And what use is the secrecy of the encryption, when the walk reveals the point?

We answer the first question with a few more walks, which start from random points. Suppose that the decrypted value, as a function of $z$, is far from every multilinear polynomial. Then a server that learns $z$ only as it is revealed can rarely bring all of these *test walks* to that value (Lemma 3).

The answer to the second is that everything between the ciphertext and the final comparison can be rerun without the secret key. So someone who knows $z$ but has no key can rewind the server, sort the reruns by the value at which they end, and test whether each frequent value comes with a correct trace. Under IND-CPA, this test must behave almost the same if the server was given an encryption of an unrelated point. In that case $z$ really is independent of the server, and the reasoning about walks applies.

The result is Theorem 7. An extractor runs after each accept, and makes at most $3N+2$ reruns per session on average, counting none for a rejected session. Take two test walks, a long trace ($N\ge 100\ln|F|$) and a field of at least $64N^2$ elements. Our bound on the probability that the validator accepts and the extractor finds no correct trace then has three parts: a statistical term of order $a^{3/2}/\sqrt{|F|}$, about four times the error of the inner protocol, and a term for the encryption. Theorem 8 lets one key serve many sessions, provided that the key is discarded at the first failed comparison. It also lets the validator reuse coordinates that it never reveals, such as $z_2$ above.

[Chung, Kalai, Liu and Raz](https://eprint.iacr.org/2011/273) use the value at a secret point as a commitment. [Weng et al.](https://eprint.iacr.org/2022/566) commit by one homomorphic evaluation at an encrypted point, and [Guo et al.](https://eprint.iacr.org/2026/1988) open such a commitment at arbitrary points. These two works assume a limit on what an attacker can compute under the encryption: only polynomials of bounded degree in the point. [Bitansky and Chiesa](https://eprint.iacr.org/2012/461) show that fully homomorphic encryption alone suffices for a succinct argument of knowledge. What we add is an extractor for the one-ciphertext commitment from IND-CPA alone, with only $a=\log_2N$ coordinates to encrypt.

## What it costs, and where it stops

The protocol is sized in Section 11 for that block of 7,500 transactions, using Ring-LWE and Module-LWE encryption, a 148-bit field and a trace of $2^{34}$ elements. The 6.1 kB download needs 32 round trips, and the ciphertext accounts for 1,055 bytes of it. In addition to its 53 kB per block, the validator uploads 6.4 MB of keys to each server. These sizes depend on a random oracle, both to compress the upload and to let validators share the inner protocol (Section 8). Our program for the encryption runs at full size, and the one for the inner protocol and the walks runs on a small circuit.

In practice, the benefit is modest. The validator must still download the transaction *bodies*, everything other than their proofs. Assuming these amount to at least 2.6 MB, the saving relative to the non-recursive hash-based proof is no more than about 12% of the download. [Our layered public proofs](recursive-backend-block-proof.md#2-setting-and-measurements), of 15.6 to 23.6 kB for a block of this size, leave far less to save, at the price of heuristic steps. We estimate from measured kernels that a server sharing its work among 32 validators spends roughly 1,250 core-seconds per validator and block. Verifying the wallet proofs directly requires 16 core-seconds, and the validator's part of the protocol costs nearly as much.

The statistical term is about $2^{-64}$ per session. Across ten years of blocks it rises to $2^{-41}$ if no more than 63 keys are given up early, and any server can force a validator to give up a key. Over that same decade, the reduction loses 73 bits of the encryption's security, or 50 bits for an attacker working at a constant rate. The step from extraction to supply integrity loses 38 bits. With the decade's honest work counted, it adds a term of about $2^{-26}$ if checking the wallet proofs directly is secure at 128 bits.

The square root in the statistical term is real. If the encryption is fully homomorphic and evaluates correctly, a server can cheat our protocol with probability $|F|^{-1/2}$, which is $2^{-74}$ in this field (Proposition 14).

A session convinces nobody else. It also relies on the validator's private state: a validator that is cloned or rolled back, and so reuses a revealed point, can be fooled almost surely (Proposition 13).

Because our proofs rewind the server, they require its state to be classical at the moment it sends the ciphertext. Provided the encryption is secure against quantum attackers, Theorems 7 and 8 allow the server to compute quantumly before and after that point. The results that invoke the random oracle, as well as the security figures above, apply to classical attackers. All proofs here are argued on paper.

## 1. Definitions

The field $F$ is finite, of characteristic 2, with at least 4 elements. The coordinates of the secret point come from a set $D\subseteq F$ of $n\ge 2$ elements; the opening took $D=F$. We have $a\ge 2$ and $N=2^a$, and $`\mathrm{ML}_m`$ is the space of multilinear polynomials over $F$ in $m$ variables. By the Schwartz–Zippel bound, a nonzero member of $`\mathrm{ML}_m`$ vanishes on at most a fraction $m/n$ of $D^m$, and $m/|F|$ of $F^m$.

For a vector $z$, we write $`z_{\le i}`$ for its first $i$ coordinates, and define $`z_{<i}`$, $`z_{>i}`$ and $`z_{\ge i}`$ likewise. Fix $`1\le L<a`$, and split the secret point as $z=(z',z'')$. The part $z'\in D^{a-L}$ will be drawn for each session and revealed during it. The part $z''\in D^L$ will stay secret and last as long as the key.

### The encryption

We use homomorphic encryption through four algorithms.

- $\mathrm{Gen}(z'')$ outputs $(ek,sk)$. Here $sk$ is the secret key, and $ek$ holds the evaluation keys and an encryption of $z''$, or of a function of it.
- $\mathrm{Enc}(sk,z')$ outputs a ciphertext $\rho$.
- $\mathrm{Eval}(ek,\rho,f)$ outputs a ciphertext $c$, for $`f\in\mathrm{ML}_a`$.
- $`\mathrm{Dec}(sk,c)\in F\cup\{\bot\}`$ is deterministic, and is defined on every string.

Correctness says that for every $f$ and $z$, $\mathrm{Dec}(sk,\mathrm{Eval}(ek,\rho,f))=f(z)$ except with probability $\delta_c$ over the randomness of the algorithms. The soundness proofs use only one property of $\mathrm{Dec}$: that $sk$ and $c$ fix at most one accepted value.

We measure security in bits as [Micciancio and Walter](https://eprint.iacr.org/2018/077) do (their Definitions 8 and 10). An adversary receives a sample of $\mathcal{H}$ or of $\mathcal{H}'$, chosen by a fair bit. It either guesses which, or declines by outputting $\bot$. Let $\alpha_g$ be the probability that it guesses, and $\beta_g$ the probability that it is right, given that it guesses. The pair of distributions is *secure at $s$ bits* if, for every $T$, every adversary of time $T$ has $\alpha_g(2\beta_g-1)^2\le T/2^s$.

Time is counted on a random-access machine, and includes the length of the program. A machine is rewound from an undo log, and each step is charged for its own undoing.

The property that we need is *hiding*: someone who sees both the ciphertexts and the points cannot tell whether they belong together. Let $S_1$ be the number of sessions that one key may serve. The *real world* $`\mathcal{H}_0`$ draws uniform $z''$ and $`z'_1,\ldots,z'_{S_1}`$, then $(ek,sk)\gets\mathrm{Gen}(z'')$ and $`\rho_i\gets\mathrm{Enc}(sk,z'_i)`$. It gives the adversary random access to the tuple $`(ek,z'',(z'_i,\rho_i)_i)`$.

The scheme is $(K,s)$-hiding if there are distributions $`\mathcal{H}_1,\ldots,\mathcal{H}_K`$ on such tuples with two properties. Each pair $`(\mathcal{H}_{j-1},\mathcal{H}_j)`$ is secure at $s$ bits. And in the *ideal world* $`\mathcal{H}_K`$, the points are uniform and independent of $`(ek,(\rho_i)_i)`$. Lemma 5 derives this from IND-CPA with $K=1$, and from decision LWE with one step for each secret.

### The relation and the inner protocol

Let $R(x,h)$ be an efficiently decidable relation between statements $x$ and polynomials $`h\in\mathrm{ML}_a`$, which calls no oracle. Once $x$ is fixed, we call $h$ *valid* if $R(x,h)$ holds. For a block, $x$ lists the bodies, and $h$ is valid if it is the trace of checking and accepting a wallet proof for each.

The *inner protocol* $\Pi$ is any protocol on input $x$ whose verifier makes no use of $z$ or $sk$, carries out some checks, and ends with a claim $(q_0,y_0)\in F^a\times F$, interpreted as $f(q_0)=y_0$. There is thus just one polynomial, committed before all the challenges of $\Pi$. Protocols that commit to further polynomials after a challenge, as standard lookup and permutation arguments do, are excluded. An inner protocol for a block appears in Section 11. The argument does not hide $f$.

## 2. The protocol

The validator is $V$. The server is $P$, and it holds a valid $f$. From here on, $q_0,\ldots,q_k$ are whole points, and $`q_{j,i}`$ is coordinate $i$ of $q_j$.

There are $k+1$ walks, which advance side by side. Walk 0 carries the claim of the inner protocol, and the other $k\ge 1$ are the test walks. Each round trip moves them through a *batch* of $b\ge 1$ coordinates, where $b$ divides $a-L$, so that a larger $b$ trades bytes for round trips. The last $L$ coordinates are handled all at once, by a table that every walk shares.

1. *Once per key.* $V$ draws $z''$, runs $\mathrm{Gen}(z'')$ and sends $ek$.
2. *Once per session, before $x$ is known.* $V$ draws a fresh $z'$ and sends $\rho=\mathrm{Enc}(sk,z')$.
3. *Commit.* $P$ sends $x$ and $c=\mathrm{Eval}(ek,\rho,f)$.
4. *Claim.* $V$ sends independent uniform $q_1,\ldots,q_k\in F^a$. The parties run $\Pi$, which gives $(q_0,y_0)$. Then $P$ sends $y_j=f(q_j)$ for $j=1,\ldots,k$. We call $y_0,\ldots,y_k$ the *start values*.
5. *Walk.* Set $y_j^{\mathrm{cur}}=y_j$. For $i=0,b,\ldots,a-L-b$ in turn, take the batch $`I=\{i+1,\ldots,i+b\}`$. For every $j=0,\ldots,k$, $P$ sends $`r_j\in\mathrm{ML}_b`$ with $`r_j(q_{j,I})=y_j^{\mathrm{cur}}`$. The honest message is $`r_j=f(z_{\le i},\cdot,q_{j,>i+b})`$. It takes $2^b-1$ field elements, since the constant coefficient is forced. Then $V$ reveals $z_I$, and both set $y_j^{\mathrm{cur}}=r_j(z_I)$.
6. *Table.* $P$ sends one $`r\in\mathrm{ML}_L`$, which for an honest server is $f(z',\cdot)$. $V$ checks that $`r(q_{j,>a-L})=y_j^{\mathrm{cur}}`$ for all $j$. These are $k+1$ public linear conditions, so the number of elements sent is $2^L$ minus their rank.
7. *Verdict.* If all the checks of steps 4 to 6 pass before the session's deadline, put $\mathrm{end}=r(z'')$. Otherwise put $\mathrm{end}=\bot$. $V$ accepts if $\mathrm{end}\ne\bot$ and $\mathrm{end}=\mathrm{Dec}(sk,c)$. The verdict is public.

With an honest server, $`y_j^{\mathrm{cur}}=f(z_{\le i},q_{j,>i})`$ once $i$ coordinates have been revealed, and so $\mathrm{end}=f(z)$. If $\Pi$ is complete, $V$ therefore accepts except with probability $\delta_c$.

### The validator's rules

A public verdict tells the server something about a decryption, and IND-CPA makes no promise against an attacker who learns such things. The first rule limits what a key's verdicts can reveal while it is in use. Our proofs assume that, beyond $ek$, the ciphertexts $\rho$ and the verdicts, the server learns nothing that depends on $sk$ or $z''$. So the values $\mathrm{end}$ and $\mathrm{Dec}(sk,c)$, and the time taken to compute them, must stay with $V$.

**Key rule.** A key is *live* until its first *mismatch*, a session with $\mathrm{end}\ne\bot$ that rejects. It is then discarded, with all its open sessions. Verdicts under one key are given one at a time, so that the first mismatch is well defined. A key serves at most $S_1$ sessions, aborted ones included, and no $z'$ is used twice. At most $M_0$ keys are ever made. When they are spent, the validator checks the wallet proofs or a public proof instead.

A *slot* is a pair of a key and a session number, so there are $S=M_0S_1$ slots. An honest decryption failure costs the key. A session with $\mathrm{end}=\bot$ does not, since whether that happens depends on neither $sk$ nor $z''$.

A key also has a fixed *shape* $\mathrm{shp}$, which describes $F,D,a,L,k,b$, the order of the variables, the encryption parameters, $R$ and $\Pi$. The shape is chosen at key generation, and $V$ uses the key with no other; smaller traces are padded. Keys and points, like the nonces and seeds of Section 8, are drawn with fresh randomness. They are never counters, and are never derived from a wallet seed. Together with the counts of keys and sessions, they are local state that cannot be rebuilt from the chain.

**Serial rule.** The *window* of a slot runs from the moment that $V$ takes $(x,c)$ to the verdict. Under the serial rule, $V$ keeps at most one window open, over all its keys. A result assumes this rule only if it says so.

**Block rule.** $V$ opens a window only for a block header with valid proof of work, and at most once per block. If it does not accept, it checks the block another way.

No proof uses the block rule. Its purpose is to keep the number of sessions near the number of blocks, since every session is another opportunity to cheat.

### The sumcheck variant

If the inner protocol ends in a sumcheck, the revealed coordinates can double as its challenges. Take $b=1$, and let $\Pi$ end with a claim $`\sum_{w\in\{0,1\}^a}A(w)f(w)=y_0`$, for some $`A\in\mathrm{ML}_a`$ that $V$ can evaluate. Replace walk 0 by a sumcheck. In round $i$, $P$ sends $p_i$ of degree at most 2 with $p_i(0)+p_i(1)=y_0^{\mathrm{cur}}$, which takes two elements, and both then set $y_0^{\mathrm{cur}}=p_i(z_i)$. The table check for $j=0$ becomes $`\sum_{w\in\{0,1\}^L}A(z',w)r(w)=y_0^{\mathrm{cur}}`$.

We say that *the claim is true for $h$* if $h(q_0)=y_0$, or in this variant if $\sum_wA(w)h(w)=y_0$. All our soundness results cover both forms.

## 3. What extraction means

One might hope that the ciphertext $c$ fixes a single polynomial. IND-CPA cannot give that. Under fully homomorphic encryption, a prover with valid polynomials $`f_1,\ldots,f_{\ell}`$ can let the hidden point choose among them: it sends an encryption of $`f_{\iota(z)}(z)`$, for a balanced map $\iota$. It can then walk any $f_i$ that it likes, and, decryption failures aside, it is accepted with probability at least $1/\ell$. So we prove knowledge soundness of the whole protocol, and not evaluation binding of the commitment.

Let $`P^{*}`$ be any prover. Its *state* $\sigma$ is everything that it holds when it sends $(x,c)$, including $ek$, $\rho$, $x$ and $c$. We assume that $\sigma$ is a classical string. The procedure $\mathrm{Run}(\sigma,z)$ executes steps 4 to 6 from $\sigma$, with the point $z$ and fresh randomness for both parties, and outputs $\mathrm{end}$ with the transcript. $\mathrm{Run}(\sigma,z;q)$ does the same with $q_1=q$. Neither needs $sk$.

The *mass* of an event is its probability in $\mathrm{Run}(\sigma,z)$. We sort runs by where they end: for $v\in F$, the *class* $(z,v)$ is the event $\mathrm{end}=v$, and its mass is $\mu(z,v)$.

**Extraction game.** $`P^{*}`$ interacts with $V$. If $V$ accepts, an extractor $E(\sigma,z,v)$ runs with $v=\mathrm{end}$, and may call $\mathrm{Run}$. The prover wins if $V$ accepts and $E$ outputs no valid $h$.

The *inner error* $\varepsilon(\sigma)$ is the maximum, over invalid $h$, of the probability that the checks of $\Pi$ pass and its claim is true for $h$. It does not depend on $z$, because step 4 does not use $z$. Let $\varepsilon$ bound $\varepsilon(\sigma)$ for all $\sigma$. If $\Pi$ is an interactive polynomial protocol in which $V$ draws its own challenges, $\varepsilon$ is just its soundness error against a fixed oracle $h$. Section 8 treats Fiat–Shamir.

## 4. Walks to an independent point

This section uses no encryption. The state $\sigma$ is fixed and $z$ is uniform, as in the ideal world. We show that if $D$ is large and the inner error is small, then for most $z$, each heavy class has a valid polynomial that explains the start value $y_1$ in nearly all its runs.

First we dispose of batches and the table. In the *coordinate game*, points $q_j$ and start values $y_j^{(0)}$ are given. For $i=1,\ldots,a$, the prover fixes for each walk $j$ a polynomial $l_j$ of degree at most 1, with $`l_j(q_{j,i})=y_j^{(i-1)}`$. Then $z_i\in D$ is revealed, uniform given everything before it, and $y_j^{(i)}=l_j(z_i)$.

**Lemma 1 (batches).** Fix $\sigma$ and let $z$ be uniform. A run determines a play of the coordinate game with the same points and start values, such that $\mathrm{end}=v\in F$ implies $y_j^{(a)}=v$ for every walk $j$ (for $j\ge 1$ in the sumcheck variant).

*Proof.* Inside a batch with message $r_j$, let $l_j$ be the restriction of $r_j$ in which the earlier variables of the batch take their values from $z$, and the later ones from $q_j$. This line depends only on $r_j$, $q_j$ and $`z_{<i}`$. By induction, $y_j^{(i)}$ is $r_j$ at those values with $z_i$ inserted. So the next line meets its condition, and the value at the end of the batch is $r_j(z_I)$. The table is one more batch, with $r_j=r$ for all $j$. If a message is missing or a check fails, use constant lines from there on; then $\mathrm{end}=\bot$ and nothing is claimed. ∎

### The walk lemma

Let $g$ be a partial function from $D^a$ to $F$. Think of $g(z)$ as the value that the prover is trying to reach. The *weight* of a polynomial measures how often it agrees with $g$, once a prefix $u$ of the point is known. For $u\in D^i$ and $`h\in\mathrm{ML}_{a-i}`$, it is

```math
W(u,h)=\Pr_{w\in D^{a-i}}[g(u,w)=h(w)].
```

We write $W(h)$ when $i=0$. Distinct polynomials rarely agree with each other, so the heavy ones cover nearly disjoint parts of $g$, and there cannot be many of them.

**Lemma 2 (list weight).** Let $m=a-i\ge 1$, $\xi>1$ and $\tau\ge\sqrt{\xi m/n}$. The list $`\{h:W(u,h)\ge\tau\}`$ has total weight $\omega\le B=\xi/(\xi-1)$, and at most $B/\tau$ members.

*Proof.* Let $\ell\le\omega/\tau$ be its size, and let $Z(w)$ be the number of members that agree with $g(u,\cdot)$ at $w$. Then $\mathrm{E}Z=\omega$. Two distinct members agree on a fraction at most $m/n$ of the points. So $\omega^2\le\mathrm{E}Z^2\le\omega+\ell^2m/n\le\omega+\omega^2/\xi$. ∎

A prover can reach $g(z)$ with probability $W(h)$ simply by walking $h$ honestly. The next lemma says that it cannot do much better than the best such $h$, even though it chooses each line after seeing the earlier coordinates.

**Lemma 3 (walk).** Fix $g$ with $`W(h)<\tau'`$ for all $`h\in\mathrm{ML}_a`$. Let $\xi>1$, $B=\xi/(\xi-1)$ and $\tau_i=\sqrt{\xi(a-i+1)/n}$. Let $q_1,\ldots,q_k\in F^a$ be independent and uniform. Take any prover in the coordinate game, which also chooses the start values, and may be unbounded or quantum. The probability that $y_j^{(a)}=g(z)$ for all $j=1,\ldots,k$ is at most $\tau'+\kappa_w$, where

```math
\kappa_w=\sum_{i=2}^a\tau_i+\sum_{i=1}^a\Big(\frac{B}{n}+B\Big(\frac{a-i}{|F|}\Big)^{k/3}\Big).
```

The proof tracks the weight of the heavy polynomials that agree with the prover's current values, and shows that it barely grows in expectation. To make it grow, the prover would need lines that pick up unrelated polynomials at different values of $z_i$. Then three polynomials that are not collinear would have collinear values at each of the random points $q_j$, which is unlikely. The count of triples follows [Ben-Sasson, Goldberg, Kopparty and Saraf](https://eprint.iacr.org/2019/336), and is the source of the exponent $k/3$.

*Proof.* For $u\in D^i$ with $`1\le i<a`$, let $`\Lambda(u)=\{h:W(u,h)\ge\tau_{i+1}\}`$. For $u\in D^a$, let $\Lambda(u)$ hold just the constant $g(u)$, which has weight 1, or be empty if $g(u)$ is undefined. By Lemma 2, every $\Lambda(u)$ has weight at most $B$. Let $\Phi_i$ be the total weight of those $`h\in\Lambda(z_{\le i})`$ that have $`h(q_{j,>i})=y_j^{(i)}`$ for all $j$. Then $\Phi_a$ is the indicator of the event that we want to bound.

*Candidates.* Consider step $i$, with the prefix $`u=z_{<i}`$ and the lines $l_j$ fixed. A *candidate* is a pair $(\zeta,h)$, where $\zeta\in D$ is a possible next coordinate and $h\in\Lambda(u\zeta)$. Give it weight $W(u\zeta,h)/n\le 1/n$. The candidates over one $\zeta$ weigh at most $B/n$, and all of them weigh at most $B$. The candidates and their weights depend only on $g$ and $u$.

Call a candidate *marked* if it agrees with the prover's lines, so that $`h(q_{j,>i})=l_j(\zeta)`$ for all $j$. Let $\omega$ be the weight of the marked candidates. Since $z_i$ is uniform given the history, $\mathrm{E}[\Phi_i\mid\text{history}]=\omega$.

A candidate *lies on* $`H\in\mathrm{ML}_{a-i+1}`$ if $h=H(\zeta,\cdot)$. Each $H$ carries at most one candidate over each $\zeta$. Two candidates with distinct $\zeta$ lie on exactly one $H$, by interpolation in the first variable. If $H$ carries two marked candidates, then

```math
H(X,q_{j,>i})=l_j(X)\quad\text{for all }j,\qquad(\ast)
```

because both sides have degree at most 1 and agree at two places.

Let $`\omega^{*}`$ be the largest weight of marked candidates on a single polynomial, attained at $`H^{*}`$. Let $`e=\omega-\omega^{*}`$ be the excess.

*The weight on $`H^{*}`$ was already counted.* We have $`W(u,H^{*})=\mathrm{E}_{\zeta}W(u\zeta,H^{*}(\zeta,\cdot))\ge\omega^{*}`$. For $i=1$, this gives $`\omega<\tau'+e`$. Now let $i\ge 2$, and suppose that $`\omega^{*}\ge\tau_i`$. Then $`H^{*}\in\Lambda(u)`$. Also $\tau_i>1/n$, so $`H^{*}`$ carries two marked candidates, and $(\ast)$ gives $`H^{*}(q_{j,\ge i})=l_j(q_{j,i})=y_j^{(i-1)}`$. Hence $`\Phi_{i-1}\ge W(u,H^{*})\ge\omega^{*}`$. So whether or not $`\omega^{*}\ge\tau_i`$, we have $`\omega\le\Phi_{i-1}+\tau_i+e`$.

*The excess is small.* Call an ordered triple of candidates *skew* if $\zeta_1\ne\zeta_2$ and the third does not lie on the $H$ through the first two. Its weight is the product of the three weights. Choosing the three in turn shows that the skew triples of marked candidates weigh at least $`\omega\,(\omega-B/n)_{+}\,e\ge(e-B/n)_{+}^3`$, where $`(\cdot)_{+}`$ is the positive part.

For such a triple, $(\ast)$ gives $`H(\zeta_3,q_{j,>i})=l_j(\zeta_3)=h_3(q_{j,>i})`$. So the nonzero polynomial $`h_3-H(\zeta_3,\cdot)\in\mathrm{ML}_{a-i}`$ vanishes at $`q_{j,>i}`$ for all $j$. Let $\Psi(u,q)$ be the weight of all skew triples with this vanishing property, marked or not. It does not depend on the prover. The prefix $u$ is independent of $q$, so $\mathrm{E}\Psi\le B^3((a-i)/|F|)^k$. By Jensen's inequality,

```math
\mathrm{E}e\le\frac{B}{n}+\mathrm{E}\big[\Psi^{1/3}\big]\le\frac{B}{n}+B\Big(\frac{a-i}{|F|}\Big)^{k/3}.
```

Take expectations in the bounds on $\omega$, and sum over $i$. ∎

### Good classes and junk

The extractor will collect the pairs $(q_1,y_1)$ from many runs in one class, and fit a polynomial to them. The *wrong mass* of $h$ in a class is the mass of the runs in that class that have $y_1\ne h(q_1)$. A class of mass $\mu$ is *good* if some valid $h$ has wrong mass at most $\mu/32$ in it. The *junk* $J(z)$ is the largest mass of a class that is not good. Whatever the ciphertext decrypts to, $J(z)$ bounds the probability of being accepted in such a class.

Section 9 needs a refinement, for an extractor that reads only part of the trace. Let each run carry a *label* in $`\{1,\ldots,U\}\cup\{\bot\}`$, computed from the run without $sk$. For each label $m\ne\bot$, let $R_m(x,h)$ be a relation implied by $R(x,h)$. The *subclass* $(z,v,m)$ is the event that $\mathrm{end}=v$ and the label is $m$. A subclass of mass $\mu$ is good if some $h$ with $R_m(x,h)$ has wrong mass at most $\mu/32$ in it. Let $J(z,v)$ be the total mass of the subclasses $(z,v,m)$ that are not good, and put $J(z)=\max_vJ(z,v)$. The previous paragraph is the *unlabeled case*, in which $U=1$, the label is always 1, and $R_1=R$.

**Lemma 4 (junk).** For every $\sigma$ and uniform $z$,

```math
\mathrm{E}_zJ(z)\le\kappa+1.04\,\varepsilon(\sigma),
```

with $\kappa=\kappa_w+11.6\sqrt{a/n}$. The bound also holds with the closed form $\kappa=(a+12)\sqrt{a/n}+2a(a/|F|)^{k/3}$.

The proof takes $g(z)$ to be the value with the most junk, and splits $g$ in two. One part is far from every polynomial, so the walks rarely reach it. The other agrees with a short list of polynomials, and a walk that ends on one of these has almost always started on it.

*Proof.* We begin with that last fact. Fix $h$, and suppose that $`y_j^{(i-1)}\ne h(z_{<i},q_{j,\ge i})`$. Then the lines $l_j(X)$ and $`h(z_{<i},X,q_{j,>i})`$ differ at $`q_{j,i}`$, so they agree at one point at most, and the inequality passes to step $i$ except with probability $1/n$. By Lemma 1,

```math
\Pr[y_j\ne h(q_j)\text{ and }\mathrm{end}=h(z)]\le a/n.
```

In the sumcheck variant, a claim that is false for $h$ forces $p_i$ to differ from the round polynomial of $h$, which has degree at most 2. So the claim stays false, except with probability $2/n$ per round. If it is false at the table and the check passes, then $r\ne h(z',\cdot)$, and $r(z'')=h(z)$ has probability at most $L/n$. In both forms of the protocol, then,

```math
\Pr[\text{the claim is false for }h\text{ and }\mathrm{end}=h(z)]\le 2a/n.
```

Now let $g(z)$ be a fixed maximizer of $J(z,\cdot)$. The function $g$ is determined by $\sigma$. Let $\mathcal{A}$ be the event that $\mathrm{end}=g(z)$ and the run lies in a subclass that is not good, so that $`\Pr[\mathcal{A}]=\mathrm{E}_zJ(z)`$. Put $\tau'=\sqrt{32a/n}$ and $`\Lambda'=\{h:W(h)\ge\tau'\}`$. By Lemma 2 with $\xi=32$, the list $\Lambda'$ has weight at most $`32/31<1.04`$, and at most $1.04/\tau'$ members.

*Off the list.* Let $g'$ be $g$, erased wherever a member of $\Lambda'$ agrees with it. Against $g'$, the members have weight 0, and all other polynomials have weight below $\tau'$. Lemmas 1 and 3, with $\Pi$ and walk 0 run inside the prover, give $\Pr[\mathrm{end}=g'(z)]\le\tau'+\kappa_w$.

*On the list.* The rest of $\mathcal{A}$ is covered by the events $`\mathcal{A}_h=\mathcal{A}\cap\{g(z)=h(z)\}`$, for $h\in\Lambda'$. Suppose first that $h$ is valid. Then $R_m(x,h)$ holds for all $m$, so each subclass $(z,h(z),m)$ that is not good has mass below 32 times the wrong mass of $h$ in it. These wrong events are disjoint, and all have $y_1\ne h(q_1)$ and $\mathrm{end}=h(z)$. Hence $`\Pr[\mathcal{A}_h]\le 32a/n`$.

Suppose next that $h$ is invalid. The runs in which the claim is false for $h$ contribute at most $2a/n$. In the others, $\Pi$ passes with a claim that is true for $h$. That is decided in step 4, independently of whether $g(z)=h(z)$, so these runs contribute at most $\varepsilon(\sigma)W(h)$.

The sum over $\Lambda'$ is therefore at most $`32(a/n)\cdot 1.04/\tau'+1.04\,\varepsilon(\sigma)`$. Add $\tau'+\kappa_w$, and use $`\sqrt{32}+1.04\sqrt{32}<11.6`$.

*The closed form.* Take $\xi=B=2$. Then $`\sum_{m<a}\sqrt{2m}\le\frac{2\sqrt{2}}{3}a^{3/2}<a^{3/2}`$, and $2a/n\le 0.4\sqrt{a/n}$ if $n\ge 25a$. If $`n<25a`$, the closed form exceeds 1. ∎

The function $g$ was defined from runs in the clear, and never from a decryption. This is why we need to assume nothing about how $c$ is made.

## 5. From the ideal world to the real one

Section 4 treats a point that is independent of the prover. To use it, we need to know that a test which rarely fires in the ideal world also rarely fires in the real one. Bit security suits this well. An adversary that guesses only when the test fires, and otherwise declines, shows that the probability of firing can at most double, apart from a term linear in the test's running time.

**Lemma 5 (hiding and one-sided tests).** In (a) and (b), an adversary's time includes the time to sample the part of the tuple that it reads.

- (a) Suppose that $\mathrm{Gen}$ and $\mathrm{Enc}$ encrypt functions of the points, under a scheme whose left-or-right multi-message IND-CPA game is secure at $s$ bits with the evaluation keys public. Then the scheme is $(1,s)$-hiding.
- (b) Suppose that there are independent secrets $s_1,\ldots,s_K$, and that $ek$ and all the $\rho_i$ are public functions of pairs $(\mathbf{a},\mathbf{a}s_j+\mathbf{e}+\mathrm{msg})$. Here $(\mathbf{a},\mathbf{a}s_j+\mathbf{e})$ is a fresh sample of an LWE, Ring-LWE or Module-LWE distribution, and $\mathrm{msg}$ is computed from the points and $`s_1,\ldots,s_{j-1}`$. If each of the $K$ decision problems is secure at $s$ bits for the number of samples used, then the scheme is $(K,s)$-hiding.
- (c) In a $(K,s)$-hiding scheme, let a test of time $T$ fire with probability $p_j$ on $`\mathcal{H}_j`$. Then $|\sqrt{p_0}-\sqrt{p_K}|\le K\sqrt{2T/2^s}$, and so $p_0\le 2p_K+4K^2T/2^s$.

*Proof.* (a) Let $`\mathcal{H}_1`$ encrypt a second, independent set of points, while still outputting the first set. The reduction draws both sets, and submits them as its left and right messages.

(b) Let $`\mathcal{H}_j`$ replace the pairs under $`s_K,\ldots,s_{K-j+1}`$ by uniform pairs. In $`\mathcal{H}_{j-1}`$, the secret $`s_{K-j+1}`$ occurs in no remaining message, since only pairs under later secrets carried it. The reduction draws the points and the earlier secrets, and adds the messages to its challenge samples. This gives $`\mathcal{H}_{j-1}`$ for LWE samples, and $`\mathcal{H}_j`$ for uniform ones. In $`\mathcal{H}_K`$, no pair depends on the points.

(c) Take two adjacent worlds in which the test fires with probabilities $p$ and $p'$, not both 0. Guess the first world if the test fires, and output $\bot$ otherwise. Then $\alpha_g=(p+p')/2$ and $2\beta_g-1=(p-p')/(p+p')$. Since $(\sqrt{p}+\sqrt{p'})^2\ge p+p'$,

```math
\frac{T}{2^s}\ge\frac{(p-p')^2}{2(p+p')}\ge\frac{(\sqrt{p}-\sqrt{p'})^2}{2}.
```

Take square roots, add the $K$ steps, and use $(\eta_1+\eta_2)^2\le 2\eta_1^2+2\eta_2^2$. ∎

Part (c) is a variant of Lemmas 1 to 3 of [Micciancio and Walter](https://eprint.iacr.org/2018/077). Part (b) needs no circular security, because each key encrypts only earlier ones. It assumes that the uniform halves $\mathbf{a}$ are sent in full, and Proposition 9(c) treats halves that are expanded from seeds. The circular keys used for bootstrapping fall under (a), and only if IND-CPA is assumed with those keys public.

Part (a) assumes the game with many messages. Take instead the game with one challenge and an encryption oracle, and let there be one ciphertext for $z''$ in $ek$ and one for each $\rho_i$. A hybrid over all of them gives $K=S_1+1$. Theorems 8 and 11 need less. Each of their tests concerns one slot, and uses only that its point $`(z'_i,z'')`$ is independent of $ek$, the ciphertexts and the other points. Two steps give that, so these theorems hold with $K=2$ if each $\varepsilon_j$ is taken in the ideal world of its own slot. The sum of Proposition 9(a) under the serial rule needs one ideal world for all the slots of a key, so on this route $S$ takes the place of $M_0$ in it.

## 6. Decoding from reruns

In a good class, the start value $y_1$ equals $h(q_1)$ at least 31 times in 32. The extractor has to recover $h$ from these noisy evaluations. It is free to choose $q_1$ in each rerun, so it takes the points along a random polynomial curve $\gamma(t)$ in $F^a$. There $h$ becomes a polynomial in the one variable $t$, and Reed–Solomon decoding removes the errors.

For example, on the curve $(t,t^2)$, the polynomial $c_0+c_1X_1+c_2X_2+c_3X_1X_2$ becomes $c_0+c_1t+c_2t^2+c_3t^3$, which displays all four coefficients. A prover could misbehave on any one fixed curve, so we shift and scale the curve at random.

**Full curve.** Draw uniform $\alpha,\beta\in F^a$, and put $`\gamma(t)_i=\alpha_i+\beta_it^{2^{i-1}}`$ for $t\in F$. For $`h\in\mathrm{ML}_a`$, the polynomial $h\circ\gamma$ has degree at most $\sum_i2^{i-1}=N-1$. In characteristic 2 the map $t\mapsto t^{2^{i-1}}$ is injective, so the points $\gamma(t)$ are uniform and pairwise independent.

If every $\beta_i$ is nonzero, the map $h\mapsto h\circ\gamma$ is a bijection onto the polynomials of degree below $N$. Indeed, the change of variables $X_i=\alpha_i+\beta_iY_i$ is invertible on $`\mathrm{ML}_a`$, and $Y_i=t^{2^{i-1}}$ sends distinct monomials to distinct powers of $t$. Inverting the map takes $O(aN)$ operations.

**Local curve.** Section 9 needs the values of $h$ only on a set $`C\subseteq\{0,1\}^a`$ of $N'$ points, and for a small set a curve of much lower degree will do. Fix $N'$ distinct *interpolation points* in $F$. Let $\iota(t)$, of degree below $N'$, map them onto $C$, and let $Z(t)$ be the monic polynomial that has them as its roots. Draw uniform $\alpha_0,\ldots,\alpha_3\in F^a$, and put

```math
\gamma(t)=\iota(t)+Z(t)\sum_{i=0}^3\alpha_it^i.
```

Then $h\circ\gamma$ has degree below $N_1=a(N'+3)+1$, and its values at the interpolation points are the values of $h$ on $C$. Everywhere else $Z\ne 0$, and Vandermonde matrices are invertible, so the other points $\gamma(t)$ are uniform and 4-wise independent.

To treat both curves at once, we write $`N_{*}`$ for the bound on the degree and $`F_{*}`$ for the set of parameters $t$ that we use. For the full curve, $`N_{*}=N`$ and $`F_{*}=F`$. For the local curve, $`N_{*}=N_1`$, and $`F_{*}`$ is $F$ without the interpolation points. Let $`M=|F_{*}|`$.

**The sequence of reruns.** Draw $\gamma$ and a uniformly random ordering $t_1,t_2,\ldots$ of $`F_{*}`$. *Rerun* number $i$ is $\mathrm{Run}(\sigma,z;\gamma(t_i))$, with independent randomness, and its *sample* is $(t_i,y_1)$. To *decode* $`2N_{*}`$ samples is to find the polynomial of degree below $`N_{*}`$ that disagrees with at most $`N_{*}/2`$ of them. The code has distance $`N_{*}+1`$, so this polynomial is unique if it exists, and fast Reed–Solomon decoding finds it in $`N_{*}\,\mathrm{polylog}\,N_{*}`$ operations.

We allow a class of mass $\theta$ a budget of $`T(\theta)=\lceil 3N_{*}/\theta\rceil`$ reruns, which should yield about $`3N_{*}`$ samples where we need $`2N_{*}`$. The next lemma says that the limited independence of the curve is enough for this to work: heavy classes fill up, good ones decode correctly, and light ones do not fill.

**Lemma 6 (sampling).** Fix $(\sigma,z)$. Let $`N_{*}\ge 128`$, $`0<\mu,\theta\le 1`$ and $T(\mu),T(\theta)\le M$. For the local curve, also let $\mu M\ge 32$ and $\theta M\ge 2$. Define three error terms by

```math
(e_1,e_2,e_3)(\mu)=\begin{cases}(25,\,32,\,50)/(\mu M)&\text{for the full curve,}\\(2500,\,4096,\,10^4)/(\mu M)^2&\text{for the local curve.}\end{cases}
```

- (a) An event of mass $\mu$ occurs at least $`2N_{*}`$ times in the first $T(\mu)$ reruns, except with probability $`e_1(\mu)+\exp(-N_{*}/30)`$.
- (b) Take a good class or subclass of mass $\mu$, with its polynomial $h$. The first $`2N_{*}`$ samples in it exist and decode to $h\circ\gamma$, except with probability $`e_1(\mu)+e_2(\mu)+2\exp(-N_{*}/30)`$.
- (c) An event of mass at most $\theta/2$ occurs fewer than $`2N_{*}`$ times in the first $T(\theta)$ reruns, except with probability $`e_3(\theta)+\exp(-N_{*}/100)`$.
- (d) Disjoint events of total mass $\mu'$, each of mass below $\theta/2$, can be gathered into at most $4\mu'/\theta+1$ groups of mass at most $\theta/2$.

*Proof.* There are two sources of error: the curve may be unrepresentative of $F^a$, and the reruns may be unrepresentative of the curve.

For an event of mass $p$, let $p(q)\in[0,1]$ be its probability in $\mathrm{Run}(\sigma,z;q)$, so that $`p=\mathrm{E}_qp(q)`$. Its mass on the curve, $p^{\gamma}$, is the mean of $p(\gamma(t))$ over $`t\in F_{*}`$. Let $\bar{p}\ge p$. With $Y=p(q)-p$, we have $\mathrm{E}Y^4\le\mathrm{E}Y^2\le p$. Pairwise independence gives $\mathrm{E}(p^{\gamma}-p)^2\le p/M$. Four-wise independence gives $\mathrm{E}(p^{\gamma}-p)^4\le p/M^3+3p^2/M^2\le 4\bar{p}^2/M^2$, whenever $\bar{p}M\ge 1$. So $|p^{\gamma}-p|\ge d$ has probability at most $\bar{p}/(Md^2)$ on the full curve, and $4\bar{p}^2/(M^2d^4)$ on the local one. The choices $(\bar{p},d)=(\mu,\mu/5)$, $(\mu/32,\mu/32)$ and $(\theta/2,\theta/10)$ give $e_1(\mu)$, $e_2(\mu)$ and $e_3(\theta)$.

Now fix $\gamma$, and let $X$ count the occurrences of the event in $T$ reruns. The parameters are drawn without replacement, but this only helps. For real $\lambda$, $\mathrm{E}\exp(\lambda X)$ is the mean, over the $T$-subsets of $`F_{*}`$, of the product of the nonnegative numbers $1+(\exp\lambda-1)p(\gamma(t))$. Maclaurin's inequality bounds it by $(1+(\exp\lambda-1)p^{\gamma})^T$, which is its value for a binomial. So the Chernoff bounds hold with mean $m=Tp^{\gamma}$. That is, $\Pr[X\le x']\le\exp(-(m-x')^2/2m)$ for $x'\le m$, and $\Pr[X\ge x']\le\exp(-(x'-m)^2/(x'+m))$ for $x'\ge m$. Both improve as $m$ moves away from $x'$.

(a) If $\mu^{\gamma}\ge 0.8\mu$, then $`m\ge 2.4N_{*}`$, and $0.4^2/4.8=1/30$.

(b) Suppose that the runs of the class with a wrong sample have mass at most $\mu/16$ on the curve. Then their mean number in $T(\mu)$ reruns is at most $`(3N_{*}+1)/16`$. They number $`N_{*}/2`$ or more with probability at most $`\exp(-(5N_{*}-1)^2/(16(11N_{*}+1)))\le\exp(-N_{*}/30)`$. Outside this event and that of (a), the first $`2N_{*}`$ samples arrive within $T(\mu)$ reruns, and fewer than $`N_{*}/2`$ of them are wrong.

(c) If the mass on the curve is at most $0.6\theta$, then $`m\le 1.8N_{*}+0.6`$. For $`N_{*}\ge 128`$, we have $`(0.2N_{*}-0.6)^2/(3.8N_{*}+0.6)\ge N_{*}/100`$.

(d) Fill the groups greedily. Two consecutive groups together weigh more than $\theta/2$, so there are at most $2\mu'/\theta$ disjoint such pairs. ∎

## 7. The main theorems

### One session

The extractor takes a parameter $\theta_0$, the smallest acceptance probability that it tries to handle.

**Extractor $E(\sigma,z,v)$.** Use the full curve. Rerun until $2N$ reruns have $\mathrm{end}=v$, making at most $T(\theta_0)$ reruns. Decode those samples, invert $h\mapsto h\circ\gamma$, and output $h$ if it is valid. In every other case, $E$ *fails*.

We would like to apply hiding to the event that $V$ accepts and $E$ fails. But only the key can tell which value $V$ would accept. So we use a test that needs no key, because it tries every value that turns up often enough.

**Test $`\mathcal{D}_{\theta}(\sigma,z)`$.** Make $T(\theta)$ reruns, and sort them into buckets by $\mathrm{end}\in F$. For each bucket with at least $2N$ samples, treat the first $2N$ as $E$ does. Fire if any of these buckets yields no valid $h$.

Let $`d_{\theta}(\sigma,z)`$ be the probability that the test fires; it is a step function of $\theta$. The proof averages over $\theta$. A prover that is accepted with small probability $\theta$ takes a long test to expose, about $3N/\theta$ reruns, but it also wins with probability at most $\theta$. The two effects nearly cancel, and the bound pays for about $3N\ln(1/\theta_0)$ reruns rather than $3N/\theta_0$.

We count the extractor's own work as time of $V$. Each execution of steps 4 to 6 is charged for one point of the curve, one update of a bucket, and a share $1/(2N)$ of one decoding, inversion and check of $R$. Let $t$ bound the time of the game up to $c$, all parties included, and let $t_w$ bound the time of one rerun. At most $T(\theta)/(2N)$ buckets fill, so $`\mathcal{D}_{\theta}`$ and the game before it run in time $t+T(\theta)t_w$. The test stores $T(\theta)$ samples.

**Theorem 7 (one session).** Let $N\ge 100\ln|F|$, $2^8N/|F|\le\theta_0\le 1/a$ and $\nu=2^{10}/(\theta_0|F|)$, and let $\kappa$ be either value in Lemma 4. If the scheme is $(K,s)$-hiding, then $`P^{*}`$ wins the extraction game with probability at most

```math
4\kappa+4.2\varepsilon+\theta_0+\nu+\frac{4K^2}{2^s}\Big(t+\big(3N\ln\frac{1}{\theta_0}+1\big)t_w\Big).
```

If instead $\mathrm{Adv}(T)$ bounds $p_0-p_K$ for tests of time $T$, the bound is

```math
2\kappa+2.1\varepsilon+\theta_0+\nu+\int_{\theta_0}^1\mathrm{Adv}\big(t+T(\theta)t_w\big)\,d\theta.
```

Given any $(\sigma,z,sk)$, the expected number of reruns is at most $3N+2$, counting 0 when $V$ rejects.

In the first bound, we call $4\kappa+\theta_0+\nu$ the *statistical term*, and the last summand the *hiding term*. If $|F|\ge 64N^2$, we may take $\theta_0=32/\sqrt{|F|}$, which makes $\theta_0+\nu=64/\sqrt{|F|}$. With $D=F$ and $k=2$, the statistical term is then of order $a^{3/2}/\sqrt{|F|}$. All our figures use the first bound, because a security level stated as a cost at constant advantage does not give $\mathrm{Adv}(T)\le T/2^s$.

*Proof.* The hypotheses give $N\ge 128$, $\exp(-N/30)\le\exp(-N/100)\le 1/|F|$ and $`T(\theta_0/2)\le 26\,T(\theta_0)\le|F|`$.

*The real world.* Fix $(\sigma,z,sk)$. Let $`v^{*}=\mathrm{Dec}(sk,c)`$ and $`\mu=\mu(z,v^{*})`$, or $\mu=0$ if $`v^{*}=\bot`$. The rest of the session is $\mathrm{Run}(\sigma,z)$, so $V$ accepts with probability $\mu$, independently of the randomness of $E$. The prover therefore wins with probability $`\mu\Pr[E(\sigma,z,v^{*})\text{ fails}]`$. This is at most $\theta_0$ if $`\mu<\theta_0`$, so let $\mu\ge\theta_0$.

By Lemma 6(a), $\mu$ times the probability that $E$ has fewer than $2N$ samples after $T(\mu)$ reruns is at most $26/|F|$. Let $\varphi$ be the probability that it has its samples by then, and still fails. For $\theta_0\le\theta\le\mu$, run $`\mathcal{D}_{\theta}`$ on the same sequence of reruns. Since $T(\theta)\ge T(\mu)$, the bucket $`v^{*}`$ fills with the same first samples, and the test fires. So $`\varphi\le d_{\theta}`$, and $`\mu\varphi\le\theta_0+\int_{\theta_0}^{\mu}d_{\theta}\,d\theta`$. In all cases, the prover wins with probability at most

```math
\theta_0+\frac{26}{|F|}+\int_{\theta_0}^1d_{\theta}(\sigma,z)\,d\theta,
```

and $sk$ no longer appears.

*The transfer.* From $`(ek,z'',z'_1,\rho_1)`$, one can run $`P^{*}`$ to get $\sigma$, and then run $`\mathcal{D}_{\theta}`$. So for each $\theta$, Lemma 5(c) gives

```math
\mathrm{E}_{\mathcal{H}_0}d_{\theta}\le 2\,\mathrm{E}_{\mathcal{H}_K}d_{\theta}+4K^2\big(t+T(\theta)t_w\big)/2^s.
```

The last summand integrates to at most the hiding term, since $`\int_{\theta_0}^1T(\theta)\,d\theta\le 3N\ln(1/\theta_0)+1`$.

*The ideal world.* The state $\sigma$ is computed from $(ek,\rho_1)$, so now $z$ is uniform and independent of $\sigma$. Fix both, and suppose that $`J(z)<\theta/2`$, so that every class of mass at least $\theta/2$ is good. The test can then fire in only three ways.

- Some $\beta_i$ is 0. This has probability at most $a/|F|$.
- A good class of mass at least $\theta/2$ does not decode to its polynomial. There are at most $2/\theta$ such classes, and the first $2N$ samples of a class do not depend on where the sequence is cut. So Lemma 6(b) bounds the probability by $228/(\theta^2|F|)+4/(\theta|F|)$.
- A class of mass below $\theta/2$ fills a bucket. By Lemma 6(d), these classes form at most $5/\theta$ groups, and Lemma 6(c) bounds the probability by $250/(\theta^2|F|)+5/(\theta|F|)$.

So $`d_{\theta}\le\mathbf{1}[J(z)\ge\theta/2]+487/(\theta^2|F|)+a/|F|`$. Because $a\le 1/\theta_0$, this gives $`\int_{\theta_0}^1d_{\theta}\,d\theta\le 2J(z)+488/(\theta_0|F|)`$. Lemma 4 bounds the mean of $2J(z)$ by $2\kappa+2.08\varepsilon$. Double this for the transfer and add the other terms; the first bound follows, as $2\cdot 488+26\le 1024$. For the second bound, use $`\mathrm{E}_{\mathcal{H}_0}d_{\theta}\le\mathrm{E}_{\mathcal{H}_K}d_{\theta}+\mathrm{Adv}(t+T(\theta)t_w)`$ in the transfer.

*The number of reruns.* If $`\mu<\theta_0`$, the expectation is at most $\mu T(\theta_0)\le 3N+1$. Otherwise it is at most $`\mu T(\mu)+26\,T(\theta_0)/|F|\le 3N+2`$. ∎

The proof uses $\varepsilon$ only as a bound on the mean of $\varepsilon(\sigma)$ in the ideal world.

### Many sessions under one key

Keys are large, so each should serve many sessions. Now $`P^{*}`$ controls all the servers, schedules sessions concurrently, and sees every verdict. Those verdicts are the only messages after step 2 that depend on $sk$ or $z''$. But before the first mismatch they are predictable: the validator accepts exactly when its public checks pass. So we can play the game without the secret key for as long as the key is live.

Regard all keys, points and encryptions $\rho$ as drawn at the start; a reduction draws them on first use, and remembers them across reruns. For a key $\chi$, let $`\Gamma_{\chi}`$ be the real game, except that sessions under $\chi$ announce "accept" whenever $\mathrm{end}\ne\bot$.

For a slot $j=(\chi,i)$, the point is $`z=(z'_i,z'')`$ of key $\chi$. Let $\sigma_j$ be the state of the whole game when the slot's window opens, without $z$ and without the secret key of $\chi$. $\mathrm{Run}(\sigma_j,z)$ continues $`\Gamma_{\chi}`$ until slot $j$ has its value $\mathrm{end}$.

Now $t$ bounds the time of the whole game, and $t_j\le t$ bounds the time of one rerun of slot $j$. These numbers are fixed in advance, and hold whatever $V$ sends and announces. The number $\varepsilon_j$ bounds the mean of $\varepsilon(\sigma_j)$ when $`\Gamma_{\chi}`$ is played with the ideal-world tuple for $\chi$, counting 0 if the slot never opens a window. A *cost* is any nonnegative quantity that adds up over the steps of the game, such as time or a number of queries.

**Theorem 8 (key reuse).** Take the hypotheses of Theorem 7, and let $V$ follow the key rule.

(a) Each slot causes at most $3N+2$ reruns in expectation. The probability that some slot $j$ accepts under a live key and $E(\sigma_j,z,\mathrm{end})$ fails is at most

```math
S(4\kappa+\theta_0+\nu)+4.2\sum_j\varepsilon_j+\frac{4K^2}{2^s}\Big(St+\big(3N\ln\frac{1}{\theta_0}+1\big)\sum_jt_j\Big).
```

(b) Assume the serial rule and $`26\,S\,T(\theta_0)\le|F|`$. Suppose that a cost totals at most $\Omega$ in every execution of the game, whatever $V$ sends and announces. If $E$ runs after every accept, then all the reruns together have expected cost at most $(3N+2)\Omega$.

*Proof.* (a) Fix $j=(\chi,i)$, and run the real game and $`\Gamma_{\chi}`$ on the same randomness. They agree until the first verdict under $\chi$ with $\bot\ne\mathrm{end}\ne\mathrm{Dec}(sk,c)$, that is, for as long as $\chi$ is live. So if slot $j$ accepts under a live key in the real game, then in $`\Gamma_{\chi}`$ it has the same $\sigma_j$, and $\bot\ne\mathrm{end}=\mathrm{Dec}(sk,c)$.

Given $ek$, the ciphertexts $\rho$ and the other points $z'$ of key $\chi$, the game $`\Gamma_{\chi}`$ uses neither that key's $sk$ nor its $z''$. It uses $`z'_i`$ only in the walk of slot $j$. So regard everything in $`\Gamma_{\chi}`$ except the verifier of slot $j$ as one prover. This prover makes the other keys itself, and reads $ek$, the ciphertexts and the other points $z'$ from the hiding tuple. In $`\mathcal{H}_K`$, these are independent of $z$. The proof of Theorem 7 now applies word for word. Take the union over the $S$ slots.

(b) Let slot $j$ open its window under a live key in the real game, and fix $(\sigma_j,z,sk)$. No other verdict falls inside the window, so the window is an execution of $\mathrm{Run}(\sigma_j,z)$. Let $\tau_j$ be its mean cost, and put $\tau_j=0$ for slots that open no such window. The windows are disjoint parts of one execution, so $\sum_j\mathrm{E}\tau_j\le\Omega$.

Let $\mu$ be the mass of the class $(z,\mathrm{Dec}(sk,c))$, which is the probability of an accept. Each point of the curve is uniform, so each rerun has mean cost $\tau_j$. The first $T'=T(\max(\mu,\theta_0))$ reruns therefore have mean cost at most $T'\tau_j$, and $\mu T'\le 3N+1$. There are later reruns only if $\mu\ge\theta_0$ and samples are still lacking after $T(\mu)$ reruns. That has probability at most $26/(\mu|F|)$, and there are then at most $T(\theta_0)$ reruns, which cost at most $\Omega$ each. Multiply by $\mu$, and sum over the slots. ∎

The bound counts slots, and not the sessions that are actually run. Without the key, one cannot tell whether the key is still live, so in $`\Gamma_{\chi}`$ a cheater may use all $S_1$ of its sessions. This makes it costly to give up a key early, which happens at a restart, at a change of server, and at a mismatch. Any server can cause a mismatch, by sending a wrong $c$ for a valid block.

Suppose that there are $S_0$ sessions in all, that one key is in use at a time, and that at most $f_0$ keys are given up early. Then $M_0\le S_0/S_1+f_0+1$, and $S\le S_0+(f_0+1)S_1$. All our bounds are for one validator; a union over a thousand validators costs 10 bits.

### The constant-rate model

The hiding term contains $\sum_jt_j$, and in general we know only that this is at most $St$. An attacker might spend nearly all its time in any one window. Theorem 8(b) does not help here, because it bounds expected time, and the tests against hiding need a strict bound.

The *constant-rate model* assumes that the attacker works at one speed over all $S_0$ blocks, with one session per block. If the deadline is a share $\phi$ of the block time, this gives $t_j\le\phi t/S_0$. So $\sum_jt_j\le t$ whenever $\phi S\le S_0$, which saves a factor of $S$. We leave open whether that saving can be had without restricting the attacker.

### Quantum provers

Lemmas 1 to 4 hold for any prover once $\sigma$ is fixed, and Theorems 7 and 8 use only that $\mathrm{Run}(\sigma,z;q)$ can be repeated independently. So if hiding holds against quantum tests, both theorems hold unchanged for a prover that computes quantumly but whose state at each $c$ is classical. This covers the protocol as given so far, without the shared inner proofs and seeds of Section 8. Extraction from a prover that keeps a coherent quantum state at $c$ is an open problem.

## 8. Shared inner proofs and seeds

If each validator draws its own challenges, the server must repeat the inner protocol for each. We would rather run it once for a *cohort*, a group of validators that are served together. Fiat–Shamir can do that, provided that every validator can be sure that the challenges came after its own ciphertext. So each validator sends a nonce once it has $c$, and the server derives the challenges from a hash tree over all the nonces. A validator that finds its nonce under the root need not trust the rest of the cohort.

Let $G$ be a classical random oracle with separated domains, which the extractor simulates by lazy sampling. Its table at the time of $c$ is part of $\sigma$, and each run answers new queries afresh.

Let $\Pi_0$ be a public-coin protocol with *round-by-round error* $\varepsilon_r$. This means that, for each $x$ and each invalid $h$, there is a set of *doomed* partial transcripts with three properties. The empty transcript is doomed. A doomed transcript, extended by any message of the prover and a uniform challenge, stays doomed except with probability at most $\varepsilon_r$. And if the transcript up to the last challenge is doomed, then whatever the last message, a check fails or the claim is false for $h$.

The inner protocol $\Pi$ is built from $\Pi_0$. After $c$, $V$ sends a uniform 288-bit nonce. $P$ builds a binary hash tree over the cohort's nonces, with 288-bit values $G(\mathrm{leaf},\cdot)$ and $G(\mathrm{node},\cdot,\cdot)$ and with root $\mathrm{rt}$. Each challenge of $\Pi_0$ is $G(\mathrm{chal},\mathrm{rt},\mathrm{shp},x,\text{whole transcript so far})$. $P$ sends the transcript and the path of the nonce, and $V$ recomputes the root and the challenges.

The oracle also shortens the upload, since the test points and the uniform halves of ciphertexts can be expanded from short strings.

**Proposition 9 (the oracle).** Let $Q$ bound all queries, the validator's included, in every execution of the game, whatever $V$ sends and announces.

- (a) Let $\bar{Q}(\sigma)$ be the mean number of new queries up to the end of step 4, in a run from $\sigma$. Then $\varepsilon(\sigma)\le\bar{Q}(\sigma)\varepsilon_r+2Q(\bar{Q}(\sigma)+1)/2^{288}$. Under the serial rule, we may take $\sum_j\varepsilon_j=M_0Q\varepsilon_r+2Q(M_0Q+S)/2^{288}$ in Theorem 8, and in Theorem 11 below.
- (b) Deriving $q_1,\ldots,q_k$ as $G(\mathrm{test},\text{nonce},\cdot)$ adds $Q/2^{288}$ per slot to the bounds of Theorems 7, 8 and 11.
- (c) In Lemma 5(b), replace the uniform halves of each $ek$ and each $\rho$ by $G(\mathrm{exp},\text{seed},\cdot)$, for a fresh 256-bit seed that is sent in their place. This adds $(S+M_0)Q/2^{256}$ in total.

*Proof.* (a) Fix $\sigma$ and an invalid $h$. Let $\mathcal{Z}$ be the set of at most $2Q$ strings that occur in the oracle's table as a leaf input, a node input or a root field. Given the past, the nonce and each new leaf or node answer lie in $\mathcal{Z}$ with probability at most $2Q/2^{288}$. So except with probability $2Q(\bar{Q}(\sigma)+1)/2^{288}$, none of them does. Then the leaf query is new, and its answer is outside $\mathcal{Z}$. The next query on the path is therefore new too, and by induction $\mathrm{rt}\notin\mathcal{Z}$. Hence all the challenge queries of the final transcript are new.

If the checks pass with a claim that is true for $h$, one of these queries turned a doomed transcript into one that is not doomed. Given the past, each new query does so with probability at most $\varepsilon_r$, so some query does with probability at most $\bar{Q}(\sigma)\varepsilon_r$.

For the sum, fix a key $\chi$. The errors of all its slots are defined in one game, $`\Gamma_{\chi}`$ in the ideal world, where the window of slot $j$ is a run from $\sigma_j$. The windows are disjoint, so the means of $\bar{Q}(\sigma_j)$ over these slots add up to at most $Q$. Now sum over the $M_0$ keys.

(b) Let $P'$ act as $`P^{*}`$ does, but stop the slot if a test query with its nonce was made before the nonce was sent. In the main run, the two differ with probability at most $Q/2^{288}$. For $P'$, the $q_j$ are new uniform answers, so it is a prover for the protocol in which they are sent in the clear. $E$ reruns $P'$ with the answer for $q_1$ set to $\gamma(t)$.

(c) Let $P''$ be a prover for the unseeded scheme that keeps the table of $G(\mathrm{exp},\cdot)$ itself. On receiving $ek$ or $\rho$, it draws a seed, and stops the game if that seed occurs in the table. Otherwise it enters the received halves as the oracle's answers, and passes the seeded message to $`P^{*}`$. Until it stops, $`P^{*}`$ sees exactly the seeded game. Each of at most $S+M_0$ seeds stops it with probability at most $Q/2^{256}$. $E$ reruns $P''$. ∎

The seeds must really be fresh. If one is repeated under a key, the server can subtract the two ciphertexts and learn the new $z'$ from the older point, which has been revealed. It can then cheat as in Proposition 13.

All three parts are open for a quantum oracle. The proof of (a) does not carry over, because $G$ is then fixed inside $\sigma$, and the list $\Lambda'$ of Lemma 4 depends on it. One would need a salting argument, like those of [Chung, Guo, Liu and Qian](https://eprint.iacr.org/2020/693) and of [Liu](https://eprint.iacr.org/2022/1384).

## 9. The ledger

A ledger wants more than extraction. It wants *supply integrity*, meaning that no value is created, and it wants no *note* (Zcash's word for a coin) to be spent twice or stolen. We now turn inflation or a double spend into the same attack on the *unaggregated ledger*, in which the validator checks every wallet proof itself. We turn a theft into the forgery of a single wallet proof.

Let $x$ list the $U$ bodies $B_1,\ldots,B_U$ of a block. Let $R(x,h)$ say that the values of $h$ on $`\{0,1\}^a`$ are the trace of $U$ accepting runs of the wallet-proof verifier $\mathrm{Ver}(B_m,\pi_m)$, with its concrete hash function. That hash has no key, so collisions exist, and some short program prints a forgery. We therefore give explicit reductions, in the manner of [Rogaway](https://eprint.iacr.org/2006/281): from an attacker on our protocol, we build a particular forger.

Both reductions assume the serial rule, and the bounds that they quote include the terms of Proposition 9 if the oracle is used. They cover blocks that the validator accepts in a session or checks directly. They do not cover history that it accepts through another proof system, as it might when it first joins.

### Supply and double spending

Inflation is not visible in the bodies, so we ask the attacker to exhibit it. Let $`P^{*}`$ play all the users, and output a string $\mathrm{aux}$ at the end of the game. Let $\mathrm{Bad}$ be an efficient predicate on a sequence of statements and $\mathrm{aux}$, with its time included in $t$. For supply integrity, $\mathrm{aux}$ lists transactions with valid wallet proofs, valid after these blocks, that pay out more value than the pool holds. For double spending, it may instead open two accepted spends to the same note.

A *direct forgery* is a sequence of statements, a valid polynomial for each, and a string $\mathrm{aux}$ such that $\mathrm{Bad}$ holds. Our reduction $\mathcal{B}$ looks for one by repeating independent *trials* until one wins. A trial plays $V$ against $`P^{*}`$ with keys of its own, runs $E$ after each accept, and wins if it then holds a direct forgery.

**Corollary 10 (supply, double spending).** Take the hypotheses of Theorem 8(b), and put $\bar{t}=(3N+3)t$. Let $p$ be the probability that the accepted statements and $\mathrm{aux}$ satisfy $\mathrm{Bad}$, minus the bound of Theorem 8(a), and suppose that $p>0$.

- (a) $\mathcal{B}$ outputs a direct forgery within time $2\bar{t}/p$ with probability at least $1/2$. So if, for every $T$, $\mathcal{B}$ succeeds within time $T$ with probability at most $T/2^{\lambda}$, then $p\le\eta_0=4\bar{t}/2^{\lambda}$.
- (b) Let the hash have a random public key that is given to all parties, and let that hypothesis on $\mathcal{B}$ hold on average over the key. Then $p\le\eta_0(1+\ln(1/\eta_0))$, for $\eta_0\le 1$.

*Proof.* Blocks that are checked directly come with their wallet proofs, and we charge $V$ for writing their traces. So a trial wins with probability at least $p$. Every decoding follows $2N$ reruns, which are charged for it, so Theorem 8(b) with $\Omega=t$ bounds the expected time of a trial by $\bar{t}$.

(a) By Wald's identity, the expected time of $\mathcal{B}$ is at most $\bar{t}/p$, and Markov's inequality gives the first claim. The hypothesis then gives $1/2\le 2\bar{t}/(p2^{\lambda})$.

(b) Let $p'$ be the probability that a trial wins for a given hash key. The tests of Theorem 8 draw the hash key themselves, so $\mathrm{E}p'\ge p$, and the bound on time holds for each hash key. Let $`0<u\le 1`$. With the same hash key in all trials, $\mathcal{B}$ wins within time $2\bar{t}/u$ with probability at least $\Pr[p'\ge u]/2$. So $\Pr[p'\ge u]\le\eta_0/u$, and $`\mathrm{E}p'\le\eta_0+\int_{\eta_0}^1\eta_0\,du/u`$. ∎

### Extracting one wallet proof

Theft is harder, because of the rewinding. Suppose that the validator accepts a payment that its owner never signed. We rerun the attacker to extract the wallet proof, and in one of those reruns the attacker asks the owner to sign that very payment. The proof that we extract is then no forgery.

The remedy is to abandon such reruns before the owner is asked, and to decode only from those in which the same body is stolen. This is what the labels of Section 4 are for: a run's label will say which body it steals. We need only that body's wallet proof, so we can use the local curve.

Let each $R_m(x,h)$ depend only on the values of $h$ on a set $`C_m\subseteq\{0,1\}^a`$ of $N'$ points. In the rest of this section, $T(\theta)=\lceil 3N_1/\theta\rceil$ and $M=|F|-N'$ are those of the local curve. So are the charges in $t$ and $t_j$, where each execution now pays a share $1/(2N_1)$ of a decoding.

**Extractor $E_m(\sigma,z,v)$.** Use the local curve of $C_m$. Rerun until $2N_1$ reruns lie in the subclass $(z,v,m)$, making at most $T(\theta_0/(4U))$ reruns. Decode, evaluate at the interpolation points, and output the values if they satisfy $R_m$. In every other case, $E_m$ fails.

**Theorem 11 (labeled local extraction).** Let the scheme be $(K,s)$-hiding, let $V$ follow the key rule, and let $\kappa$ be as in Lemma 4. Let $N_1\ge 200\ln|F|$ and $2^8UN_1/M\le\theta_0\le 1$. The probability that some slot accepts under a live key with a label $m\ne\bot$, and $E_m$ fails, is at most

```math
S\Big(4\kappa+\frac{5}{4}\theta_0+\frac{2^{23}U^3}{(\theta_0M)^2}\Big)+4.2\sum_j\varepsilon_j+\frac{4K^2}{2^s}\Big(St+\big((12U^2+3)N_1\ln\frac{1}{\theta_0}+U+1\big)\sum_jt_j\Big).
```

Each slot causes at most $(3N_1+1)U+2$ reruns in expectation. If $V$ also follows the serial rule and $`S\,T(\theta_0/(4U))\,(10^4U^2/\theta_0+1)\le M^2`$, then all the reruns together have expected cost at most $(3N_1U+2)\Omega$, with $\Omega$ as in Theorem 8(b).

The proof follows that of Theorem 7. The new difficulty is that a prover can spread its wins over many labels, each of them light. So the test first finds the subclasses that fail, and then weighs them together.

*Proof.* By the proof of Theorem 8, it is enough to treat one slot. Put $\eta=\exp(-N_1/100)\le M^{-2}$ and $\theta'=\theta/(4U)$. The hypotheses give $T(\theta_0/(8U))\le M$ and $\theta_0M/(8U)\ge 32$, so Lemma 6 applies to all the masses below.

*The test.* In stage 1, for each $m$, make $T(\theta')$ reruns on a curve for $C_m$. *Flag* $(v,m)$ if that subclass has $2N_1$ samples, and the first $2N_1$ fail as in $E_m$. In stage 2, make $T(\theta)$ independent calls of $\mathrm{Run}(\sigma,z)$. Fire if, for some $v$, at least $2N_1$ of them lie in flagged subclasses of $v$. The test makes at most $(12U^2+3)N_1/\theta+U+1$ runs. Let $`d_{\theta}`$ be the probability that it fires.

*The real world.* Fix $(\sigma,z,sk)$, and let $\mu_m$ be the mass of $`(z,v^{*},m)`$, where $`v^{*}=\mathrm{Dec}(sk,c)`$. The prover wins with probability $\sum_m\mu_m\Pr[E_m\text{ fails}]$. Labels with $`\mu_m<\theta_0/(4U)`$ contribute at most $\theta_0/4$. For the others, a lack of samples after $T(\mu_m)$ reruns contributes at most

```math
\sum_m\mu_m\big(e_1(\mu_m)+\eta\big)\le\nu_0=\frac{10^4U^2}{\theta_0M^2}+\eta.
```

Now run $E_m$ for each of these labels, with independent randomness. Let $X\le 1$ be the sum of $\mu_m$ over those that have their samples within $T(\mu_m)$ reruns and still fail. The rest of the winning probability is $`\mathrm{E}X\le\theta_0+\int_{\theta_0}^1\Pr[X\ge\theta]\,d\theta`$. Give stage 1 the same randomness. If $X\ge\theta$, then its terms with $\mu_m\ge\theta'$ sum to at least $3\theta/4$, and all of them are flagged. The count of stage 2 at $`v^{*}`$ then has mean at least $2.25N_1$, and the test fires except with probability $\exp(-N_1/72)\le\eta$. So $`\Pr[X\ge\theta]\le d_{\theta}+\eta`$.

*The ideal world.* The subclasses are disjoint over all $(v,m)$. At most $2/\theta'$ of them have mass at least $\theta'/2$, and by Lemma 6(b), a good one among these is flagged with probability at most $4\cdot 6596/(\theta'M)^2+2\eta$. Gather the lighter ones, label by label, into at most $4/\theta'+U\le 5/\theta'$ groups. By Lemma 6(c), each group reaches $2N_1$ samples with probability at most $10^4/(\theta'M)^2+\eta$. Outside these events, no good subclass is flagged.

If also $`J(z)<\theta/2`$, then each $v$ has flagged mass below $\theta/2$. Gather the values $v$ into at most $5/\theta$ groups. In stage 2, the count of each group has mean at most $1.5N_1+0.5$, and reaches $2N_1$ with probability at most $\eta$. So

```math
d_{\theta}\le\mathbf{1}[J(z)\ge\theta/2]+\frac{102768\cdot 64\,U^3}{\theta^3M^2}+\frac{41U\eta}{\theta}.
```

Integrate, using $`\int_{\theta_0}^1\theta^{-3}\,d\theta\le 1/(2\theta_0^2)`$ and $\ln(1/\theta_0)\le 1/\theta_0$. Apply Lemma 4, and pass to the real world by Lemma 5(c), which doubles these terms and adds the hiding term. The small terms total at most $`(102768\cdot 64+10^4+84)\,U^3/(\theta_0M)^2`$, and this constant is below $2^{23}$.

*The reruns.* Their expected number is at most $`\sum_m(3N_1+\mu_m)+T(\theta_0/(4U))\,\nu_0`$. Since $T(\theta_0/(4U))\le 13UN_1/\theta_0\le M$ and $\theta_0M\ge 2^8UN_1$, the last term is at most $2U/N_1+1$. For their cost, argue as in Theorem 8(b). The points of the curve are uniform, and $\sum_m\mu_mT(\max(\mu_m,\theta_0/(4U)))\le 3N_1U+1$. Later reruns add at most $`T(\theta_0/(4U))\,\nu_0\Omega\le\Omega/S`$ per slot. ∎

### Theft

An owner does not sign every part of a body. A wallet may [prove a payment again](../../goals.md#r7) or [raise its fee](../../goals.md#r8) without a new signature. That can alter the *nullifiers*, which mark notes as spent, and also the change output and the fee, up to a signed cap. So let $\mathrm{auth}(B)$ be the part of a body that its owner authorizes.

Honest users answer the attacker through an oracle whose answers depend only on their secret seeds, the query and fresh randomness. The *log* lists all these queries and answers, including nullifier keys and received notes. Let $\mathrm{Tgt}(B,\log)$ be an efficient predicate which says that $B$ spends an honest user's note, and which stays true as the log grows.

A *direct theft* is a pair $(B,\pi)$ with $\mathrm{Ver}(B,\pi)=1$ and $\mathrm{Tgt}(B,\log)$, where $\mathrm{auth}(B)$ was never submitted for authorization. The thief may start any number of independent groups of users, each with its own log, and rob any one group. This task concerns a single wallet proof in a context that the thief chooses, and it does not require earlier blocks to be valid.

**Corollary 12 (theft).** Take all the hypotheses of Theorem 11, and put $`\bar{t}_1=(3N_1U+3)t`$. Consider the event that a slot accepts a block with a body $B$ for which $\mathrm{Tgt}$ holds on the log at $c$, and $\mathrm{auth}(B)$ is not submitted before the verdict. Let $p$ be its probability, minus the bound of Theorem 11, and suppose that $p>0$.

- (a) The algorithm in the proof, which sees the logs and has no cap on its queries, outputs a direct theft within time $`2\bar{t}_1/p`$ with probability at least $1/2$. The consequences in Corollary 10 hold, with $`\bar{t}_1`$ in place of $\bar{t}$.
- (b) Let $Q_s$ bound the authorization queries in every execution of the game. The same holds for an algorithm that makes at most $`Q_{\mathrm{max}}`$ such queries to each user, with $`p-(3N_1U+3)Q_s/Q_{\mathrm{max}}`$ in place of $p$, if that is positive.

*Proof.* Label a run by the least $m$ for which $\mathrm{Tgt}(B_m,\text{log at }c)$ holds and $\mathrm{auth}(B_m)$ is submitted neither before $c$ nor in this run, or by $\bot$ if there is none. Let $C_m$ be the part of the trace that holds $\pi_m$, and let $R_m$ say that $\mathrm{Ver}(B_m,\pi_m)=1$. The users' seeds and the log are part of $\sigma$, and the tests against hiding draw the seeds themselves. The thief does not know the seeds, but can execute runs through the users' oracle, since that keeps no state.

(a) A trial stops at the first accept with a label $m\ne\bot$, and runs $E_m$. It abandons any rerun that is about to submit $\mathrm{auth}(B_m)$. Such a rerun cannot have label $m$, so the output of $E_m$ is unchanged, and $\mathrm{auth}(B_m)$ is never submitted. The log at $c$ is a prefix of the trial's log, so $\mathrm{Tgt}$ still holds. Repeat as in Corollary 10, with a new group of users for each trial.

(b) Theorem 11 with $\Omega=Q_s$ bounds the expected number of queries in a trial by $(3N_1U+3)Q_s$. Abandon a trial at $`Q_{\mathrm{max}}`$ queries, and apply Markov's inequality. ∎

As stated, the game does not let the attacker corrupt an honest user. To allow that, let the oracle also hand over a user's seed, let $\mathrm{Tgt}$ hold whether or not it has, and count that query as submitting $\mathrm{auth}(B)$ for every body $B$ that spends a note of that user by the log at $c$. A rerun that is about to corrupt an owner in $B_m$ cannot have label $m$, so it is abandoned. The corollary then holds with the same bounds, for a body none of whose owners is corrupted before the verdict, and it gives a direct theft from a user who is never corrupted.

This reduction asks a great deal of the signers. At the sizes of Section 11, the reruns can multiply their expected queries by about $2^{31}$, and some of those queries may be for other bodies that spend the same note. So stateful, one-time and few-time signers are not covered. Even SLH-DSA, which is stateless, is specified for $2^{64}$ signatures per key (FIPS 205). With that cap, (b) adds $2^{-32.6}Q_s$ to the bound, which is weak for one protected user and vacuous for the $2^{35}$ spends of ten years.

## 10. Limits

We give two attacks on our own protocol. Both use the fact that $f$ stays multilinear when we add a line in one variable. A cheater can choose that line to make a false claim true, and then walk the altered polynomial honestly. All that it still needs is for the walk to end at the value in the ciphertext.

For both attacks, let walk 0 be an ordinary walk, and not a sumcheck. Also assume that for the given $x$, valid or not, a prover can pass the checks of $\Pi$ with some claim $(q_0,y_0)$, without reading $ek$, $\rho$ or $c$. This is so when $\Pi$ ends in a sumcheck whose last weight is not zero, since the prover can solve the last check for $y_0$.

### The point must stay secret

**Proposition 13 (not transferable).** A prover that knows one coordinate $z_i$, of $z'$ or of $z''$, at step 4 can be accepted for any $x$, except with probability $`\delta_c+\Pr[q_{0,i}=z_i]`$. So the holder of the key can produce an accepting transcript for any $x$.

*Proof.* Commit to any $f$. After $\Pi$, let $l$ be the line with $`l(q_{0,i})=y_0-f(q_0)`$ and $l(z_i)=0$. Act honestly for $f+l(X_i)$. All the checks pass, and $\mathrm{end}=f(z)$. ∎

So a transcript convinces no third party, and neither would a recursive proof that verified it.

It also follows that a validator loses all soundness if it reuses a revealed $z'$, as a clone or snapshot taken after step 2 would. Keys and points must be drawn afresh after every restore, so the validator must know that it was restored. Using one key with two values of $L$ is just as bad, since it reveals a coordinate of $z''$.

### The square root is attained

Could a better proof remove the square root from Theorem 7? In a field of $p^2$ elements, consider the function $X^p$. No line agrees with it at more than $p$ places. But through any given point of the plane, some line agrees with it at exactly $p$. So a cheater adds $z_1^p$ under the encryption, later picks such a line to repair its claim, and hopes that $z_1$ is one of those places.

**Proposition 14 (the square root is attained).** Let $D=F$ and $n=p^2$. Suppose that the prover can compute an encryption of $f(z)+z_1^p$ that is correct except with probability $\delta_c$, as it can under fully homomorphic encryption. Then for any $x$ and $k$, it can be accepted with probability at least $n^{-1/2}-\delta_c$, while causing a mismatch with probability at most $\delta_c$.

*Proof.* The prover sends that ciphertext. After $\Pi$, put $d=y_0+f(q_0)$ and $`e=d+q_{0,1}^p`$. Put $\psi=e^{1-p}$ if $e\ne 0$, and $\psi=1$ otherwise. Act honestly for $f+l(X_1)$, where $`l(X)=d+\psi(X+q_{0,1})`$. All the checks pass, and $\mathrm{end}=f(z)+l(z_1)$.

With $`w=z_1+q_{0,1}`$, the condition $l(z_1)=z_1^p$ reads $w^p+\psi w=e$. For $e=0$, its solutions are the subfield of $p$ elements. For $e\ne 0$, put $w=w'/e$, and it becomes $(w')^p+w'=e^{p+1}$. The right side is a norm, so it lies in the subfield. The left side is the field trace, which takes each value in the subfield $p$ times. For a fixed $f$, the line $l$ is independent of $z_1$, so the condition holds with probability $p/n$.

The prover learns $z_1$ in the first round of step 5, and stops if the condition fails. Then $\mathrm{end}=\bot$, and the key stays live. ∎

If $\delta_c$ bounds the failure probability for every $z$, the same proof gives $(1-\delta_c)n^{-1/2}$. So if some IND-CPA secure scheme allows this computation, no proof from IND-CPA alone can bring the error of a session much below $2^{-74}$ in a 148-bit field.

A failed attempt looks like a dropped connection, so the cheater can keep trying, and its probability of success grows linearly with the number of windows. One invalid block serves against every validator and, without the block rule, for every retry.

The attack need not use full homomorphism. In the ring of Section 11, $F$ is generated by a 149th root of unity $`\zeta_{149}`$. Since $2^{74}\equiv-1\pmod{149}$, the map $z\mapsto z^p$ is the automorphism $`\zeta_{149}\mapsto\zeta_{149}^{-1}`$, and one switching key for it would be enough. Our $ek$ holds no key for an automorphism that moves $`\zeta_{149}`$, though none of our bounds relies on that.

### Hashes cannot replace the encryption

**Proposition 15 (public-key cryptography is needed).** With $D=F$, a correct $(K,s)$-hiding scheme gives single-server private information retrieval with answers of length $|c|$.

*Proof.* The database is the table of $f$. To read entry $`w\in\{0,1\}^a`$, send $(ek,\rho,w-z)$. The server evaluates the multilinear polynomial $f(X+w-z)$ under the encryption, and the result decrypts to $f(w)$. In $`\mathcal{H}_K`$, the query has the same distribution for all $w$. Apply Lemma 5(c) twice, once for each of the two entries being compared. ∎

[Di Crescenzo, Malkin and Ostrovsky](https://doi.org/10.1007/3-540-45539-6_10) (2000) show that such retrieval, with a short answer, implies oblivious transfer. So by the separation of [Impagliazzo and Rudich](https://doi.org/10.1145/73007.73012) (1989), a scheme with our interface and a short $c$ has no black-box construction from hash functions.

### The proof is not in the block

The chain holds neither our proof nor the wallet proofs, so a server depends on data that cannot be rebuilt from the chain. A validator that joins later needs an archive of the wallet proofs, or a public proof made from time to time. A miner who runs a server can withhold a block's wallet proofs and serve only chosen validators. For the price of one block, this makes validators disagree about the tip of the chain. A majority miner can shut out new validators for good.

## 11. An instance for a block

The protocol is sized here for a block of 7,500 transactions, or 75 seconds' worth at 100 per second, over $F=D=\mathrm{GF}(2^{148})$, where each element occupies 18.5 bytes. The counts, bytes, times and bounds below are computed by [a script](../../code/short-proofs/designated-verifier-argument/figures.py) from the outputs of [the other programs](../../code/short-proofs/designated-verifier-argument).

### The circuit

The wallet proof has the 68 kB shape of [our BLAKE3 proof](blake3-leaf-proof.md#h-parameters-and-measurements), a shape that accommodates 831 hash calls, while a payment uses 681. That makes 513 MB for the block. We size the complete verifier as a circuit of AND gates, in which XORs carry no cost, by counting its operations. This verifier makes 1,143 hash calls, each costing at most 12,288 gates. It further computes up to 186,048 products in $\mathrm{GF}(2^{192})$. All except 10,176 of them go to evaluating the wallet circuit's matrices, with a single product for every row and every column that the shape permits, because multiplying by a constant is linear. By evaluation at 47 points of $\mathrm{GF}(256)$, one product uses [1,269 gates](../../code/short-proofs/designated-verifier-argument/product_gates.py).

Another 2 million gates check equations, for a total of $2.5\cdot 10^8$ gates. Accordingly, each transaction receives a dedicated *copy* of a circuit with $2^{28}$ gates and $2^{21}$ elements of the trace, each holding 148 bits. When there are $2^{13}$ copies, the trace has $a=34$ variables and the gates have $\mathsf{n}=41$. Each block carries the cost of this full shape. A circuit twice as large would put 130 more bytes on the download and 1.7 kB more on the upload, and the server would do twice the work.

### The inner protocol

Constraints speak of bits, and the trace holds field elements. A *zero check*, which is a sumcheck that every gate holds, reduces the circuit to one linear claim about bits. Eight [skew rounds](packed-bit-rounds.md#a-twisted-sums-and-skew-rounds) turn that into a linear claim about elements, and a last sumcheck reduces it to one value of $h$. The symbols introduced here are local to this part.

Let $\mathrm{Fr}(y)=y^2$ and $`\mathrm{eq}(z,w)=\prod_i(1+z_i+w_i)`$, and let a tilde mark a multilinear extension. Fix a basis $`\omega_1,\ldots,\omega_{148}`$ of $F$ over $`\mathbb{F}_2`$ and its dual basis under the trace, so that bit $i$ of $y$ is $`y_{(i)}=\sum_{l<148}\mathrm{Fr}^l(\omega_i^{*}y)`$. An entry of the trace is named by $(u,m)$ and a gate by $(\iota,m)$, where $m$ is the copy. The statement $x$ gives a bit vector $x_m$ for each copy, which is a constant 1 followed by the public input of the $m$-th wallet proof, or zero if the copy is unused. For fixed binary matrices $`M_{\tau}`$ and $`M'_{\tau}`$, the three sides of a gate are

```math
\mathsf{v}_{\tau}(\iota,m)=\sum_{u,i}M_{\tau}[\iota;u,i]\,h(u,m)_{(i)}+\sum_jM'_{\tau}[\iota;j]\,x_m[j],\qquad\tau=1,2,3,
```

and $h$ is valid if $`\mathsf{v}_1\mathsf{v}_2=\mathsf{v}_3`$ at every gate. The protocol $\Pi_0$ keeps a running claim $\mathsf{C}$, which starts at 0. All challenges are uniform in $F$.

1. *The point.* Draw $`\mathsf{r}_1,\ldots,\mathsf{r}_{\mathsf{n}}`$ as $\mathsf{n}$ separate challenges, each after an empty message.
2. *Zero check.* For $i=1,\ldots,\mathsf{n}$, let $`g(Y)=\sum_w\mathrm{eq}(\mathsf{r}_{>i},w)(\tilde{\mathsf{v}}_1\tilde{\mathsf{v}}_2+\tilde{\mathsf{v}}_3)(\mathsf{s}_{<i},Y,w)`$. $P$ sends its coefficients $g_1$ and $g_2$, and receives $`\mathsf{s}_i`$. Add $`(\mathsf{r}_i+\mathsf{s}_i)g_1+(\mathsf{r}_i+\mathsf{s}_i^2)g_2`$ to $\mathsf{C}$.
3. *One claim about bits.* $P$ sends $`\hat{\mathsf{v}}_{\tau}=\tilde{\mathsf{v}}_{\tau}(\mathsf{s})`$ for $\tau=1,2$, and receives $\mathsf{e}$. Put $`\hat{\mathsf{v}}_3=\mathsf{C}+\hat{\mathsf{v}}_1\hat{\mathsf{v}}_2`$, and split $\mathsf{s}=(\mathsf{s}',\mathsf{s}'')$ into the variables of $\iota$ and of $m$. Let $`\mathsf{w}[u,i]=\sum_{\tau,\iota}\mathsf{e}^{\tau-1}\mathrm{eq}(\mathsf{s}',\iota)M_{\tau}[\iota;u,i]`$, and define $\mathsf{w}'[j]$ from the $`M'_{\tau}`$ in the same way. Set $`\mathsf{C}=\sum_{\tau}\mathsf{e}^{\tau-1}\hat{\mathsf{v}}_{\tau}+\sum_{m,j}\mathrm{eq}(\mathsf{s}'',m)\mathsf{w}'[j]x_m[j]`$. The claim is now $`\mathsf{C}=\sum_{l<256}\mathrm{Fr}^l(U_l)`$, where $U_l=0$ for $l\ge 148$ and otherwise $`U_l=\sum_{u,m}A_l(u,m)h(u,m)`$ with $`A_l(u,m)=\sum_i\omega_i^{*}\,\mathrm{Fr}^{-l}(\mathrm{eq}(\mathsf{s}'',m)\mathsf{w}[u,i])`$.
4. *Skew rounds.* For $j=0,\ldots,7$, $P$ sends $`Y=\sum_l\mathrm{Fr}^{2^{j+1}l}(U_{2l+1})`$ and receives $`\mathsf{t}_j`$. Add $`\mathrm{Fr}^{2^j}(Y)+\mathsf{t}_jY`$ to $\mathsf{C}$, and replace the table $U$ by $`l\mapsto U_{2l}+\mathrm{Fr}^{-2^{j+1}l}(\mathsf{t}_j)U_{2l+1}`$. The claim ends as $\mathsf{C}=\sum_wA(w)h(w)$, with $`A=\sum_{l<148}\mathsf{p}_lA_l`$. Here $`\mathsf{p}_l`$ is the product of $`\mathrm{Fr}^{-l_{>j}}(\mathsf{t}_j)`$ over the binary digits $l_j=1$, and $`l_{>j}`$ is $l$ with digits $0$ to $j$ cleared.
5. *Last sumcheck.* For $i=1,\ldots,a$, let $`g(Y)=\sum_w(\tilde{A}h)(q_{0,<i},Y,w)`$. $P$ sends $g_0$ and $g_2$, and receives $`q_{0,i}`$. Replace $\mathsf{C}$ by $`g_0+q_{0,i}(\mathsf{C}+g_2)+q_{0,i}^2g_2`$. Then $P$ sends $y_0=h(q_0)$, and $V$ checks that $`\tilde{A}(q_0)y_0=\mathsf{C}`$.

**Proposition 16 (the inner protocol).** $\Pi_0$ is complete, sends $2\mathsf{n}+2a+11$ elements, and has round-by-round error $\varepsilon_r=2/|F|$.

*Proof.* Fix $x$ and $h$. After $i$ challenges of step 1, call the transcript doomed if $`S(\mathsf{r}_{\le i},\cdot)\ne 0`$ as a polynomial, where $`S(Z)=\sum_w\mathrm{eq}(Z,w)(\mathsf{v}_1\mathsf{v}_2+\mathsf{v}_3)(w)`$. This $S$ is multilinear, and it is nonzero exactly when $h$ is invalid. Some coefficient of it in the remaining variables is then a nonzero line in the next one, so each $`\mathsf{r}_i`$ makes it vanish with probability at most $1/|F|$.

From then on, call the transcript doomed if the running claim is false for $h$. After $i$ rounds of step 2 that claim is $`\mathsf{C}=\sum_w\mathrm{eq}(\mathsf{r}_{>i},w)(\tilde{\mathsf{v}}_1\tilde{\mathsf{v}}_2+\tilde{\mathsf{v}}_3)(\mathsf{s}_{\le i},w)`$, which for $i=0$ says that $S(\mathsf{r})=0$. The rounds of steps 2 and 5 are the weighted and plain rounds of Lemma 2 on [the page on skew rounds](packed-bit-rounds.md#sumcheck-rounds), so a true claim stays true under honest messages, and a false one becomes true for at most two challenges. In step 3, a false claim makes some $`\hat{\mathsf{v}}_{\tau}\ne\tilde{\mathsf{v}}_{\tau}(\mathsf{s})`$, and the three errors cancel for at most two values of $\mathsf{e}$. The new form of the claim follows by writing each bit as a sum of conjugates, and $`\mathsf{w}\,\mathrm{Fr}^l(y)=\mathrm{Fr}^l(\mathrm{Fr}^{-l}(\mathsf{w})\,y)`$. Each round of step 4 is a single round of Theorem 1 of that page, on the list $`(\mathrm{Fr},\mathrm{Fr}^2,\ldots,\mathrm{Fr}^{128})`$ with all twists 1, and has error $1/|F|$. If the transcript is doomed after the last challenge, then $`\mathsf{C}\ne\tilde{A}(q_0)h(q_0)`$, so the check fails or $y_0\ne h(q_0)$. The messages number $2\mathsf{n}$, 2, 8 and $2a+1$. ∎

That is 161 elements here. In the sumcheck variant of Section 2, walk 0 takes the place of step 5. [A program](../../code/short-proofs/designated-verifier-argument/session.py) runs $\Pi_0$, the walks and the table over the true field on a small circuit. It accepts honest servers, refuses false gates and altered messages, and is fooled as in Proposition 13.

The validator needs $\tilde{A}(q_0)$, and one copy of the circuit is enough. With $q_0=(q',q'')$ split as $(u,m)$, it is $`\sum_{u,i}\mathrm{eq}(q',u)\,\omega_i^{*}\,\mathsf{L}(\mathsf{w}[u,i])`$ for the $`\mathbb{F}_2`$-linear map $`\mathsf{L}(y)=\sum_{l<148}\mathsf{p}_l\,\mathrm{eq}(\mathrm{Fr}^{-l}(\mathsf{s}''),q'')\,\mathrm{Fr}^{-l}(y)`$. Collecting the weights bit by bit leaves one product for each witness bit of a copy, and 148 applications of $\mathsf{L}$.

### The encryption

The ring $`\mathbb{Z}[\zeta_{149}]\otimes\mathbb{Z}[X]/(X^{64}+1)`$ has dimension 9,472. Since the order of 2 modulo 149 is 148, reducing modulo 2 turns this ring into $\mathrm{GF}(2^{148})[X]/(X^{64}+1)$, and a single plaintext carries 64 entries of the trace. Ciphertexts have the form used by [Brakerski](https://eprint.iacr.org/2012/078) and by [Fan and Vercauteren](https://eprint.iacr.org/2012/144). The plaintext modulus is 2, and the moduli are powers of two. Because every key switch moves to a new secret, there are $K=10$ secrets $`s_1,\ldots,s_{10}`$. Lemma 5(b) applies here, together with Proposition 9(c) when the uniform halves are derived from seeds.

The server must compute $f(z)=\sum_w\mathrm{eq}(z,w)f(w)$, where $w$ ranges over $`\{0,1\}^a`$ and $\mathrm{eq}(z,w)=\prod_i(1+z_i+w_i)$. The 34 variables are divided as $16+12+6$, and we write $`z=(z_{\mathrm{lo}},z_{\mathrm{mid}},z_{\mathrm{hi}})`$, with $L=3$. This arranges the trace as a matrix of plaintexts with 4,096 rows and 65,536 columns. The server multiplies that matrix on each side by a vector of encrypted weights, and we refer to these weights as *selectors*.

1. *Unpack.* Under $s_1$ and modulo $2^{98}$, the ciphertext $\rho$ carries coordinate $i$ of $z'$ in the coefficient of $X^i$. Of its second half, only those 31 coefficients are transmitted, with their 7 low bits dropped. Three steps isolate the coordinates under $s_4$ and modulo $2^{100}$, and each of these steps is a sum over four automorphisms of $X$.
2. *Expand.* Encryptions of $`\mathrm{eq}(z_{\mathrm{lo}},w)`$ are multiplied out for the columns, and encryptions of $`\mathrm{eq}(z_{\mathrm{mid}},w)\sum_j\mathrm{eq}(z_{\mathrm{hi}},j)X^{-j}`$ for the rows. The sum over $j$ collects the 64 entries of a plaintext into its constant coefficient. Because the factor depending on $z''$ is one ciphertext in $ek$, every selector is a product of 16 factors, of depth 4. Every level uses up about 13 bits. The moduli successively become 85, 72, 59 and 46 bits, under $s_5$ to $s_8$.
3. *Scan.* The matrix is multiplied by the column selectors. Every trace bit is lifted to an integer carrying a random sign, which keeps the noise independent of patterns in $f$. Once each plaintext has been Fourier-transformed, this step is a floating-point matrix product, carried out in a single pass for the entire cohort.
4. *Fold.* The 4,096 results are combined with the row selectors in an inner product, ciphertext by ciphertext, and a single rescale follows.
5. *Shrink.* A key switch moves to $s_9$, of rank 16 over $`\mathbb{Z}[\zeta_{149}]`$. A second key switch carries the constant coefficient to a Module-LWE key $`s_{10}`$ with rank 6 and modulus $2^{14}$. After the two halves are rounded to 9 and 3 bits per coefficient, 1,055 bytes remain. With respect to the basis $\zeta,\ldots,\zeta^{148}$, the coefficients have one part of their error in common, namely that of $\zeta^0$. $\mathrm{Dec}$ estimates this part and removes it before rounding.

In [a full-size run](../../code/short-proofs/designated-verifier-argument/eval_full.out) on a random trace of $2^{34}$ elements, [the implementation](../../code/short-proofs/designated-verifier-argument/eval.c) decrypts to $f(z)$. The noise measures $2^{6.3}$ in the selectors, $2^{20.4}$ after the scan and $2^{38.6}$ after the fold, compared with a modulus of $2^{46}$. Each of 5,000 shrinks with newly drawn keys $`s_9,s_{10}`$ decrypts correctly. Just before the final rounding, the error's standard deviation is 0.022 of the modulus, and the allowance is 0.25. Treating these errors as Gaussian, and the rounding error as uniform within $\pm 1/16$ of the modulus, we estimate $\delta_c\approx 2^{-54}$ from this deviation. From the widest error observed in any single shrink, we estimate $2^{-34}$. The bulk of that error originates in the shrink itself. [Smaller runs](../../code/short-proofs/designated-verifier-argument/eval.out) show that a trace repeating a single heavy entry produces the same noise as a random trace.

We choose parameters for the secrets according to [their BKZ block sizes](../../code/short-proofs/designated-verifier-argument/block_sizes.out) under the [core-SVP estimate](../../conventions.md#lattices). The first nine secrets are ternary. Their errors have deviation 3.2, but we treat those errors as though they were as narrow as the ternary secrets. Among these nine, the smallest block size, 628, belongs to the keys at the largest modulus, $2^{156}$. For the last key, both secret and error come from a rounded Gaussian with deviation 1.1. Its block size of 624 matches that of the LWE problem in ML-DSA-65.

Lemma 5(b) asks for security at the number of samples used. A key publishes eight ring samples under each of $s_2$ and $s_3$, nine under $s_4$, four under $s_5$, two under each of $s_6$ to $s_8$, seven under $s_9$, and 96 samples over $`\mathbb{Z}[\zeta_{149}]`$ under $`s_{10}`$. Under $s_1$ each session shows 4,588 rounded coefficients, so $2^{16}$ sessions show $2^{28.2}$. The estimate is for the primal attack with up to four samples for each coefficient of the secret, and further samples do not lower these block sizes. It leaves out the [algorithms for many samples](../../conventions.md#the-two-formulas).

### Bytes

An encrypted coordinate of $z'$ takes $148\cdot 91$ bits. Seeds replace the uniform halves of $\rho$ and of the keys, bringing the keys for every new server, honest or not, down to 6.4 MB. Counting 180 bytes for a path in a tree of 32 nonces, we get a download, in bytes, of

```math
|c|+180+18.5\Big(161+k+(k+1)\frac{a-L}{b}(2^b-1)+2^L-k-1\Big),
```

delivered in $(a-L)/b+1$ round trips. Every variant below has $k=2$. The seed, the nonce and the 0.6 kB that reveal $z'$ are counted in the upload.

| Variant | Download, kB | Round trips | Upload per session, kB | Statistical error per slot |
| --- | --- | --- | --- | --- |
| $b=1$, $L=3$ | 6.1 | 32 | 53 | $2^{-63.9}$ |
| $b=2$, $L=4$ | 7.0 | 16 | 51 | $2^{-63.9}$ |
| $b=3$, $L=4$ | 8.4 | 11 | 51 | $2^{-63.9}$ |
| No random oracle, $b=1$, $L=3$ | 4.4 | 82 | 171 | $2^{-63.3}$ |

The first three rows draw on all three parts of Proposition 9. The last row is the sumcheck variant, in which the validator picks the challenges itself. That variant draws $\mathsf{r}$ in a single step, and both $\mathsf{r}$ and $\mathsf{s}$ come from the subfield of 74 bits, which cuts the zero check's messages in half. The inner error, $3\mathsf{n}/2^{74}+10/|F|$, is part of its error. The server then has to repeat the inner protocol for every validator, and in the absence of seeds the keys double to 12.9 MB.

Switching to the field of 292 bits obtained from $`\zeta_{293}`$ would put the statistical term of the first row at $2^{-136}$, and the field elements at 9.4 kB, with $a=33$. That size leaves out the encryption, which we size only for the 148-bit field. The hiding term does not shrink with the field. With $K=10$ and $2^{42}$ cycles per window, as below, it is $2^{92-s}$ per slot in both fields, which reaches $2^{-136}$ only near $s=228$.

The alternative that suggests itself is a single non-recursive hash-based proof. For one opening of $2^{30}$ elements of 64 bits, [the WHIR paper](https://eprint.iacr.org/2024/1586) reports 250–370 kB (in its Table 5, at 128-bit security, with the Johnson bound and rate 1/4 or 1/2). Those $2^{36}$ bits are about the size of the hash calls alone in our trace. The comparison is rough in both directions. The whole trace has $2^{41.2}$ bits, and their figure has no inner protocol. But it is for 128 bits, of which spot checks supply about 100 and proof of work the rest, so an interactive opening with error $2^{-64}$ would need about two thirds as many checks.

A non-recursive proof is public and can be kept. Extraction from it also works without rewinding, even when the oracle is quantum, as in [our bounds for one hash-based proof](../quantum-proofs/one-layer-fold-quantum.md). Proofs of proofs are far shorter. For a block of this size, [our layered proofs](recursive-backend-block-proof.md#2-setting-and-measurements) take 15.6 to 23.6 kB in their main forms, at the price of five to nine heuristic steps. Using curves, [Tachyon would spend](../../code/shared/tachyon-sizes) 89 kB on five public proofs of 17.7 kB, each covering up to 1,820 transactions.

Under any of these options, the bodies make up most of the download. Assuming bodies of 0.35 kB, the size of [a body without curve data](../wallets/file-keeping-wallet.md#beside-tachyon), they total 2.6 MB, and at 0.95 kB for Tachyon's, with three new notes and the transaction id, they total 7.1 MB. That caps our saving over the non-recursive hash-based proof at about 12%.

### Time

The table scales [measured times](../../code/short-proofs/designated-verifier-argument/times.out), taken on one core of a Xeon Platinum 8375C, up to a block and a cohort of 32. The [kernels](../../code/short-proofs/designated-verifier-argument/kernels.c) were run on synthetic data. The figures exclude the work of receiving the wallet proofs and generating the trace.

| Work | Core-seconds per validator and block | Basis |
| --- | --- | --- |
| Unpack and expand | 205 | 69,632 selectors, at 2.9 ms in the last level |
| Transforms, shared | 275 | $2^{28}$ of them, at 33 µs |
| Scan | 305 | 1.1 µs per plaintext and validator |
| Fold and shrink | 1 | 0.19 ms per row |
| Inner protocol, shared | 244 | 3.1 ns per gate for the zero check, and counted operations for the rest |
| Walks | 222 | Three passes over the trace, at 4.3 ns per element |
| Total | 1,252 | |

Keeping pace with the blocks therefore calls for roughly 530 cores per cohort, along with several terabytes of memory to hold the zero-check tables. Only the unpacking and expansion can be done before the block is known, so a server that just keeps pace answers late by about its own computing time per block, plus the round trips. Verifying the wallet proofs directly runs at [2.2 ms per proof](../../code/short-proofs/designated-verifier-argument/times.out) on the same core, which amounts to 16 core-seconds. The validator performs one decryption and evaluates $\tilde{A}(q_0)$. Without exploiting any further structure of the circuit, this requires $4.2\cdot 2^{28}$ products (11 core-seconds), plus one addition in $F$ for every XOR of one copy.

### The bounds

These figures are for classical attackers. By "137 bits" we mean that a term of our bound reaches 1 at $2^{137}$ queries or steps. In the tables of this section, error terms are rounded up and bits are rounded down.

**The statistical term.** Take $\theta_0=32/\sqrt{|F|}=2^{-69}$, so that $\theta_0+\nu=2^{-68}$. With $k=2$ and $\xi=2$, we have $4\kappa=2^{-64.0}$, and the statistical term is $2^{-63.9}$ per slot. A single test walk would give only $2^{-41}$.

**The oracle terms.** With $\varepsilon_r=2/|F|$, Proposition 9(a) contributes a Fiat–Shamir term of $`M_0Q\,2^{-144.9}`$, and about $8.4M_0Q^2/2^{288}$ for the hash tree. With $M_0=2^7$ keys, these give 137 and 138 bits. With 256-bit nonces and tree values, the tree would give 122 bits. The seeds add $2^{-233}Q$.

These figures use the serial rule. Without it we know only that $\bar{Q}(\sigma_j)\le Q$, so $S=2^{23}$ takes the place of $M_0$, and 137 and 138 fall to 121 and 130. The figures also need a hash for $G$ that acts as an oracle beyond $2^{128}$ queries, such as SHAKE256, whose capacity is 512 bits. BLAKE3 would not do. Its 256-bit chaining values collide after about $2^{128}$ calls, and the circuit of $R$ computes it, whereas $R$ may call no oracle.

**A ten-year lifetime.** At one session per block, a decade amounts to $S_0=2^{22}$ sessions. The table sets out the cost of giving up keys early. Everything below uses its first row, where $M_0=2^7$ and $S=2^{23}$.

| Keys given up early, $f_0$ | Sessions per key, $S_1$ | Statistical term | Fiat–Shamir term, bits | Keys uploaded per block, kB |
| --- | --- | --- | --- | --- |
| 63 | $2^{16}$ | $2^{-40.9}$ | 137 | 0.2 |
| 520 (weekly) | $2^{16}$ | $2^{-38.7}$ | 135 | 0.9 |
| 520 (weekly) | $2^{10}$ | $2^{-41.7}$ | 132 | 7.0 |
| One per block | $2^{16}$ | $2^{-25.9}$ | 122 | 6,400 |

**Hiding term.** In Theorem 8(a), $\sum_jt_j/2^s$ carries a factor of $4\cdot 10^2\cdot 3\cdot 2^{34}\ln 2^{69}=2^{49.8}$, while the factor on $t/2^s$ is only $4K^2S=2^{31.6}$. The result is $s-73$ bits in general, or $s-50$ in the constant-rate model with $\phi\le 1/2$. If an attacker spends per window as much as an honest server, about $2^{42}$ cycles, then $\sum_jt_j\approx 2^{65}$ and the hiding term equals $2^{115-s}$. This drops to the level of the first row's statistical term, $2^{-40.9}$, near $s=156$.

Lemma 5(b) requires $s$ bits from each of the $K$ lattice problems. We keep $s$ as a free parameter and note that the weakest of those problems has a classical core-SVP cost of $2^{182}$. The proofs need this security against long tests, whose memory the definition of Section 1 bounds only through their time. The longest test of Theorem 8 makes $T(\theta_0)=2^{104.6}$ reruns and stores as many samples, and at $2^{42}$ cycles per window it runs for $2^{146.6}$ cycles. The longest test of Theorem 11 makes $2^{115.3}$ runs.

**The ledger.** The side conditions of Theorems 8(b) and 11 hold, with margins of $2^{15}$ and $2^{62}$. Corollary 10 loses $\log_2(12N)=37.6$ bits. So an unaggregated ledger with $\lambda=128$ gives a term of 90 bits, which is added to those above. A keyed hash costs 5 bits more at $\eta_0=2^{-40}$. The time $t$ covers the whole game, honest work included. At $2^{42}$ cycles for each of the $2^{22}$ sessions, $t=2^{64}$ and the term of 90 bits is $2^{-26.4}$, well above the statistical term. It falls below $2^{-40.9}$ only from $\lambda=143$.

For theft, a wallet proof fills $N'=3701$ elements, so $N_1=2^{16.9}$, and $U=7500$. Corollary 12 loses 33.4 bits, which gives a term of $2^{-30.6}$ at $t=2^{64}$ and $\lambda=128$. The statistical term is again about $2^{-64}$ per slot. The factor of $\sum_jt_j/2^s$ in the hiding term rises from $2^{49.8}$ to $2^{60.5}$. The attacker chooses $x$, so these figures need $V$ to refuse a block of more than $U$ bodies. At the 8,192 that the shape holds, the loss and the factor grow by 0.13 and 0.25 bits. The longest wallet proof, of 69,904 bytes, adds 0.03 bits to both.

## 12. Related work

The commitment comes from AntMan, by [Weng et al.](https://eprint.iacr.org/2022/566), and the closest work to ours is Wasp, in which [Guo et al.](https://eprint.iacr.org/2026/1988) open it at arbitrary points, with a reported proof of 121 kB for one opening. Their Lemma 2 already takes the step from IND-CPA to a point that is independent of the prover. Both works encrypt the powers of the point, so their keys grow linearly with the degree. The linear commitments of [Ishai, Kushilevitz and Ostrovsky](https://doi.org/10.1109/ccc.2007.10) (2007), which [Setty et al.](https://eprint.iacr.org/2012/598) develop, likewise encrypt a query as long as the committed vector. [Bitansky and Chiesa](https://eprint.iacr.org/2012/461) extend such commitments to all polynomial-time functions, from fully homomorphic encryption alone (their Theorem 2). Unlike ours, their commitment fixes one function. It is opened by evaluating the function on many ciphertexts, under two layers of encryption, and it is checked by comparing ciphertexts where we compare plaintexts.

A secret point with its value serves as a commitment in the streaming delegation of [Chung, Kalai, Liu and Raz](https://eprint.iacr.org/2011/273), and for streaming verifiers such as [Thaler's](https://eprint.iacr.org/2013/351). [Kalai and Raz](https://doi.org/10.1007/978-3-540-70583-3_44) (2008) introduce interactive PCPs, whose verifier can, like ours, make do with one query to the proof. [Chung, Kalai and Vadhan](https://eprint.iacr.org/2010/241) discuss the danger of public rejections, which our key rule answers, and [Fauzi, Hovd and Raddum](https://eprint.iacr.org/2021/1624) show how decryption oracles reveal the keys of homomorphic schemes.

Our walks borrow from hash-based proofs, which tie a polynomial down by its value at a random point, and then fold and check. Examples are the work of [Arnon, Chiesa and Yogev](https://eprint.iacr.org/2023/1062), the DEEP commitments of [Szepieniec](https://eprint.iacr.org/2024/1752), and WHIR. [Ben-Sasson, Goldberg, Kopparty and Saraf](https://eprint.iacr.org/2019/336) use their count of triples (see Lemma 3) to prove proximity gaps for all linear codes. These hold up to a radius that [Gao, Kan and Li](https://eprint.iacr.org/2024/1810) study and [Kominers, Thaler and Zheng](https://eprint.iacr.org/2026/1894) show to be tight in that generality.

Lattices also give non-interactive designated-verifier proofs, with no upload per proof. [Ishai, Su and Wu](https://eprint.iacr.org/2021/977) reach 16 kB for $2^{20}$ constraints. For $2^{16}$ constraints, [Steinfeld et al.](https://eprint.iacr.org/2022/1690) reach 5.6 kB, and [Kume, Steinfeld, Sakzad and Yassi](https://eprint.iacr.org/2026/1639) reach 4.2 kB. These assume that the encryption is *linear-only*, so that an attacker can compute only linear functions under it. Their keys take 0.5 to 5 GB, and grow with the statement. Among public lattice proofs, [Beullens and Seiler](https://eprint.iacr.org/2022/1341) prove $2^{20}$ constraints in 58 kB, with a linear-time verifier, and [Nguyen and Seiler](https://eprint.iacr.org/2024/1293) prove one evaluation at degree $2^{30}$ in 53 kB. All these sizes are for other relations than ours.
