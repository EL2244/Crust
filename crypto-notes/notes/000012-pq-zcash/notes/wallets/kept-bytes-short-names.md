# Lower bounds on the bytes a ledger keeps and on the length of private names

A user who has lost everything but a seed phrase expects to get their money back. So however much validators [prune](../../05-sets.md), something has to be kept for that seed to read, for as long as its owner might return. How little can that be? We prove lower bounds on the *kept data*, meaning everything that anyone retains, on chain or in an archive. For a payment between strangers whose privacy rests on hashes alone, the bound is about 25 bytes at our parameters. We then ask how far prearranged channels, collateral and short names could help.

## The idea: a paid seed and its twin

Suppose that there are only 1,024 possible seeds, that one of them is chosen at random and paid, and that the ledger keeps eight bits about the payment. Eight bits take 256 values, so on average at least four seeds would have left the same bits behind. Each of them must be able to collect the money from those bits, since each might have been the payee. Someone who picks a seed at random and runs the honest recovery program therefore collects with probability at least $1/256$.

Call that second seed the payee's *twin*: it is drawn in the same way, but independently of the payment. If the twin is to collect with probability at most $2^{-\Lambda}$, the kept data must hold about $\Lambda$ bits of information about the payee's seed. Different payees have independent seeds, so they cannot share those bits, and $k$ payments need $k$ times as many. This is the lower bound of [Carter et al.](https://doi.org/10.1145/800133.804332) for Bloom filters (STOC 1978, restated by [Naor and Yogev](https://eprint.iacr.org/2015/543)), in a setting where a false positive creates money.

The payee must also learn how much it was paid. With $\Lambda=128$ and a 40-bit value, that makes 168 bits, or 21 bytes. We call this the *credit term*.

The payer has the opposite problem. Restored from its seed, it must find that it has less than before, while a payer who did nothing must not. If payer and payee are *strangers*, who share no secret, then their seeds are independent too, and a *debit term* adds to the credit term. This one is harder to prove, since earlier payments may already determine the payer's seed, leaving no information to count. Theorem 7 gets it from privacy instead. If the payer's message looks like a dummy made from fresh randomness, then whoever compresses the ledger cannot tell which it has, and must keep bits of the dummy as well. That argument is lossy, and at our parameters it gives four to five bytes.

## What the bounds come to

A design might hope to do better by making a false positive affordable. A payer could set money aside in advance for a few payees, in *prearranged channels*, so that a false credit costs that payer something but creates nothing (Section C). Or there could be collateral. For instance, the ledger could withhold each payee's largest receipt, so that one false receipt earns nothing (Section D). Both ideas lower the bound, by promising users less.

The table gives the bounds in bytes per payment, at two loads. The load matters through the number of payments that we count together. We take two months' worth, which is $2^{29}$ and $2^{38}$ payments, or about a year's worth for channels. Here and below, figures are for 128-bit security against classical queries; only Lemma 13 considers quantum ones.

| Setting | Theorem | 100 payments per second | 50,000 payments per second |
|-|-|-|-|
| Strangers, hidden 40-bit values: credit and debit terms | 7 | 25.4 | 24.7 |
| Strangers, hidden 40-bit values: credit term | 7 | 20.6 | 20.6 |
| Strangers, visible values: credit term | 6(iii) | 18.7 | 17.6 |
| 64 channels, the payer reads two 256-bit words | 8(a) | 14.0–15.5 | 13.7–15.3 |
| 64 channels, the payer reads any amount | 8(b) | 10.4 | 9.2 |
| One receipt withheld, hidden 40-bit values | 9(a) | 13.1 | 13.1 |
| One receipt withheld, visible values | 9(a) | 11.0 | 9.9 |

The credit term is 20.6 bytes rather than 21 because the proof for hidden values loses three bits. The rows for visible values and for channels use values small enough that all the payments together fit in the coin supply. The rows for channels are for a payer who keeps a private record of them, longer than a seed can hold. There we assume $\Lambda$ between 108 and 122, and let an idle payer be wrongly charged with probability $2^{-64}$.

Section H gives all the parameters. The debit term is for a payer who is hidden even from the payee, and a payee who sends nothing but an address. It uses assumed counts of honest hash queries, and supposes that $Q$ queries break privacy with advantage at most $Q^2/2^{256}$. With much larger honest counts it can vanish, and it does not apply when the payer's privacy rests on a public key.

The figures for strangers and for withholding take the cheapest possible restore. A slow restore slows down anyone who tries seeds, so the ledger may keep less. Scanning a year of records lowers the bounds for strangers by at least 4 and 5.1 bytes at the two loads, and $2^{32}$ hashes of key stretching lower the first row by 6.6 bytes.

None of our designs gets down to these bounds. For comparison, [the thin ledger](../systems/thin-ledger.md), an account ledger that stores one debit and one credit per payment, [keeps](../../code/systems/thin-ledger/sizes.py) 79.7 and 80.3 bytes after pruning, apart from memos and the key exchange when two parties first meet. Whether it fits the model of Theorem 7 is open (Section H).

Another way to save bytes is to replace a 256-bit identifier by a short *name*, such as a position in a table. Holders who share a crowded space of names must coordinate to avoid collisions, and the helpers who coordinate them tend to learn who has which.

Suppose that the helpers pool their views, and know which holder they are talking to. In a crowded space, hiding names from them implies key agreement (Theorem 14). To hide names by hashes alone, $2^{32}$ and $2^{41}$ holders need at least 57.5 and 62 bits each, at a collision rate of $2^{-40}$, the privacy level above and assumed counts of honest queries. To hide them statistically, they need 70 and 79.

Servers that do not all collude could instead deal names like cards. But if two possibly corrupt coalitions cover all the servers, then dealing from a crowded space uniformly and privately, with some names left over, implies oblivious transfer (Theorem 15).

## A. Notation and tools

Logarithms are base 2 unless written $\ln$. We write $H$, $I$ and $\mathrm{KL}$ for entropy, mutual information and relative entropy, and $\mathrm{TV}$ for total variation distance. The binary entropy is $h_0(x)=-x\log x-(1-x)\log(1-x)$, and we put $h(x)=h_0(\min(x,1/2))$, which is nondecreasing and at most 1. A variable *has $S$ bits* if it takes values in a set of size $2^S$, and $`[n]=\{1,\ldots,n\}`$. Spaces are finite. The security level is $\lambda$. The notation of Section B's game carries over to later sections, and other letters are local.

We use three models.

- In the *statistical model*, $\delta$-close means $\mathrm{TV}\le\delta$, and any oracle is public in its entirety.
- In the *oracle model*, all parties share a uniform function $O$ on a finite domain, and honest parties are classical. Two distributions are $\delta(Q)$-close if no distinguisher with $Q$ classical queries and unlimited computation has advantage above $\delta(Q)$.
- In the *standard model*, honest parties and distinguishers run in polynomial time.

### From a test to a number of bits

Each bound in Theorems 6 to 9 takes two steps. The first divides the kept data among the payments. If $X_1,\ldots,X_k$ are independent given $Z$, and $J$ is uniform in $[k]$ and independent of everything, then

```math
k\,I(Y;X_J\mid Z,J)=\sum_jI(Y;X_j\mid Z)\le I(Y;X_1,\ldots,X_k\mid Z)\le H(Y).
```

So it is enough to show that the kept data hold many bits about one random payment. The second step does that by exhibiting a test, such as "does this seed collect?", which passes when the secret and the data belong together and fails when they are drawn apart.

**Lemma 1 (test).** Let a randomized test read $(X,Y,Z)$. Suppose that it passes with probability at least $1-x$ under the joint distribution, and with probability at most $y\in(0,1]$ under the *product distribution* $`P_ZP_{X\mid Z}P_{Y\mid Z}`$. Then

```math
I(X;Y\mid Z)\ge(1-x)\log\frac{1}{y}-h(x).
```

*Proof.* $I(X;Y\mid Z)$ is the relative entropy of the joint distribution to the product distribution. Let $a\ge 1-x$ and $c\le y$ be the true pass probabilities. Data processing gives

```math
I(X;Y\mid Z)\ge a\log\frac{a}{c}+(1-a)\log\frac{1-a}{1-c}\ge a\log\frac{1}{c}-h_0(1-a).
```

Now $a\log\frac{1}{c}\ge(1-x)\log\frac{1}{y}$ and $h_0(1-a)\le h(x)$. ∎

### From many tries to one

If an attacker with $R$ tries succeeds with probability at most $\rho$, we would like to say that one try succeeds with probability about $\rho/R$ at most. That can fail when all the tries face the same ledger, because a rare bad ledger may let all of them succeed together. It becomes true once the bad ledgers are set aside. In the lemma, $x$ stands for the probability that one try succeeds on a given ledger.

**Lemma 2 (truncation).** Let $x$ be a random number in $[0,1]$, let $R\ge 1$ be an integer, and let $\mathrm{E}[1-(1-x)^R]\le\rho$. Then $\Pr[x>1/R]\le 2\rho$ and $`\mathrm{E}[x\cdot\mathbf{1}_{x\le 1/R}]\le 2\rho/R`$.

*Proof.* By concavity of $1-e^{-t}$ on $[0,1]$,

```math
1-(1-x)^R\ge 1-e^{-Rx}\ge(1-1/e)\min(1,Rx)\ge\tfrac{1}{2}\min(1,Rx).
```

Both $\Pr[x>1/R]$ and $`R\,\mathrm{E}[x\cdot\mathbf{1}_{x\le 1/R}]`$ are at most $\mathrm{E}\min(1,Rx)\le 2\rho$. ∎

### Standing in for a client without its secret

The remaining two lemmas serve the oracle model, and can wait until Theorem 7.

A client sends a message, the rest of the world processes it, and the client comes back to read the result with its secret. We want to predict what it will read, knowing only the message and the result. With unlimited computation, we can sample a fake secret that is consistent with the message, together with fake oracle answers that explain it. The fake goes wrong only if the real or the fake client's private queries meet a later query. So we first learn the true answer at every point that the client is likely to have queried. This is the learner that [Barak and Mahmoody](https://eprint.iacr.org/2008/032) use in their tight bound on key agreement from a random oracle.

The *real run* has three phases.

1. The client's first phase $B_1^O$ outputs $m$. Its view $W$ consists of its randomness and a query set $Q_W$ with the answers. The output contains a table $L_0$ of some of these query–answer pairs, and at most $q_1\ge 1$ points of $Q_W$ lie outside $L_0$.
2. The rest of the world, $\mathsf{Al}^O(m)$, uses fresh randomness, makes at most $q_A$ queries and outputs $\sigma$.
3. The client's second phase $B_2^O(W,\sigma)$ makes at most $q_2$ queries and outputs $o$.

Fix $\theta>0$ and a positive integer $r$, and let $N=2r\lceil q_1/\theta\rceil$. The *learner* starts with the table $L=L_0$. While some point $x$ outside $L$ has $\Pr[x\in Q_W\mid m,L]\ge\theta$, it queries the first such $x$ and adds it to $L$. It stops after $N$ queries at the latest. Put $e=(m,L)$, and let $\mu_e$ be the distribution of $W$ given $e$.

Write $W\triangleright O$ for the oracle that answers from $W$ on $Q_W$ and from $O$ elsewhere. The *fake run* equals the real run up to $\sigma$. It then draws $W'\sim\mu_e$ with fresh randomness and outputs $o'=B_2^{W'\triangleright O}(W',\sigma)$.

**Lemma 3 (fake client).** In the oracle model, the real and fake runs satisfy

```math
\mathrm{TV}\big((e,\sigma,o)_{\mathrm{real}},(e,\sigma,o')_{\mathrm{fake}}\big)\le\xi:=(2q_A+q_2)\theta+2^{-r}.
```

*Proof.* Consider the learner without its cap, at any intermediate view $e_t$. Each later query is a new point outside $L_0$, and lies in $Q_W$ with probability at least $\theta$ given the view at that time. So $`\theta\,\mathrm{E}[\text{later queries}\mid e_t]\le q_1`$. By Markov's inequality, $2\lceil q_1/\theta\rceil$ further queries occur with probability at most $1/2$ given $e_t$. Applying this $r$ times, the cap is reached with probability at most $2^{-r}$.

Both runs have the same distribution of $e$. Fix an $e$ at which the learner stopped before the cap, so that every point outside $L$ lies in $Q_W$ with $\mu_e$-probability below $\theta$. The event "the view is $W$ and the learner's table is $L$" depends only on the randomness and on $O$ at $Q_W$ and $L$. So given $(e,W)$, the oracle is $`W\triangleright O^{*}`$, where $`O^{*}`$ agrees with the table $L$ and is uniform and independent elsewhere.

We compare both runs with a third. Draw $W,W'\sim\mu_e$ and $`O^{*}`$ independently. The *ideal run* computes $`\sigma=\mathsf{Al}^{O^{*}}(m)`$ and then $`B_2^{W'\triangleright O^{*}}(W',\sigma)`$.

The real run, with its view named $W'$, gives both algorithms the oracle $`W'\triangleright O^{*}`$. It equals the ideal run unless $\mathsf{Al}$ queries $`Q_{W'}`$ outside $L$. In the ideal run the queries of $\mathsf{Al}$ are independent of $W'$, so this has probability at most $q_A\theta$.

The fake run is the ideal run with $`O^{*}`$ replaced by $`W\triangleright O^{*}`$. The two agree unless $\mathsf{Al}$ or $B_2$ queries $Q_W$ outside $L$. The ideal run is independent of $W$, so this has probability at most $(q_A+q_2)\theta$. ∎

### Removing proofs that are only checked

A shielded ledger proves statements about its own hash function, which takes it outside the oracle model. But suppose that it does nothing with a proof except pass it around and verify it. In an honest run, that proof might as well be a short checksum of its statement. After this replacement the scheme uses the hash only as a black box, and keeps no more data than before.

Let a scheme call two more procedures, $`\mathsf{Prove}(x,w,(x_i,\pi_i)_i)`$ and $\mathsf{Verify}(x,\pi)$, which may depend on the hash function in any way. The prover takes a statement, a witness and any earlier proofs. Statements are strings of one length, and $x(\pi)$ is the statement that a proof was made for. The use of proofs is *opaque* in an experiment if three conditions hold.

- **(V1)** Every proof is an output of $\mathsf{Prove}$. Programs only store, copy, send or delete a proof, test it for $\bot$, or pass it to the two procedures. In the encoding that defines the size $S$ of the kept data, each kept proof has its own field of at least $\ell+1$ bits.
- **(V2)** The caller of $\mathsf{Prove}$ first evaluates the predicate and verifies the input proofs, and the result is $\bot$ exactly when a check fails.
- **(V3)** There are at most $n_V$ calls of $\mathsf{Verify}$. With probability at least $1-\nu$, every call $\mathsf{Verify}(x',\pi)$ accepts exactly when $\pi\ne\bot$ and $x'=x(\pi)$.

The *stripped scheme* publishes a uniform linear map $u$ over $\mathrm{GF}(2)$ from statements to $\ell$ bits. Its $\mathsf{Prove}$ returns $\bot$ if one of the caller's checks failed, and otherwise the checksum $u(x)$. Its $\mathsf{Verify}(x',\pi)$ accepts when $\pi=u(x')$.

**Lemma 4 (stripping).** Let the use of proofs be opaque, and put $\nu'=\nu+n_V2^{-\ell}$. The stripped scheme has the same $S$, and calls the hash function only where programs and predicates do. Except with probability $\nu'$, its run is the real run with each proof $\pi\ne\bot$ replaced by $u(x(\pi))$. So each acceptance probability moves by at most $\nu'$.

*Proof.* Run both schemes on the same hash function and randomness. Call the real run bad if the event in (V3) fails, or if some call has $x'\ne x(\pi)$ and $u(x')=u(x(\pi))$. The real run does not read $u$, so the second event has probability at most $n_V2^{-\ell}$.

For a run that is not bad, induct on the steps. A step of the kind in (V1) keeps the correspondence. A call of $\mathsf{Verify}$ gives the same verdict in both runs. A call of $\mathsf{Prove}$ sees the same data and verdicts, so by (V2) both return $\bot$ or neither does. Checksums and $\bot$ fit in the proof fields. ∎

Two adjustments bring more schemes under the lemma. A value computed from proof bytes, such as a transaction or block identifier, may be deleted from the scheme if no other kept value, message or verdict of a restore depends on it. Every verdict is then unchanged, and $S$ can only fall. And a caller that skips the checks of (V2) may be given them. Honest runs change only if a check fails, so that probability is added to $\nu$, and the checks are added to the query counts.

The lemma does not cover proving that is split among parties, garbled hash gates, or salts and beacons taken from hashes that cover proof bytes, as a block hash may. For a concrete proof system, (V3) is a hypothesis.

## B. Payments between strangers

### The kept-data game

We look at one *period* of the ledger's life, in which $k$ payments are made. The *context* $C$ holds the public randomness and all data from before the period. The secrets of one payment form a *unit*, and the units $X_1,\ldots,X_k$ are independent given $C$. During the period all parties interact as they like. What anyone keeps of it, archives included, is $\sigma$, which has $S$ bits. We bound $S/k$, and say nothing about bytes that are relayed and then dropped, validators' working memory or the cost of proofs.

Afterwards, honest programs are *restored* from a seed. They run with fresh randomness on $(C,\sigma)$, in any interaction with those who hold it. This is the position of a [stateless wallet](../../goals.md#r39), whose files are only a cache.

- A payee's secret $B$ *cashes* if a positive amount is accepted from it. It *reads* a payment if its program lists exactly that payment.
- A payer's secret $A$ has a *debit* $\mathsf{Deb}(A)$, which is its balance in $C$ minus the amount that it can withdraw.

Values are uniform on a set of $V$ positive numbers. A payee may offer $T$ ways to be paid, each an address and an index, and the *ticket* is the uniform choice among them, which the payee reads back. If there is no such choice to read, $T=1$. Values and tickets are independent of each other, of $C$ and of all seeds.

The index $J$ is uniform in $[k]$, and error probabilities are averages over $J$ and the values unless we say otherwise. A *twin* of a secret $Y_J$ is drawn from $P(Y_J\mid C,J)$, independently of everything else.

Each theorem bounds $S$ on its own workload, and applies to another workload only if $S$ is the same there. A real ledger must also be able to fund the workload. If $k$ payers can each pay any of $V$ values, then $kV$ can be at most the supply, which for Zcash is $2.1\cdot 10^{15}$ in the smallest denomination, or about $2^{51}$. We call such a workload *within the supply*. The transfer lemma below reaches larger $V$ when values are hidden.

### How often a twin succeeds

The theorems take a twin's success rate as a hypothesis, and security supplies it in two ways. Anyone can make up a fresh payee seed and try it, so that had better rarely work. But a *registered* party, such as a funded payer, has a secret that depends on $C$, and nobody can simply make one up. We compare its twin with a party that sat the period out, and should neither gain nor lose by it. The comparison costs a privacy loss $\delta$, which is small if the kept data statistically hide whether a given party took part. A design in which even idle parties must act escapes this comparison.

**Lemma 5 (twin rates).** Let $E$ be an event of $(Y,C,\sigma)$ and fresh randomness, and let $x(C,J,\sigma)$ be its probability when $Y$ is a twin.

(a) *Free trials.* If a payee seed is independent of $C$, its twin is a fresh seed. Suppose that a party that nobody paid cashes with probability at most its work divided by $2^{\lambda}$. Then a twin cashes with probability at most $W/2^{\lambda}$, where $W$ is the work of one key generation and one restore.

(b) *Idle world.* Let $D$ be any further data, such as values. An *idle world* is a distribution $P'$ in which $Y$ has conditional distribution $P(Y_J\mid C,J)$ given $(C,J,\sigma,D)$, and in which $(C,J,\sigma,D)$ is within $\delta$ of its real distribution. Every event of $(Y,C,J,\sigma,D)$ then has probabilities within $\delta$ for the twin and for $P'$.

(c) *Many trials.* Suppose that $E$ holds for at least one of $R$ independent twins with probability at most $\rho$. Then $`E^{*}=E\wedge(x\le 1/R)`$ holds for one twin with probability at most $2\rho/R$. Replacing $E$ by $`E^{*}`$ lowers any pass probability by at most $2\rho$, under every distribution with the real marginal of $(C,J,\sigma)$.

(d) *Many victims.* If the supposition of (c) holds in an idle world $P'$, then $`P'[E^{*}]\le 2\rho/R`$, and the replacement costs at most $2\rho+\delta$ under the real marginal.

*Proof.* (a) Someone who runs the two honest programs is such a party. (b) Both distributions draw $Y$ from $(C,J,\sigma,D)$ by the same rule. (c) The supposed probability is $\mathrm{E}[1-(1-x)^R]$, so Lemma 2 applies. (d) Use Lemma 2 in $P'$, and observe that the event $x>1/R$ depends only on $(C,J,\sigma)$. ∎

From now on $\varphi$ bounds a twin's rate, and $\Lambda=\log\frac{1}{\varphi}$. An idle payer loses money with probability at most $\varepsilon$. The errors of an honest payee's and an honest payer's restore are $\gamma$ and $\eta$. Rates above 1 are read as 1.

With free trials, $\Lambda=\lambda-\log W$. The scheme chooses $W$, up to what an honest restore can afford. A restore that tries each ticket has $W\ge T$. One that scans every record has $T=1$, and $W$ at least the number of records.

The supposition of (a) counts every paid seed as a target. A twin equals one of $k$ paid $\kappa$-bit seeds with probability about $k/2^{\kappa}$, and then it cashes, so $\Lambda$ is at most about $\kappa-\log k$. Seeds of 256 bits leave ample room. With 128-bit seeds, $\Lambda$ is at most 99 and 90 at our two loads, and the supposition fails at $\lambda=128$ unless $W\ge k$.

By (c), a theorem below that takes a twin's rate $\varphi$ also holds with $\varphi=2\rho/R$ and with $\gamma+2\rho$ in place of $\gamma$. By (d), taking $E$ to be $\mathsf{Deb}\ne 0$, Theorems 6(i) and 9(b) also hold with $\varepsilon=2\rho/R$ and with $\eta+2\rho+\delta$ in place of $\eta$. In both cases the twins are tried separately against the same $\sigma$, as when failed attempts leave no trace.

### Credit and debit add

We apply the test lemma once to the payee and once to the payer. With the errors ignored, the payee needs $\Lambda+\log VT$ bits, to be recognized and to read its ticket $i$ and value $v$. If the payer and the value are hidden, the payer needs about $\log(V/\varepsilon)$ more.

**Theorem 6 (strangers, statistical model).** Let a unit be $(A,B,i,v)$, with $A$ independent of $B$ given $C$. Suppose that

- $B_J$ cashes and reads $(i_J,v_J)$ with probability at least $1-\gamma$;
- a twin of $B_J$ cashes with probability at most $\varphi$;
- $\mathsf{Deb}(A_J)=v_J$ with probability at least $1-\eta$; and
- $\mathsf{Deb}(A')=v_J$ with probability at most $e$, for a twin $A'$ of $A_J$.

Then

```math
S/k\ge\underbrace{(1-\gamma)(\Lambda+\log VT)-h(\gamma)}_{\text{credit term}}+\underbrace{(1-\eta)\log\frac{1}{e}-h(\eta)}_{\text{debit term}}.
```

(i) *Hidden values.* Suppose that there is an idle world with $D=v_J$ uniform and independent of $(C,J,\sigma)$, and that $P'[\mathsf{Deb}\ne 0]\le\varepsilon$. Then we may take $e\le\varepsilon/V+\delta$.

(ii) *Visible values.* Let all payers have one distribution given $C$. Suppose that there is an idle world with $D=(v_1,\ldots,v_k)$ independent and uniform, with $J$ independent of the rest, and with $P'[\mathsf{Deb}\ne 0\mid D]\le\varepsilon$ for every $D$. Then we may take $e\le\varepsilon\mu/k+\delta$, where $\mu\ge\max(1,k/V)$ is the expected largest multiplicity of a value.

(iii) The credit term needs only the first two hypotheses, whatever any party leaves on deposit.

(iv) The debit term is at most $H(A_J\mid C,J)$. If $A$ is a uniform $\kappa$-bit seed that was an unregistered payee in an earlier period, with the same $\gamma$ and $\varphi$, then this entropy is at most $\kappa-(1-\gamma)\Lambda+h(\gamma)$.

*Proof.* Dropping the index $J$ from the secrets, the chain rule gives

```math
S/k\ge I(\sigma;B,i,v\mid C,J)+I(\sigma;A\mid C,J,B,i,v).
```

For the first term, test "$`B`$ cashes and reads $(i,v)$". Under the product distribution $B$ is a twin, and $(i,v)$ is uniform and independent of the program's run, so the test passes with probability at most $\varphi/VT$. For the second term, test $\mathsf{Deb}(A)=v$. Under the product distribution $A$ is drawn from $P(A\mid C,J,B,i,v)=P(A\mid C,J)$, so it is a twin. Two uses of Lemma 1 give the bound, and the first alone gives (iii).

(i) In $P'$ the value is nonzero and independent of $\mathsf{Deb}$, so they are equal with probability at most $\varepsilon/V$. Use Lemma 5(b).

(ii) Given $D$ and $\mathsf{Deb}=y\ne 0$, the event $v_J=y$ has probability at most the largest multiplicity divided by $k$. Average over $D$, and use Lemma 5(b).

(iv) The second mutual information is at most $H(A\mid C,J)$. Let $C_0$ and $\sigma_0$ be the earlier period's context and kept data, both inside $C$. Then $H(A\mid C)\le\kappa-I(A;\sigma_0\mid C_0)$, and Lemma 1 applies to the test "$`A`$ cashes". ∎

So as long as $\delta\le\varepsilon/V$, a hidden value is counted twice, once for each of its readers.

Part (iv) shows the weakness of the statistical model, in which a seed gets used up. A 256-bit seed that has been an unregistered payee at $\Lambda=118$ leaves room for about 138 bits of debit term at most. We conjecture, without a general proof, that once two long values on chain are functions of one seed, that seed is nearly determined and $\delta$ is near 1. The credit term survives, because the workload can pay fresh seeds. A payer must already have been funded, so for wallets derived from a seed, the debit term needs another argument.

### A debit term from privacy

Suppose that the payer is hidden even from the payee. Then its message can be simulated by a *cover message*, made from the payment's details and fresh randomness, with no payer at all. Consider a period made entirely of cover messages. Nobody will ever read a debit from them, so it may seem that the ledger could keep only what the payees need.

But the ledger cannot tell cover from the real thing. With a real message, the fake client of Lemma 3 finds the debit in the kept data, and does not find it in kept data built from a different message. By privacy, it must behave in the same way on a cover message. So the kept data hold information about that message beyond the payment's details, and this can only be information about its randomness. The randomness is fresh in each payment, so the bits add up again.

**The cover game.** In the oracle model, $\mathsf{Init}^O$ outputs $C$ and a funded payer $A$. The period has $k$ slots with messages $m_1,\ldots,m_k$, and $`P_j=(C,m_1,\ldots,m_{j-1})`$ is what comes before slot $j$. The kept data are $\sigma=\mathsf{State}^O(C,m_1,\ldots,m_k)$, of $S$ bits.

A payee with seed $B$ gives its payer the address $\mathsf{Gen}^O(B)$, computed deterministically, and sends nothing else. A *cover slot* $j$ draws $U_j=(B_j,i_j,v_j,r_j)$ independently of everything, where $B_j$ is a payee seed and $r_j$ is randomness. It sets

```math
m_j=\mathsf{Sim}^O(P_j,\mathsf{Gen}^O(B_j),i_j,v_j;r_j).
```

In *world 0*, all slots are cover slots and $A$ is idle. In *world 1*, slot $J$ has $m_J=\mathsf{Pay}^O(A,P_J,\mathsf{Gen}^O(B_J),i_J,v_J)$, and the others are cover slots.

The payer must stay hidden from someone who knows the past and the payee's side of the payment, namely

```math
Z=(J,P_J,U_1,\ldots,U_{J-1},B_J,i_J,v_J).
```

A deterministic program $\mathsf{Pub}^O(Z)$ replays the slots before $J$ and $\mathsf{Gen}(B_J)$, and may redo any public hashing. Its query table is $L_0$, which the learner need not discover. The bound $q_A$ covers the queries of $\mathsf{Pub}$, and separately those of the cover slots $J,\ldots,k$ together with $\mathsf{State}$. The bound $q_1$ covers the points that $\mathsf{Init}$ and $\mathsf{Pay}$ query outside $L_0$, and $q_2$ covers the queries of $\mathsf{Deb}$.

**Theorem 7 (strangers, oracle model).** Suppose that

- in world 0, the seed $B_J$ cashes and reads $(i_J,v_J)$ with probability at least $1-\gamma$, and a fresh seed cashes with probability at most $\varphi$;
- $\mathsf{Deb}(A)=v_J$ with probability at most $e_0$ in world 0, and at least $1-\eta$ in world 1; and
- $(Z,m_J)$ is $\delta(Q)$-close in the two worlds, so that the payer is hidden from the payee.

Put $\delta'=\min(1,\delta(2q_A+q_2+N)+\xi)$, with $N$ and $\xi$ from Lemma 3. Then in world 0

```math
S/k\ge(1-\gamma)(\Lambda+\log VT)-h(\gamma)+(1-\eta-\delta')\log\frac{1}{e_0+\delta'}-h(\eta+\delta').
```

(i) *Hidden values.* Write $\Pr_0$ for probability in world 0, and suppose that $\Pr_0[\mathsf{Deb}\ne 0]\le\varepsilon$. Suppose also that values are hidden from a holder of the idle $A$, in that $\Pr_0[\mathsf{Deb}=v_J]$ is within $\delta_v$ of $\Pr_0[\mathsf{Deb}=v']$ for an independent uniform value $v'$. Then we may take $e_0\le\varepsilon/V+\delta_v$.

(ii) *Visible values.* If $\Pr_0[\mathsf{Deb}\ne 0\mid v_1,\ldots,v_k]\le\varepsilon$ always, then we may take $e_0\le\varepsilon\mu/k$, with $\mu$ as in Theorem 6(ii).

*Proof.* Work in world 0, and let $Z^{-}$ be $Z$ without $(B_J,i_J,v_J)$. Since $P_j$ is a function of $`(O,C,U_1,\ldots,U_{j-1})`$, the chain rule gives

```math
S/k\ge I(\sigma;U_J\mid O,Z^{-})=I(\sigma;B_J,i_J,v_J\mid O,Z^{-})+I(\sigma;r_J\mid O,Z).
```

The triple $(B_J,i_J,v_J)$ is independent of $(O,Z^{-})$, so the first term is bounded as in Theorem 6. The second is at least $I(\sigma;m_J\mid O,Z)$, because $m_J$ is a function of $(O,Z,r_J)$. It remains to find a test of whether $m_J$ and $\sigma$ belong together.

*The test.* In Lemma 3, let $B_1$ be world 1 up to the payment. It runs $\mathsf{Init}$, draws $J$, runs the cover slots before $J$, draws $(B_J,i_J,v_J)$, runs $\mathsf{Pub}$ and $\mathsf{Pay}$, and outputs $(Z,m_J,L_0)$. At most $q_1$ of its points lie outside $L_0$. Let $B_2=\mathsf{Deb}$. The test reads $(O,Z,m_J,\sigma)$, computes $L_0$, runs the learner and draws a fake view $W'\sim\mu_e$, which contains a payer's secret $A(W')$. It passes if $\mathsf{Deb}^{W'\triangleright O}(A(W'))=v_J$ on $(C,\sigma)$. It fails on any view that $B_1$ cannot produce.

*Two distinguishers.* Each reads $(Z,m_J)$, finishes the period itself, and makes at most $2q_A+q_2+N$ queries. The first, $D_1$, runs cover slots after $m_J$, then $\mathsf{State}$, then the test. The second, $D_2$, makes a new cover message $m^{\circ}=\mathsf{Sim}(P_J,\mathsf{Gen}(B_J),i_J,v_J)$ with fresh randomness. It runs cover slots after $m^{\circ}$ and then $\mathsf{State}$ to get $\sigma^{\circ}$, and runs the test on the mismatched pair $(m_J,\sigma^{\circ})$.

*In world 1,* $D_1$ is the fake run of Lemma 3 whose real run is world 1, so it passes with probability at least $1-\eta-\xi$. And $D_2$ is the fake run in which $\mathsf{Al}$ ignores $m_J$. In the corresponding real run, $(O,Z,A,\sigma^{\circ})$ is distributed as $(O,Z,A,\sigma)$ is in world 0, so $D_2$ passes with probability at most $e_0+\xi$.

*In world 0,* each of these probabilities moves by at most $\delta(2q_A+q_2+N)$. There the later slots depend only on $(O,P_J,m_J)$ and fresh randomness, so $D_1$ runs the test on the joint distribution of $(O,Z,m_J,\sigma)$. Given $(O,Z)$, the string $\sigma^{\circ}$ has the distribution of $\sigma$ and is independent of $m_J$, so $D_2$ runs it on the product distribution. Lemma 1 gives the bound.

Claims (i) and (ii) are the computations of Theorem 6, since world 0 does not use $J$. ∎

The debit term is only as strong as privacy is against the learner's $N$ queries, and $N$ is far above honest work. At 100 payments per second and $\delta(Q)=Q^2/2^{256}$, the best $N$ is about $2^{108}$. That leaves a debit term of about 38 bits, where $\log(V/\varepsilon)$ would be 104 (Section H).

The distinguishers have unlimited computation, so the privacy hypothesis does not hold when the payer's privacy rests on a public key. The credit term of Theorem 6(iii), on a workload within the supply, needs no privacy at all. The game also leaves out names dealt by servers, helpers with secrets, lotteries, and data that the owner holds.

### From a real ledger to the cover game

A period of cover messages is not a real ledger. Nobody funds it, and $2^{29}$ payments with 40-bit values would far exceed the supply. Correctness and security are promised only for real ledgers, so we must carry them over. Privacy does this too. If payers and values are hidden, then from the point of view of one payment, a real ledger in which all the other payments are small looks like the cover game.

Work in the stripped scheme of Lemma 4, where $\mathsf{Sim}$ can compute the checksums itself. Let $C_0$ be the public context, which is the only context that honest programs read. In *real world 1*, slot $J$ is paid by $A$ with a value uniform among $V$. Every other slot is paid by its own funded payer with a small value, and the total fits in the supply. Payee seeds and tickets are drawn as in cover slots. In *real world 0*, $A$ is idle, and another funded payer pays slot $J$ with a value of the same distribution. We truncate $\mathsf{State}$ to $S$ bits on every input, which leaves the real worlds unchanged. Let $q$ bound the work of the whole ledger and the restores of $A$ and $B_J$.

We assume two kinds of privacy, for every slot $j$ and every prefix of paid and cover messages.

- **(T1)** The paid message is $\delta(Q)$-close to the cover message with the same payee, ticket and value, for a distinguisher that holds every secret except that payer's.
- **(T2)** Cover messages for any two values are $\delta(Q)$-close, for a distinguisher that holds every secret except $B_j$, its address and $r_j$.

**Lemma (transfer).** Assume (T1) and (T2), and put $`\Delta(Q)=2k\,\delta(Q)`$.

(a) Consider an event decided by running the ledger and the restores of $A$, $B_J$ and fresh seeds, at total work $Q$. Its probabilities in real world $b$ and in world $b$ are within $\Delta(Q)$. So $\gamma$, $\eta$ and $\varepsilon$ exceed the rates of the unstripped ledger by at most $\nu'+\Delta(q)$.

(b) We may take $\delta_v\le\delta(q)$.

(c) Put $R=\lceil 2q/W\rceil$. Suppose that in the unstripped ledger, at least one of $R$ fresh seeds cashes with probability at most $RW/2^{\lambda}$. Suppose also that $\nu'$ and $\Delta$ are each at most $Q/2^{\lambda}$ at $Q=q+RW$. Then Theorem 7 holds with $\varphi=8W/2^{\lambda}$, and with $\gamma$ raised by $8RW/2^{\lambda}$.

(d) Theorem 7 may be applied with $C$ equal to $C_0$ plus the views, secrets and randomness included, of all parties in $\mathsf{Init}$ other than $A$'s wallet. Its privacy hypothesis is then (T1) for $A$, and $q_1$ counts the queries of one wallet.

*Proof.* (a) Replace the slots not paid by $A$, one at a time, by cover messages with the same value. The distinguisher for one step runs all other slots, $\mathsf{State}$ and the restores. It never uses the replaced payer's secret, so the step costs $\delta(Q)$ by (T1). Then replace the small values in slots $j\ne J$, one at a time, by uniform ones. This distinguisher never uses $B_j$, so the step costs $\delta(Q)$ by (T2). After at most $2k$ steps we are in world $b$. Lemma 4 adds $\nu'$.

(b) In world 0, let slot $J$ carry an independent uniform value instead of $v_J$. By (T2) the probability of $\mathsf{Deb}=v_J$ moves by at most $\delta(q)$, and it becomes that of $\mathsf{Deb}=v'$.

(c) By (a), and since $RW\ge 2q$, the event has probability at most $\rho=(RW+2(q+RW))/2^{\lambda}\le 4RW/2^{\lambda}$ in world 0. Apply Lemma 5(c) with $O$ inside the context.

(d) The rates are those of events of honest programs, which ignore the added data. So (a) to (c), applied before the data are added, still give them. $\mathsf{Pub}$ can now replay all of $\mathsf{Init}$ outside $A$'s wallet. If that takes more than $q_A$ queries, the excess enters only the argument of $\delta$, beside the far larger $N$. ∎

The factor 8 in (c) is the loss of three bits in the credit term. A scheme with a direct privacy bound for many slots may use it as $\Delta$, in place of $`2k\,\delta`$. The distinguishers in (a) to (c) only run honest programs, so for the credit term, (T1) and (T2) may be computational and may rest on public keys. The debit term asks more only of (T1) for $A$, which must hold against unlimited computation in (d).

Lemma 4 carries acceptance rates over, but not privacy, and a checksum shows $\ell$ linear bits of its statement. If each statement is computed from the public past and the rest of the message, the checksum shows nothing new, and (T1) and (T2) need only hold for messages without their proofs.

The distinguisher of (T2) lacks the address, so the payee delivers it in private. With hashes alone this cannot be avoided. If the address were public, the payee and the other parties would agree on the value over a public channel. The eavesdropper of Barak and Mahmoody (Section G) would then find it about half the time, with about $2^{72}$ queries if the payee makes $2^{16}$ and the others $2^{45}$. So it takes a public key to hide values paid to a published address.

Without (T2), as in Theorem 7(ii), the workload must be within the supply. That restriction is real, because an encoder that sees the values can compress them: $k$ values with sum at most $\Sigma$ take only $\log\binom{\Sigma+k}{k}\le k\log(e(\Sigma/k+1))$ bits.

**Corollary (records).** If $S$ depends only on the number of payments, the lower bound for $k$ payments holds for every workload of $k$ payments. If the kept data of $k$ payments between strangers, on the workload of Theorem 6 or 7, are always a list of at most $\rho k$ records of $\beta$ bits each, then $\rho\beta$ is at least the lower bound for strangers, less $1/k$.

The first claim is immediate, and the second holds because there are fewer than $2^{\rho k\beta+1}$ such lists. They leave room for uniform records that are shorter than the bound, if such a payment uses more than one.

## C. Payments over prearranged channels

Now let each payer arrange $n$ channels in advance, each with its own payee key, and pay on one of them. A false receipt need no longer create money. If an idle payer sees the same false receipt as its payee, it is charged for it, and the books balance. A rare mistaken charge is much easier to accept than a failure of *supply integrity*, the guarantee that no value is created. So we might allow it with probability $\varepsilon=2^{-64}$, and keep checks about half as long.

For that to work, the payer must notice a false receipt on any of its channels. Suppose that it reads only $q$ words of the kept data, with $q$ much smaller than $n$. Those few words cannot watch all the channels, so most false receipts go unnoticed, and most of the $\Lambda$ bits are needed after all. Theorem 8 makes this precise by counting *probes*, which are reads of one word, or *cell*, of the kept data. Its quantity $f$ bounds how often a payer notices a payment to one of its keys, when it knows the key but made no such payment. Part (b) is what remains if the payer may read everything.

**The channel game.** Units are independent and identically distributed given $C$. A unit is $(A,K_1,\ldots,K_n,c,v)$. The payee secrets $K_1,\ldots,K_n$ are independent, each with distribution $\mu$ given $C$, and the payer's secret $A$ depends on them arbitrarily. The channel $c$ is uniform in $[n]$ and independent of the rest, and $K_c$ is paid $v$. So the workload has one payment per payer.

The kept data are $M\ge q$ cells of $w$ bits that take at most $2^S$ joint values, in any encoding. The event $\mathsf{full}(A)$ is that the payer withdraws everything, deposits included. It is decided from $(A,C)$ by at most $q$ adaptive probes.

**Theorem 8 (channels, statistical model).** Suppose that

- for a twin unit, $\mathsf{full}$ has probability at least $1-\varepsilon$;
- for a twin unit, "$`\mathsf{full}`$ and $K_c$ cashes", each tested on the same $\sigma$, has probability at most $\varphi$; and
- for unit $J$, $\mathsf{full}$ has probability at most $\eta$, and $K_c$ cashes and reads $v$ with probability at least $1-\gamma$.

(a) For $\theta,\zeta>0$, put $s=q(w+\log M)+\log\frac{1}{\zeta}$ and $m_0=2s\ln 2/(k\theta^2)$. Let $x\in[n+1]$ satisfy $M^q\binom{n}{x}m_0^x\le\zeta$, and let $f=\min(1,\varepsilon+\theta+\frac{x-1}{n}+2\zeta)$. Then

```math
S/k\ge(1-\gamma-f)\Lambda+(1-\gamma)\log V+(1-\eta)\log\frac{1}{f}-1-h(\gamma)-h(\eta).
```

(b) For every $q$,

```math
S/k\ge(1-\gamma)\log\frac{V}{\varphi+\varepsilon}-h(\gamma).
```

(c) Suppose that $H(A\mid C)\le\kappa$, not counting the fresh randomness of a restore, and that $`0<\varepsilon<1`$. Then the bound of (a) holds for every $q$, with $f=\min\big(1,(\kappa/n+1)/\log\frac{1}{\varepsilon}\big)$.

(d) Suppose that $H(A\mid C)\le\kappa$, and that a test on $(A,K,C)$ passes with probability at least $1-x'$ for $K=K_c$, and at most $y'$ for an independent $K\sim\mu$. Then $(1-x')\log\frac{1}{y'}-h(x')\le\kappa/n$.

*Proof.* (a) Put the randomness of $\mathsf{full}$ into $A$, and pad every run to probe exactly $q$ distinct cells. Let $K^j$ be the key paid in unit $j$. Given $C$, these keys are independent with distribution $\mu$. We consider two ways to draw a further unit $(A',K',c')$. Under $P_0$ it is a twin. Under $P_j$ it is drawn afresh, conditioned on $`K'_{c'}=K^j`$, so it shares only the paid key with unit $j$, and its marginal is that of an ordinary unit. We first show that such a payer seldom notices the payment: for $`f<1`$,

```math
\frac{1}{k}\sum_jP_j[\mathsf{full}]\ge 1-f.
```

Fix $C$. For a set $Q$ of $q$ cells with contents $y$, let $\nu_j$ be the distribution of $K^j$ given $\sigma_Q=y$, and put $L_j=\nu_j/\mu$ and $L=\frac{1}{k}\sum_jL_j$. By Bayes' rule, $`\Pr[\sigma_Q=y\mid K^j=z]=\Pr[\sigma_Q=y]\,L_j(z)`$. Summing over the accepting leaves $(Q,y)$ of the decision tree of $A'$ gives

```math
\frac{1}{k}\sum_jP_j[\mathsf{full}]=\mathrm{E}_0[\mathbf{1}_{\mathsf{full}}\,L(K'_{c'})],
```

with $L$ taken at the leaf reached. So we want $L$ to be seldom much below 1, which says that $q$ cells can rule out few keys.

Call $(Q,y)$ *heavy* if $\Pr[\sigma_Q=y]\ge 2^{-s}$. Conditioning on a heavy event multiplies densities by at most $2^s$, so the conditional distribution of $(K^1,\ldots,K^k)$ has relative entropy at most $s$ to $\mu^k$. Since $\mu^k$ is a product, this relative entropy is at least $\sum_j\mathrm{KL}(\nu_j\Vert\mu)$. By convexity, $`\mathrm{E}_{\mu}\psi(L)\le s\ln 2/k`$, where $\psi(t)=t\ln t-t+1\ge 0$. On $[0,1]$ we have $\psi''\ge 1$ and $\psi(1)=\psi'(1)=0$, so $\psi(t)\ge(1-t)^2/2$. Hence the set of keys $`E_{Q,y}=\{L\le 1-\theta\}`$ has $`\mu(E_{Q,y})\le m_0`$.

The payer chooses its cells knowing its keys, so we take a union bound over $Q$. Under $P_0$, some $(Q,\sigma_Q)$ fails to be heavy with probability at most $M^q2^{qw-s}=\zeta$. The keys $K'$ are independent of $\sigma$, so some heavy $(Q,\sigma_Q)$ has $x$ of them in $`E_{Q,\sigma_Q}`$ with probability at most $M^q\binom{n}{x}m_0^x\le\zeta$. Outside these two events, $`L(K'_{c'})>1-\theta`$ for at least $n-x+1$ values of $c'$. The two events, $\mathsf{full}$ and the leaf are all independent of $c'$. So the expectation is at least $(1-\theta)(1-\frac{x-1}{n})(P_0[\mathsf{full}\mid C]-2\zeta)$, and averaging over $C$ gives at least $1-f$.

Now split the information three ways:

```math
S/k\ge I(\sigma;K^J\mid C,J)+I(\sigma;v_J\mid C,J,K^J)+I(\sigma;A_J\mid C,J,K^J,v_J).
```

For the first term, the test completes the key to a unit and checks "$`\mathsf{full}`$, and the key cashes". The joint distribution gives $P_J$, where this passes with probability at least $1-\gamma-f$. The product distribution gives $P_0$, where it passes with probability at most $\varphi$. For the second term, test "the key reads $v$", which has probability at most $1/V$ under the product distribution. For the third, test "not $\mathsf{full}$". Under the product distribution, $(\sigma,K^J,A)$ is distributed as in $P_J$, so this passes with probability at most $f$. Apply Lemma 1 three times, using $h\le 1$ in the first.

(b) A twin key cashes with probability at most $\varphi+\varepsilon$, since $\mathsf{full}$ either holds or fails. Apply Theorem 6(iii), whose proof does not use $A$, with $B=K_c$ and $T=1$.

(d) As $c$ is independent of the rest of the unit, and the keys are independent given $C$,

```math
I(A;K_c\mid C)\le I(A;K_c\mid C,c)=\frac{1}{n}\sum_iI(A;K_i\mid C)\le\kappa/n.
```

Apply Lemma 1.

(c) Under $P_J$, and given $(C,J)$, the secret $A'$ depends on $\sigma$ only through $K^J$. So $I(A';\sigma\mid C,J)\le\kappa/n$ by the last display. The product distribution is $P_0$. If "not $\mathsf{full}$" has probability $a$ under $P_J$, then Lemma 1 gives $a\log\frac{1}{\varepsilon}-1\le\kappa/n$, so $a\le f$. The three-way split in (a) uses nothing else. ∎

With 64 channels, two probes give $f=0.156$ at 100 payments per second, so most of $\Lambda$ remains. But (a) weakens quickly as $q$ grows, and at our parameters it falls below (b) before the payer has read one Merkle path (Section H).

Part (d) says that a short seed cannot recognize many channels. To pick out its 64 channels from among $2^{32}$, a payer needs 26 bits for each, or 1,664 bits against a seed's 256. So channels that are really tied to their payer call for long private state, which a stateless wallet does not have. Part (c) covers a payer with only a seed, whose payees' keys were chosen independently, and who is then barely tied to them. If the keys are derived from that seed, or its channels are recorded on chain, they are dependent given $C$ and fall outside the model.

Supply integrity makes $\varphi$ small only if the payer's withdrawal and the payee's cashing commute, so that both can be carried out. If instead they draw on one pot, first come first served, then both can be valid on $\sigma$ without creating value. The idle payer bears the loss, and $\varphi$ is bounded only by its loss rate. Also, Lemma 5(b) supplies the twin's rates only if $`\delta<\varphi`$. It is open whether some scheme comes near these bounds, and whether the theorem has a version in the oracle model.

## D. Collateral

A *receipt* is a payment that a payee reads from the kept data, and it is *false* if nobody made that payment. In Section B one false receipt was enough to create value, so each receipt carried all $\Lambda$ bits. Suppose instead that the ledger credits a payee with all its receipts except the largest. A payee with true receipts of 3 and 5 and a false one of 100 is credited with 8, which is just what it was paid. No single false receipt can make the credit exceed the true total. The price is that an honest payee cannot collect its largest receipt: without the false one, the same payee is credited with 3 of its 8. A payee with only one receipt collects nothing, which is how this escapes Theorem 6.

Creating value now takes two false receipts for the same payee, so the two can share the $\Lambda$ bits between them. In general, if it takes $g$ receipts to cash more than some threshold $L$, each must carry a share $1/g$ of those bits, and of the bits that say which $g$ tickets were paid. Each still carries its own value. We call the payee-side secret $G$, with its $T$ tickets, a *group*.

**Theorem 9 (collateral).**

(a) Let there be $k/g$ units, each of the form $(G,\pi,v_1,\ldots,v_g)$. The pattern $\pi$ is uniform in a family $F$ of $g$-sets of tickets, and the $g$ values are independent and uniform on a set of size $V'$. Pattern and values are independent of $(G,C)$. Fix $L\ge 0$, and let $E$ be the event "$`G`$ cashes more than $L$". Suppose that with probability at least $1-\gamma$, $E$ holds and $G$ reads the pattern and values, and that $E$ holds for a twin with probability at most $\varphi$. Then

```math
S/k\ge(1-\gamma)\left(\frac{\Lambda+\log|F|}{g}+\log V'\right)-\frac{h(\gamma)}{g}.
```

If $G$ need not read the pattern and values, then $S/k\ge((1-\gamma)\Lambda-h(\gamma))/g$.

(b) In the statistical model, let a unit be $(A,c,v)$, with the channel $c$ uniform in $[n]$ and independent of the rest. Suppose that with probability at least $1-\eta$, $\mathsf{Deb}(A)\ne 0$ and $A$ reads $(c,v)$. Suppose also that there is an idle world with $P'[\mathsf{Deb}\ne 0]\le\varepsilon$. Then

```math
S/k\ge(1-\eta)\log\frac{nV}{\varepsilon+\delta}-h(\eta).
```

*Proof.* (a) Test "$`E`$ holds and the read is right" on the whole unit. Under the product distribution $G$ is a twin, and the pattern and values are independent of its run. So the test passes with probability at most $\varphi/(|F|V^{\prime g})$, and Lemma 1 bounds $S/(k/g)$. Without the read, test $E$ alone.

(b) Test "$`\mathsf{Deb}\ne 0`$ and the read is right". By Lemma 5(b), this has probability at most $(\varepsilon+\delta)/nV$ under the product distribution. ∎

Part (a) is the payee's side and part (b) the payer's. Whether they add is open. Part (a) covers three kinds of collateral.

*Withholding.* If the $m$ largest receipts are withheld, take $g=m+1$, $L=0$ and $V'=V$. Nobody has to register, so of the three kinds this is the only one with free trials, and it applies to stateless wallets. When payers and values are hidden, the steps of the transfer lemma carry it to large $V$, with a slot read as the $g$ payments of one unit. With $T=64$ and hidden 40-bit values, withholding one receipt lowers the credit term from 20.6 bytes to 13.1. Section F builds a table in this spirit, whose checks have 67 bits in place of 128, provided that each group has a receipt withheld in every such table.

*A payer's lock.* Let payments be capped at $D$, and let the payer *lock* $L=mD$, leaving it on deposit to cover $m$ false receipts. Take $g=m+1$ and values in $(L/g,D]$, so that their sum exceeds $L$. For $V$ evenly spaced values up to $D$, that leaves about $V'=V/(m+1)$. In the idle world the payer leaves with all but $L$, so $E$ creates value, and $\varphi$ is $\delta$ plus the probability that supply integrity fails. A lock needs a registered $G$, since an unregistered payee that can cash one receipt falls under Theorem 6(iii). For secrets derived from a seed we expect $\delta$ to be near 1, as after Theorem 6, and the bound then says little.

*A payee's bond.* A payee's own refundable bond is the case $g=1$, with $L$ the bond.

Part (b) shows what it costs to protect idle payers from an attacker, as well as from bad luck. Let an adversary run one period, at work $kW_0$, against $R$ idle payers. At $\lambda$-bit security, it harms one of them with probability $\rho\le kW_0/2^{\lambda}$. Lemma 5(d) then gives $\log nV+\lambda-\log(2kW_0/R)$ bits, up to the error terms and capped by $\log(nV/\delta)$. A ledger that keeps less can promise only a bounded loss, or a price for each trial.

### Choosing the best of many periods

Whoever assembles a period last can try many versions of it in private, and publish one that happens to contain a false receipt. The fewer bits a period holds about a group, the sooner such a version turns up. This can be repeated period after period, provided that each is judged by itself.

**Theorem 10 (resampling separable periods).** Fix $C$. Let the group $G$ be an unregistered, uniform $\kappa$-bit seed, and let $i\in[\tau]$ index periods, each of which pays at most $k$ groups. Let $P_i(\cdot\mid G)$ be the distribution of the kept data $\sigma_i$ when $G$ is paid in period $i$, let $P_i$ be its marginal, and let $\beta\ge I(\sigma_i;G)$. These distributions do not depend on what other periods keep. Let $`\mathsf{Ev}_i(G,\sigma_i)`$ be a deterministic test for evidence of payment, of work $W$, that reads no other period. Suppose that it passes with $P_i(\cdot\mid G)$-probability at least $1-\gamma$ for every $G$, and that the last mover can sample $P_i$ offline at work $kW_0$ and publish the sample that it likes.

For $\alpha>0$, put $b=(1+\alpha)(\beta+1)/(1-\gamma)$. Then, at work $\tau(kW_0+W)\lceil 2^b\rceil$, the expected share of periods in which $G$ obtains evidence without being paid is at least

```math
(1-1/e)\,\frac{\alpha}{1+\alpha}-k\lceil 2^b\rceil\,2^{-\kappa}.
```

*Proof.* Let $`\varphi_i(G)=P_i[\mathsf{Ev}_i(G,\sigma_i)]`$. As in Lemma 1,

```math
\mathrm{KL}(P_i(\cdot\mid G)\Vert P_i)\ge(1-\gamma)\log\frac{1}{\varphi_i(G)}-1.
```

The mean of the left side over $G$ is $I(\sigma_i;G)$, so $\mathrm{E}\log\frac{1}{\varphi_i}\le(\beta+1)/(1-\gamma)$. By Markov's inequality, $\varphi_i(G)\ge 2^{-b}$ with probability at least $\alpha/(1+\alpha)$. Draw $G$ once, and sample each period up to $\lceil 2^b\rceil$ times. If $\varphi_i\ge 2^{-b}$, all the samples fail with probability at most $1/e$. A sample might pass because it really pays $G$. But the samples are independent of $G$ and pay at most $k\lceil 2^b\rceil$ groups in all, so this has probability at most $`k\lceil 2^b\rceil\,2^{-\kappa}`$. ∎

The subtracted term is at most the work divided by $2^{\kappa}$, which is negligible for a 256-bit seed. So if one piece of evidence earns credit, an unregistered group needs about $\lambda-\log(kW_0+W)$ bits in each period in which it is paid. A single sample shows this, since Jensen's inequality gives $`\mathrm{E}\,\varphi_i\ge 2^{-(\beta+1)/(1-\gamma)}`$. If credit takes evidence from two periods, the small share matters. With expected share $s$, at least two of $\lceil 2/s\rceil$ periods give evidence with probability at least $s/2$. Work divided by success probability is then about $4/s^2$ times the work for one period, and at our parameters the bound falls by about 15 bits. Either way it is weak, since it charges a whole period's work for every sample (Section H). The case of periods that cannot be judged separately is open.

A registered group may need fewer bits. If the ledger openly names each payee by its position among $2^{32}$ accounts, then 32 bits are enough, because every sample that names an account really pays it.

## E. Certificates under added cells

Suppose that a payer makes equal payments to one payee out of a deposit, and counts them by writing one cell for each. When they settle, the payee shows that the count is at least some number, and the payer shows that it is at most some number. If cells are recognized by short checks, then a cell that nobody wrote may seem to be present, though a written cell never goes missing. As in Section C, this creates no value as long as the payee's number cannot exceed the payer's. How many cells must each of them show?

The obvious certificates for a count $y$ are "cell $y$ is present" and "cell $y+1$ is absent". They fail: if nothing was paid and cell 3 is falsely present, then the payee shows 3 and the payer shows 0. One repair is to have both follow the same binary search. Here is one for counts up to 5, which starts at cell 3.

| Count | 0 | 1 | 2 | 3 | 4 | 5 |
|-|-|-|-|-|-|-|
| Cells that the payee shows present | none | 1 | 1, 2 | 3 | 3, 4 | 3, 5 |
| Cells that the payer shows absent | 1, 3 | 2, 3 | 3 | 4, 5 | 5 | none |

Each of the payee's certificates shares a cell with the payer's certificate for every smaller count, so the two can never both be accepted. Neither side shows more than two cells, and with two cells a side, six counts are the most possible.

In general, a *table* is the set of cells that are present. A *lower certificate* for a number is a set of cells, and is accepted on the tables that contain it. An *upper certificate* is a pair of sets $(P,B)$, and is accepted on the tables that contain $P$ and miss $B$. The states $`y_1<\ldots<y_J`$ have tables $T_1,\ldots,T_J$. On $T_i$, a lower certificate $A_i$ for $y_i$ is accepted, with $|A_i|\le a$, and so is an upper certificate $(P_i,B_i)$ for $y_i$, with $|B_i|\le a'$. The system is *sound under added cells* if, on every superset of a $T_i$, each accepted lower number is at most each accepted upper number.

Part (a) below comes down to the inequality for skew set pairs of Lovász (1977), [Frankl](https://doi.org/10.1016/s0195-6698%2882%2980025-5) (1982) and [Kalai](https://doi.org/10.1007/bf02761162) (1984).

**Theorem 11 (skew set pairs).**

(a) A system that is sound under added cells has $J\le\binom{a+a'}{a}$ states.

(b) Equality is attained by a system that writes one new cell per state, and is sound on all tables.

*Proof.* (a) $A_i$ lies in $T_i$, so it misses $B_i$. If $i>l$ and $A_i$ missed $B_l$, then the table $T_l\cup A_i$ would accept the lower number $y_i$ and the upper number $`y_l<y_i`$. So $A_i$ meets $B_l$ whenever $i>l$.

Pad all the sets with new cells to sizes exactly $a$ and $a'$, and identify the cells with distinct real numbers. Let $z_i\in\mathbb{R}^{a+1}$ be the coefficients of $`\prod_{t\in A_i}(X-t)`$, and put

```math
\Phi_l(z)=\prod_{t\in B_l}\sum_{d=0}^{a}z^{(d)}t^d,
```

where $z^{(d)}$ is coordinate $d$ of $z$. Then $\Phi_l(z_i)=0$ exactly when $A_i$ meets $B_l$. Suppose that $\sum_l\omega_l\Phi_l=0$, and that $i$ is the largest index with $\omega_i\ne 0$. Evaluating at $z_i$ leaves only $\omega_i\Phi_i(z_i)$, which is not zero. So the $\Phi_l$ are linearly independent. They are homogeneous polynomials of degree $a'$ in $a+1$ variables, and that space has dimension $\binom{a+a'}{a}$.

(b) The tree $\mathcal{N}(a,a')$ is a leaf if $aa'=0$. Otherwise its root is a cell, with left subtree $\mathcal{N}(a,a'-1)$ and right subtree $\mathcal{N}(a-1,a')$. By Pascal's rule it has $\binom{a+a'}{a}$ leaves, which we number from 0, left to right. Each path has at most $a$ right turns and $a'$ left turns. The lower certificate of a leaf is the set of cells where its path turns right. Its upper certificate has $P$ empty, and $B$ the set of cells where the path turns left.

For any table, let $\Gamma$ be the leaf reached by going right exactly at the cells that are present. Both certificates of $\Gamma$ are accepted. An accepted lower leaf is at most $\Gamma$, because its path cannot turn right where that of $\Gamma$ turns left. In the same way, an accepted upper leaf is at least $\Gamma$.

Finally, order the cells with each root between its left and right subtrees, and let leaf $i$ have the table made of the first $i$ cells. A subtree with $l$ leaves has $l-1$ cells, so the root is present exactly when $i$ is at least the number of leaves on its left. Induction gives $\Gamma=i$. ∎

The tree keeps the books balanced, but it does not keep them near the truth. In the example, a false cell 3 moves $\Gamma$ from 0 to 3. In general, a false root moves it from 0 past the whole left subtree, which holds a share $a'/(a+a')$ of the leaves, and $a$ false cells can move it to the last leaf. So with certificates of equal size, a payer who counts with this tree must lock about half the range to cover even one false cell.

## F. False hits in a salted table

Theorem 9 leaves room for checks of about $\lambda/g$ bits, if it takes $g$ false receipts to create value. Can checks so short hold against an attacker who chooses what goes into the ledger?

Suppose that we keep a short hash, or *key*, of each ticket that was paid. An unpaid ticket *hits* if its key is among those kept. With a fixed hash function, an attacker can take a group's tickets one at a time, search for another string with the same key, and have that string paid. Then $g$ hits cost only $g$ separate searches. So we salt the keys with a hash of the whole list of paid strings. Any change to the list now redraws every key. So $g$ hits in one table must all come from one draw, and their probabilities multiply.

**The salted table.** Let $H_s$ and $H_t$ be random oracles with 256-bit outputs, and let $\mathcal{R}$ be a third random oracle. A group $G$ has the tickets $t_i=H_t(G,i)$, for $i\in[T]$. A list $\mathsf{Li}$ holds $n$ *listed* strings, and its salt is $s=H_s(\mathsf{Li})$.

In the main example, $\mathcal{R}(s,t)$ is a key of $\lceil\log n\rceil+b$ bits, and the table keeps the keys of the listed strings in sorted order. An unlisted ticket hits with probability at most $p=2^{-b}$, so we call these *$`b`$-bit checks*. Sorting saves most of the extra $\log n$ bits. For $n$ a power of two, the keys take

```math
\log\binom{n2^b+n-1}{n}\le n\log\big(e(2^b+1)\big)
```

bits, or about $b+1.44$ each.

The lemma allows other rules too. For each pair $(\mathsf{Li},G)$, let $F$ be a family of $g$-subsets $\pi$ of $[T]$ whose tickets are distinct and unlisted, with each index in at most $\Delta$ of the sets. The family may depend on $H_s$ and $H_t$, but not on $\mathcal{R}$. Whether $\pi$ *hits* is a function of the values $\mathcal{R}(s,t_i)$ for $i\in\pi$, and $\mathcal{R}(s,t)$ for listed $t$. For every choice of the listed values, $\pi$ must hit with probability at most $p^g$ when its own $g$ values are uniform. In the main example, $\pi$ hits if all of its tickets do.

The encoding of $G$ begins with a domain tag and $(b,g,T)$. That of $\mathsf{Li}$ begins with the same fields, then $n$, the period, and whether the salt is a single hash or a tree. In a tree, these fields enter the root call. So different tags, periods and widths have separate salts. We take $F$ to be empty unless the common fields agree. If several parameter sets are in use, read $g$, $n$ and $\Delta p^g$ below as their largest values.

**Lemma 12 (false hits, classical queries).** An adversary with $q$ queries outputs $(\mathsf{Li},G,\pi)$, such that $\pi\in F$ and $\pi$ hits, with probability at most

```math
(q+g)\Delta p^g+\frac{(q+2g+1)^2}{2^{257}}.
```

If the salt is instead the root of a binary tree of at most $2n$ calls of $H_s$, whose inputs carry their level, then the last term is $3(q+2g+2n)^2/2^{257}$.

*Proof.* The idea is that a query $\mathcal{R}(s,t)$ commits the adversary to a list and a group before it sees the answer. Append the queries $H_s(\mathsf{Li})$, then $H_t(G,i)$ and then $\mathcal{R}(s,t_i)$ for $i\in\pi$, and drop repeats. There are now $q'\le q+2g+1$ queries, at most $q+g$ of them to $\mathcal{R}$.

Call the run bad if an answer of $H_s$ equals an earlier answer of $H_s$ or the first argument of an earlier $\mathcal{R}$-query, or if the same holds for $H_t$ and the second argument. Each earlier query excludes at most one value, so the run is bad with probability at most $q^{\prime 2}/2^{257}$.

Let $(s,t)$ be the $a$-th $\mathcal{R}$-query. Suppose that earlier queries gave preimages of $s$ and $t$, and let $\mathsf{Li}$ and $(G,i)$ be the first ones. Let $\Omega_a$ be the event that they exist, and that some $\pi\in F$ containing $i$ hits, although none of its points $`(s,t_{i'})`$ was queried before. Condition on $H_s$, $H_t$, the adversary's randomness, the history before this query and the listed values under $s$. For each of at most $\Delta$ sets, the $g$ points are distinct, unqueried and unlisted, so their values are uniform and independent. Hence $\Pr[\Omega_a]\le\Delta p^g$.

In a winning run that is not bad, take the first $\mathcal{R}$-query among the $g$ points of $\pi$. Both preimages are queried at some time. Since the run is not bad, they are unique and were queried earlier. So some $\Omega_a$ holds.

For the tree, append all its calls, and also call the run bad if an answer equals either child field of an earlier $H_s$-query. Each earlier query then excludes at most three values. In a run that is not bad, each child was queried before its parent, so descending from $s$ through earlier queries yields $\mathsf{Li}$ uniquely. ∎

The lemma counts unlisted tickets only. A listed string that is a ticket twice, for two groups or for two indices of one group, also gives a false receipt. That is a collision of $H_t$, which the proof counts as a bad run, so the last term covers it too.

The adversary has to name $\pi$. If $F$ can be computed from the list and the tickets, then the same bound with $q+2T+n+1$ in place of $q$ covers the mere existence of a hitting set under a single-hash salt, since that many queries reveal the salt, all the tickets and all the values.

When $F$ holds all the $g$-subsets, $\Delta=\binom{T-1}{g-1}=|F|g/T$, and the first term is about $q/2^{\lambda}$ at $gb=\lambda+\log\Delta$. For two hits among 64 tickets, that gives $b=67$. This total exceeds the $\Lambda+\log|F|$ of Theorem 9(a), at $W=T$, by only $\log g$ bits. So the table nearly meets that term of the lower bound, although it is only one part of a ledger.

### Hits in different tables

Lemma 12 needs all $g$ hits to lie in one table. A single false hit in our table is cheap if any group will do: a made-up ticket hits with probability about $2^{-b}$, so one turns up in about $2^b$ queries. A second hit for the same group is harder to get, but in another table it can be sought separately. So a design that uses these tables needs collateral for each group in each table. To see what happens otherwise, we estimate the cost of two hits for one group in two tables, for an attacker who can get new salts for free. We count the queries for keys and salts.

Take $x$ tickets, with $x$ well below $n$ and $2^b$. Computing their keys and the whole table under a new salt costs about $n$ queries, and finds a hit with probability about $x/2^b$, so a hit costs $n2^b/x$. For a fixed group $x=T$, and two tables cost $2n2^b/T$. An attacker who can make up groups does better. It finds $y$ groups that each hit a table already kept, at cost $y2^b$, and then searches for a second table with all $x=yT$ of their tickets. Taking $y=\sqrt{n/T}$ gives a total of

```math
2^{b+1}\sqrt{n/T}.
```

With $b=67$, $T=64$ and $n=2^{29}$, that is $2^{79.5}$ queries, against about $2^{128}$ within one table. In [experiments on small tables](../../code/wallets/kept-bytes-short-names/salted_table.py), the average costs match both estimates to within half a bit. Smaller tables make both attacks cheaper. If the attacker may publish tables of only $T$ keys, a new salt costs about $2T$ queries, and two hits cost about $2^{b+2}$ even for a fixed group.

### Quantum queries

We can handle quantum queries for a simpler table, in which the oracle takes the list and the group themselves, rather than their hashes.

**Lemma 13 (quantum queries to an indexed oracle).** Let one random oracle $O(\mathsf{Li},G,i)$ give the values, and let lists hold pairs $(G,i)$. Let every family be independent of $O$, and have at most $|F|$ sets of unlisted indices. An adversary with $q$ quantum queries finds a pair $(\mathsf{Li},G)$ with a hitting set with probability at most $8(2q+1)^2|F|p^g$.

*Proof.* We use the generic search bound, in the form given by [Kiltz, Lyubashevsky and Schaffner](https://eprint.iacr.org/2017/916) (Lemma 2.1). If bits are independent, and each is 1 with probability at most $\omega$, then $Q$ quantum queries find a 1 with probability at most $8\omega(Q+1)^2$.

Fix the values at all listed points, and mark $(\mathsf{Li},G)$ if some set hits. The marks depend on disjoint oracle points, so they are independent, and each has probability at most $|F|p^g$. For each pair and each possible mark, privately sample the unlisted values conditioned on that mark. Answer a query by computing the mark, reading the sample and uncomputing the mark. This takes two queries to the marks, and has exactly the distribution of $O$. ∎

Carrying Lemma 13 over to hashed salts and tickets is open, so the bound for the salted table itself is classical. The indexed table is only a model, since a restore would need the whole list, and the list holds the groups' secrets. In the salted table, if no receipt is withheld, wider checks alone do not withstand $2^{128}$ quantum queries. With 256-bit tickets, [about $2^{85}$](../../conventions.md#profiles-p1-and-p2) of them find a ticket shared by two groups, and that creates value.

## G. Short names

Much of what a shielded ledger keeps is identifiers, such as nullifiers, which an owner holds in secret and later shows once. They have 256 bits, though 32 would be enough to tell $2^{32}$ of them apart. Could each holder have a short *name* instead? Two holders should almost never get the same name, and when a name is shown, nobody should be able to tell whose it is.

A registrar can hand out 32-bit names with no collisions, but it knows who has which. Holders can pick names at random and tell nobody, but then they need 72 bits for each to collide with probability only $2^{-40}$. Theorems 14 and 15 say what it takes to have names that are both dense and private. The rest of the section supposes that such names can be dealt, and asks how a ledger could use them and what a name still reveals about when it was dealt.

### Hiding names from all the helpers

Let any number of helpers coordinate the holders. Suppose that they pool their views, know which holder they are talking to, and have unlimited computation. Once their transcript is fixed, the holders are independent of each other. If two of them might each have a certain name, as far as the helpers can tell, then sometimes both will have it. So doubt about who has a name turns into collisions, and only a sparse space makes those rare. This is part (a) below. In our example it asks for 70 bits, even if the helpers may guess right half the time. Of the 72, coordination saves at most two.

If dense names can be hidden from efficient helpers, we get key agreement. Bob plays one holder, and Alice plays everyone else. Bob then sends his name and a random one, in random order. In a crowded space, Alice often recognizes the random one as a name of her own, and so learns the order. An eavesdropper who cannot link names does not. This is part (b), and part (c) follows because classical key agreement from a random oracle is at best quadratically secure.

Formally, $N$ holders end with names $n_u\in[M]$, which are later shown in the clear. The *collision rate* is

```math
\chi=\frac{1}{N}\,\mathrm{E}\,\big|\{(u,u'):u\ne u',\ n_u=n_{u'}\}\big|.
```

**Theorem 14 (names hidden from all helpers).**

(a) *Statistical model.* Let each holder's randomness be independent of all other randomness, and let holders exchange messages only with helpers and a public board. Let $E$ be the joint view of all the helpers and the board over all sessions, with each message labeled by its holder. For uniform $u$, a guesser with unlimited computation outputs $u$ from $(E,n_u)$ with probability at least $1-\sqrt{\chi M/N}$. So holding its success to at most $s$ needs

```math
\log M\ge\log N+\log\frac{1}{\chi}-2\log\frac{1}{1-s}.
```

The bound is approached for every failure rate of the guesser.

(b) *Standard model, with any primitives.* Let holder $u$ have randomness independent of all others, and let $E_u$ be everything that it sends or reads. Let $Y\subseteq[M]$ be a set of fixed size $\alpha M$, computed from the joint view of all other parties, such as a subset of the other holders' names. Let $`\chi'=\Pr[n_u\in Y]<1`$. In the *linking game*, a party is given $E_u$, and the pair of $n_u$ and a uniform $j\in Y$ in random order. Suppose that no efficient party tells the order with probability above $\frac{1}{2}+\eta$.

Then there is a protocol between Alice and Bob, over a public channel, that concludes with probability at least $\alpha(1-\chi')$. Given that it concludes, their output bits differ with probability at most $\chi'/(\alpha(1-\chi'))$, and an efficient eavesdropper guesses Bob's bit with probability at most $\frac{1}{2}+\eta+\chi'/\alpha$. This gives key agreement if $\eta$ and $\chi'$ are negligible, $N$ and $1/\alpha$ are polynomial, and Alice can test membership in $Y$ efficiently.

(c) *Oracle model.* In the setting of (b), let $u$ make $n_B$ queries, and all other parties together $n_A$. Fix $`0<\delta<1-\chi'`$, and let the bound on the linking game hold against unlimited computation with $`400\,n_An_B/\delta^2`$ queries. Then

```math
\alpha\left(\tfrac{1}{2}-\eta-\chi'\right)\le\chi'+\delta.
```

*Proof.* (a) A value of $E$ occurs exactly when the helpers' part is consistent and each holder's randomness produces its recorded messages from those that it received. This is a product condition, so given $E$, the holders' randomness and hence their names are independent.

Let $\mu_u$ be the distribution of $n_u$ given $E$. Put $w_j=\sum_u\mu_u(j)$ and $c_j=w_j^2-\sum_u\mu_u(j)^2$. Then $0\le c_j\le w_j^2$ and $\mathrm{E}\sum_jc_j=N\chi$. On seeing name $j$, guess $u$ with probability $\mu_u(j)/w_j$. By Cauchy–Schwarz and Jensen's inequality, this fails with probability

```math
\frac{1}{N}\,\mathrm{E}\sum_j\frac{c_j}{w_j}\le\frac{1}{N}\,\mathrm{E}\sum_j\sqrt{c_j}\le\frac{1}{N}\sqrt{MN\chi}.
```

To approach the bound, let $\vartheta N$ holders pick privately and uniformly among $g$ names, and give the others distinct public names. Every guesser fails with probability at least $\vartheta-1/N$, and $\chi M/N\to\vartheta^2$ as $N$ and $g/N$ grow.

(b) Bob runs $u$, and Alice runs everyone else, so she knows $Y$. Bob draws a uniform $j\in[M]$ and a bit, and sends $n_u$ and $j$ in the order that the bit gives. Alice announces the event $K$ that exactly one entry is in $Y$. In that case the protocol concludes, and she takes the other entry for $n_u$.

The event $`\Upsilon=\{j\in Y\}`$ has probability $\alpha$ and is independent of the run. Given $\Upsilon$, the name $j$ is uniform in $Y$, as in the linking game. With $`\Phi=\{n_u\in Y\}`$, the event $K$ holds when exactly one of $\Upsilon$ and $\Phi$ does. So $\Pr[K\cap\Upsilon]=\alpha(1-\chi')$, and Alice errs only on $K\setminus\Upsilon\subseteq\Phi$. The distributions given $K$ and given $\Upsilon$ are at distance $1-\Pr[K\cap\Upsilon]/\max(\Pr K,\alpha)$. This is either $\chi'$ or $\Pr[K\setminus\Upsilon]/\Pr K$, and so at most $\chi'/\alpha$. For key agreement, repeat independent runs until one concludes.

(c) We use Theorem 3.1 of [Barak and Mahmoody](https://eprint.iacr.org/2008/032). If the outputs of a two-party oracle protocol agree with probability $\rho>\delta$, then an eavesdropper with $`400\,n_An_B/\delta^2`$ queries outputs Bob's value with probability at least $\rho-\delta$.

Run the protocol of (b) once, with both outputs $\bot$ outside $K$. Then $\rho\ge 1-\chi'$, so this eavesdropper is wrong with probability at most $\chi'+\delta$. Now run it in the linking game, and tell it that $K$ was announced. Given $\Upsilon$, it misses Bob's bit with probability at least $\frac{1}{2}-\eta$, and what we told it is true outside $\Phi$. So in the protocol it is wrong with probability at least $\alpha(\frac{1}{2}-\eta-\chi')$. ∎

Part (c) is the one that constrains designs built from hashes alone. It applies when the hash is used as a black box, and so also to the stripped scheme of Lemma 4. Part (a) does not cover hashes or proofs that hide only computationally, and we expect it to be vacuous once a commitment and a name come from one seed. Part (b) rules out nothing for a design that already has a KEM, unless the KEM only encrypts links, which hides nothing from the helpers at their ends.

The theorem leaves several ways out, besides long names. Sessions could be anonymous, and [Ishai, Kushilevitz, Ostrovsky and Sahai](https://eprint.iacr.org/2006/084) show how much can be built from anonymity. Users could reshuffle a list of rerandomizable commitments, as in the work of [Fauzi, Meiklejohn, Mercer and Orlandi](https://eprint.iacr.org/2018/990) on Quisquis, of [Boneh, Eskandarian, Hanzlik and Greco](https://eprint.iacr.org/2020/025) and [Boneh, Partap and Rotem](https://eprint.iacr.org/2023/1241) on secret leader election, and of [Larsen, Obremski and Simkin](https://eprint.iacr.org/2022/560) on distributed shuffling. Or we could assume that the helpers do not all collude.

### Dealing names like cards

Suppose, then, that some servers shuffle a deck of names and deal them to users. How many may be corrupt? Throughout, corrupt parties are *semi-honest*: they follow the protocol and pool what they see. Any of the users may be among them. Three servers with one corrupt can deal with perfect privacy over private links. Two servers, either of which may be corrupt, need oblivious transfer to deal dense names with some left over.

To see why, deal one card each to Alice and Bob from a deck of three. Alice announces her card and one of the other two, in random order. Half the time the second card is Bob's, and he learns which is hers. Otherwise he cannot tell, and Alice does not know which case occurred. That is an erasure channel, from which oblivious transfer follows in a standard way.

The functionality $\mathcal{F}$ gives Alice and Bob a uniform pair of disjoint sets $S_A,S_B\subseteq[M]$, of sizes $k_A,k_B\ge 1$. The functionality $\mathcal{D}$ gives $N$ users the values of a uniform injection into $[M]$, each to its own user only. Protocols for $\mathcal{D}$ run among users and servers over private links, with no other setup. A protocol is *$`\epsilon`$-simulable* against one side if a simulator, given only that side's ideal output, can produce a view for it such that the triple (this side's view, this side's output, the other side's output) is $\epsilon$-close in the real and ideal runs. In the ideal run, both outputs are the functionality's. Closeness is meant in the statistical model or, with efficient simulators, in the standard model.

**Theorem 15 (dealing).**

(a) Let $M>k_A+k_B$, $\beta=k_B/(M-k_A)$ and $n=\lceil\lambda/\min(\beta,1-\beta)\rceil$. A protocol for $\mathcal{F}$ that is $\epsilon$-simulable against each side gives semi-honest one-of-two bit oblivious transfer from $n$ runs, in the same model, with error $n\epsilon+2e^{-\lambda}$. In the standard model, $\epsilon$ must hold against a distinguisher that also runs the other $n-1$ copies.

(b) Let $`2\le N<M`$, and let two sets of servers $Z_1$ and $Z_2$ cover all the servers. A protocol for $\mathcal{D}$ that is $\epsilon$-simulable against $Z_1$ and against $Z_2$, each with any users, gives such a protocol for $\mathcal{F}$, for every split $k_A+k_B=N$. This includes the case of no servers.

(c) If no two of the maximal corruptible sets, equal or not, cover all the servers, then $\mathcal{D}$ has a perfectly simulable semi-honest protocol ([Laur, Willemson and Zhang](https://eprint.iacr.org/2011/429), Theorem 4).

(d) If $M=k_A+k_B$, then $\mathcal{F}$ is trivial.

*Proof.* (a) Start with the ideal $\mathcal{F}$. Alice draws $j\in S_A$, $j'\notin S_A$ and a bit $b$ uniformly, and sends $j$ and $j'$ in the order that $b$ gives. Given her view, $j'\in S_B$ with probability $\beta$, and then Bob learns $b$, since $j\notin S_B$. Otherwise we call the copy *erased*. Exchanging $j$ and $j'$, both in $S_A$ and in their roles, and flipping $b$, is a bijection of the equally likely erased outcomes that preserves Bob's view. So in an erased copy, $b$ is uniform given that view.

Run $n$ copies. There is both a learned and an erased copy, except with probability $(1-\beta)^n+\beta^n\le 2e^{-\lambda}$, in which case Bob aborts. With choice bit $c$, Bob picks a uniform learned copy $I_c$ and a uniform erased copy $`I_{1-c}`$, and sends $(I_0,I_1)$. The erasures are independent, identically distributed and independent of Alice's view, so this is a uniform ordered pair of distinct copies for both values of $c$. Alice, whose inputs are $x_0$ and $x_1$, sends $`x_0\oplus b_{I_0}`$ and $`x_1\oplus b_{I_1}`$. Bob gets $x_c$, while $`x_{1-c}`$ is masked by a uniform bit. Now replace $\mathcal{F}$ by the protocol one copy at a time, at cost $\epsilon$ each.

(b) Alice runs $Z_1$ and $k_A$ users. Bob runs the other users and the other servers, which lie in $Z_2$. Each outputs the set of their users' names. A simulator assigns its set to its users uniformly, and runs the given simulator.

(c) The servers shuffle a secret-shared deck once for each maximal corruptible set, by a permutation that this set does not learn. Encode names in a finite abelian group. The vector $x$ of all $M$ names is shared as $\sum_Zx_Z$, with one share for each maximal set $Z$, held by all the servers outside $Z$. The first sharing is public. The pass for $Z$ has three steps.

1. A server outside $Z$ draws a permutation $\pi_Z$, and sends it to all the servers outside $Z$.
2. For each $Z'$, a server outside $Z\cup Z'$ splits $`x_{Z'}\circ\pi_Z`$ into uniform parts, one for each $Z''$, and sends part $Z''$ to the servers outside $Z''$.
3. Each new share is the sum of its parts, so $x$ becomes $x\circ\pi_Z$.

After the last pass, user $u$ receives entry $u$ of every share.

Fix a corrupt set $`Z^{*}`$. An honest splitter's parts, other than part $`Z^{*}`$, are fresh uniform values. A corrupt splitter acts only in passes $`Z\ne Z^{*}`$ and on shares $`Z'\ne Z^{*}`$. By induction, the view of $`Z^{*}`$ and every share except $`x_{Z^{*}}`$ are functions of fresh values, the randomness of $`Z^{*}`$, and the $\pi_Z$ with $`Z\ne Z^{*}`$. So given all these, $`\pi_{Z^{*}}`$ is uniform, and with it the total permutation. A corrupt user's entry of $`x_{Z^{*}}`$ is its name minus its other entries.

(d) Alice draws $S_A$ and sends it. ∎

The reduction in (a) is efficient only if $\beta$ and $1-\beta$ are at least inverse polynomial. In (b) we may choose the split, and the best is $k_B=\min(M-N,N-1)$, with $\beta=\min\big(\frac{1}{2},\frac{N-1}{M-1}\big)$. So the names must be dense, but one left over is enough, and $n=2\lambda$ whenever $`M<2N`$. For sparse names each side may pick alone, with $\epsilon$ about $k_Ak_B/M$, and then $n\epsilon$ exceeds 1.

### What a ledger could do with dealt names

Suppose that an ideal dealer gives every record on an abstract ledger a fresh secret name, which the record's writer can decode. An account can then be a linked list. It writes its next record at the *cell* with that name, and validators allow one record per cell, so the short name does the job of a nullifier. If the account has no name, or its name has *expired* and is no longer writable, it falls back on a full-length identifier.

To stay short, these pointers carry no check, so someone who decodes another writer's record gets an arbitrary name, which may well be in use. Lemmas 16 and 17 show that nobody can write under another's name in this way, if each account must follow its list from a record that is provably its own. Nor can an account fork its own list, if every record with a pointer sits at a cell or at a full-length identifier, and the identifier is accepted only at the point that the list has reached, and only once there. Theorem 18 bounds what a name reveals when it is shown.

**The ledger.** Records have *ranks* $p=0,1,\ldots$ in the final order of the chain. Record $p$ has

- a *location*, which is a cell $n$, a *wide location* $(a,i)$ for an identity $a$ and a counter $i$, or neither;
- a writer, the identity $\mathrm{wid}(p)$;
- a dealt name, $\mathrm{row}(p)$; and
- a final status, *filled* if it carries a pointer and *null* otherwise.

An identity $a$ decodes the pointer $\mathrm{dec}(a,p)$ from record $p$. The statement $`\mathrm{Own}_t(n,a)`$ says that $a$ owns the name $n$ by rank $t$. Two rules derive $`\mathrm{Own}_t(\mathrm{dec}(a,p),a)`$ from a filled record $`p<t`$. *Entry* applies if $p$ is not at a cell and $\mathrm{wid}(p)=a$. *Hop* applies if $p$ is at a cell $n$ for which $`\mathrm{Own}_t(n,a)`$ is derived. A hop does not look at the writer.

A *walk* of $a$ follows its list. It is a triple $(i,\phi,\Pi)$, made of an *ordinal* $i$, a name $\phi$ or $\bot$, and the list $\Pi$ of the ranks passed so far. Its location is cell $\phi$, or $(a,i)$ if $\phi=\bot$. It starts at $(0,\bot,\text{empty})$, and moves by two rules.

- *Hit.* If record $p$ is at the location, go to ordinal $i+1$ and append $p$. Set $\phi$ to $\mathrm{dec}(a,p)$ if $p$ is filled, and to $\bot$ if it is null. We call this value the *head* of the new list. The head of the empty list is $\bot$.
- *Expire.* If no record is ever at cell $\phi$, set $\phi=\bot$.

A *spend* of $a$ at ordinal $i$ is a record at the location of a walk of $a$ with ordinal $i$. We use the following hypotheses.

- **(H1)** No name is dealt twice, even at different times: $\mathrm{row}$ is injective over all records.
- **(H2)** If $p$ is filled, then $\mathrm{dec}(\mathrm{wid}(p),p)=\mathrm{row}(p)$. Other decodings are arbitrary.
- **(H3)** If $p$ is at cell $n$, then $`\mathrm{Own}_p(n,\mathrm{wid}(p))`$ is derived.
- **(H4)** Each cell and each wide location holds at most one record.
- **(H5)** A record at $(a,i)$ has writer $a$.
- **(H6)** A filled record has a location, and a record at $(a,i)$ is a spend of $a$ at ordinal $i$.

In a real ledger, the conditions on the writer in entry and in (H5) would need binding values of full length, and a writer would prove (H3) and (H6). To apply *Expire*, it would show that the name expired with its cell empty, and validators would accept no record at that cell afterwards.

**Lemma 16 (one owner).** Under (H1) to (H3), if $`\mathrm{Own}_t(n,a)`$ is derived, then $n=\mathrm{row}(p)$ for some $`p<t`$ with writer $a$. So a name has at most one owner, and a record at an owned cell has that owner as its writer.

**Lemma 17 (one thread).** Under (H4), all walks of $a$ at one ordinal have the same list, each ordinal has at most one spend, and a walk at ordinal $l$ lists every spend below $l$. Under (H1) to (H3) and (H5), every listed record has writer $a$. Under (H3), (H5) and (H6), every record with a location is a spend of its writer.

Both lemmas are [proved in Lean](../../lean/wallets/kept-bytes-short-names/RankedRecords.lean). The main step of Lemma 16 is a hop through a record $p$ at cell $n'$. By induction, $n'$ was dealt to a record of $a$, and by (H3) also to a record of $\mathrm{wid}(p)$. So (H1) makes $a$ the writer of $p$, and (H2) applies. For Lemma 17, a walk's $\phi$ is either the head of its list or $\bot$ in place of a head that is never written, so two walks with the same list can meet records only at the same location. Without (H6) an account can fork its list, by writing a filled record at a wide location that its walk never reaches and starting a second list there.

It remains to ask whether a shown name points back to the record that received it. Let the dealer work in *rounds* of $B$ ranks, and let each round draw its names from a sliding window of $G$ public batches, or *cohorts*. A name's cohort then says roughly when it was dealt. An adversary who learns most of a round's other names also learns something about the cohorts that remain. These are the two terms of Theorem 18.

**The swap game.** Let $f$ be a distribution on $G$ consecutive integers, with $Bf$ integral. The map $\mathrm{row}$ is uniform among the injections that send $Bf(r-y)$ ranks of round $r$ to names of cohort $y$. Fix ranks $p_0\ne p_1$, in rounds $r_0$ and $r_1$. The adversary adaptively asks for $\mathrm{row}(p)$ at other ranks, is shown $\mathrm{row}(p_c)$ once for a secret bit $c$, and may then ask for more. It leaves at least $\ell$ ranks of each of the two rounds unasked. Neither of the two names expires during the game.

**Theorem 18 (unlinkability of dealt names).** The adversary's views for $c=0$ and $c=1$ are within

```math
\mathrm{TV}\big(f(r_0-\cdot),f(r_1-\cdot)\big)+\sqrt{G/\ell},
```

and are identically distributed if $r_0=r_1$. For uniform $f$, the first term is at most $|r_0-r_1|/G$.

*Proof.* Label each rank by its cohort. Every labeling allows the same number of injections. So the rounds are labeled independently and uniformly, and for both values of $c$, each name revealed is uniform among the unrevealed names of its cohort. We may therefore give the adversary only labels, let it draw the names itself, and fix its randomness.

For a cohort $y$, let $\Sigma_y$ run the adversary with $y$ as the label shown. For a final transcript $t$ of $\Sigma_y$, the view $(t,y)$ has probability $`\Pr[t]\,X_y^c(t)`$, where $X_y^c$ is the share of label $y$ among the unasked ranks of round $r_c$. So the distance is $`\frac{1}{2}\sum_y\mathrm{E}_{\Sigma_y}|X_y^0-X_y^1|`$, which is 0 if $r_0=r_1$.

Put $f_y^c=f(r_c-y)$. The share $X_y^c$ is the conditional probability that $p_c$ has label $y$, so it is a martingale. Extend $\Sigma_y$ by asking ranks of round $r_c$ until exactly $\ell$ are left. By Jensen's inequality, this does not lower $\mathrm{E}|X_y^c-f_y^c|$. Whichever rank is asked, its label follows the current shares, so the $\ell$ labels left are a uniform sample without replacement. Their indicators of $y$ have variance at most $f_y^c$ and nonpositive covariance, so $\mathrm{E}|X_y^c-f_y^c|\le\sqrt{f_y^c/\ell}$. By Cauchy–Schwarz, these bounds sum over $y$ to at most $\sqrt{G/\ell}$, and the triangle inequality finishes the proof. ∎

This is weaker than hiding among all records. A name hides only among nearby rounds, and an adversary who floods a round with its own records makes $\ell$ small. With $G=64$ and $B=2^{23}$, the second term is 0.028 if one rank in a hundred is unasked, and 0.28 if one in ten thousand is. The theorem covers other writers' names that appear on chain by counting them as asked, so $\ell$ counts only ranks whose names stay unseen, and it shrinks as honest names are used.

The game shows only one of the two names. If both are shown, in the order that $c$ gives, the distance is at most twice the bound at $\ell-1$, and is still 0 if $r_0=r_1$. The ranks of a round are interchangeable, so we may suppose that a further rank $p_2$ of round $r_0$ stays unasked. Pass from the names of $(p_0,p_1)$ to those of $(p_0,p_2)$, which are distributed as those of $(p_2,p_0)$, and then to those of $(p_1,p_0)$. Each of the two steps is a swap game in which $p_0$ is asked.

## H. Parameters

We compute the figures at $\lambda=128$ with [floors.py](../../code/wallets/kept-bytes-short-names/floors.py), which optimizes free parameters on a grid. Figures that come in pairs are for 100 and 50,000 payments per second, in that order.

### Strangers (Theorems 6 and 7)

We take $V=2^{40}$, $\gamma=\eta=2^{-40}$, $\varepsilon=2^{-64}$, $W=T$, $q_2\le q_A$, $q=3q_A$ and $\delta_v=\delta(q)$, and optimize $\theta$ and $r$. After the transfer lemma, the credit term is $128+40-3$ bits, or 20.6 bytes.

The debit term also depends on counts of honest queries, which we assume. A period has $k=2^{29}$ and $2^{38}$ payments at $2^{16}$ queries each, so $q_A=2^{45}$ and $2^{54}$. By part (d) of the transfer lemma, $q_1$ need only cover one wallet, for which we take $2^{16}$. If instead a year of history is kept from the distinguisher, then $q_1=2^{48}$ and $2^{57}$, which the table calls "a year".

Above all, it depends on the level of privacy. We read 128-bit privacy against classical queries as $\delta(Q)=Q/2^{128}$. A bound that allows for quantum search on 256-bit keys, or a birthday term in the privacy proof, gives $Q^2/2^{256}$, and row 2 is the one that we quote. Rows 5 to 8 show how the lower bound would rise with still stronger privacy. The exponent 216 is 256 less a loss over $2^{40}$ targets. The "debit" columns give $\log\frac{1}{\delta'+\delta_v}$, which is nearly the debit term in bits, and $N$ is the learner's number of queries.

| Row | $\delta(Q)$ | $q_1$ | Bytes at 100 | Bytes at 50,000 | Debit at 100 | Debit at 50,000 | $\log N$ at 100 | $\log N$ at 50,000 |
|-|-|-|-|-|-|-|-|-|
| 1 | $Q/2^{128}$ | one wallet | 24.2 | 23.7 | 28.6 | 24.2 | 98 | 103 |
| 2 | $Q^2/2^{256}$ | one wallet | 25.4 | 24.7 | 38.4 | 32.5 | 108 | 111 |
| 3 | $Q^2/2^{256}$ | a year | 22.8 | 21.4 | 17.6 | 6.3 | 118 | 124 |
| 4 | $Q^2/2^{216}$ | one wallet | 23.8 | 23.1 | 25.4 | 19.6 | 94 | 97 |
| 5 | $Q/2^{256}$ | one wallet | 32.1 | 31.6 | 91.9 | 87.4 | 163 | 168 |
| 6 | $Q/2^{256}$ | a year | 30.1 | 29.0 | 76.0 | 67.1 | 179 | 188 |
| 7 | $Q/2^{216}$ | one wallet | 29.6 | 29.1 | 72.0 | 67.6 | 143 | 147 |
| 8 | $Q/2^{216}$ | a year | 27.7 | 26.5 | 56.2 | 47.3 | 159 | 168 |

In row 1, and in row 4 at the higher load, $`2k\,\delta`$ is too large for part (c) of the transfer lemma, so we assume a direct bound $\Delta(Q)\le Q/2^{128}$. The same part asks that the error $\nu'$ of Lemma 4 be at most about $9q_A/2^{128}$, or $2^{-80}$ and $2^{-71}$, which we assume. This error does not enter $\delta'$, since (T1) and (T2) are assumed for the stripped scheme. A further error of $2^{-80}$ in $\delta'$ would lower row 5 to 30.6 bytes. So would raising $\varepsilon$ to $2^{-40}$, which leaves the other rows as they are.

The credit terms for hidden values, 20.6 bytes here and 13.1 with one receipt withheld, need part (c) as well. Without a direct bound, it asks for an advantage of about $2^{-110}$ in each slot, at work $2^{48}$ and $2^{57}$. With only $\delta(Q)=Q/2^{128}$ in each slot, the proof of (c) with a larger $R$ loses about $\log k+2$ bits in place of three. The 20.6 bytes then become 17.1 and 16.0, less than the 18.7 and 17.6 of a workload within the supply.

More honest queries weaken the debit term. Suppose that proof of work, on headers that cover no proof bytes, brings $q_A$ to $2^{75}$. Then row 2 falls to 23.0 bytes at the lower load, and row 3 loses its debit term altogether.

A slow restore weakens the credit term, by $\log(W/T)$ bits. The choice $W=T$ is the best case for restores that try tickets, and none of our designs attains it. Every row falls by 2.5 bytes at $W=2^{20}T$, and by 4 and 5.1 bytes for a scan of a year's $2^{32}$ and $2^{41}$ records. If the payer's wallet also makes such a scan before it pays, on inputs that only it knows, then $q_1=2^{32}$ and $2^{41}$, and row 2 falls further, to 20.1 and 17.5 bytes. The other payers' scans leave $q_A$ as it is. They raise only $q$, to $3\cdot 2^{61}$ and $3\cdot 2^{79}$, and for row 2 the conditions of the transfer lemma still hold.

Key stretching weakens both terms. With $2^{32}$ queries in $\mathsf{Gen}$, we also have $q_1=2^{32}$, and $q_A=2^{61}$ and $2^{70}$. Row 2 then falls by 6.6 bytes, to 18.8 and 18.1, and rows 5 and 7 fall by 6.

With visible values within the supply, $\log V$ is about 22 and 13, and no transfer is needed. The credit term is then 18.7 and 17.6 bytes. Sorted 128-bit checks with visible values can be encoded in 19.1 and 18.0 bytes, so as a count of bits this is nearly tight.

The 79.7 and 80.3 bytes of [the thin ledger](../systems/thin-ledger.md), about three times row 2, are for debits filed under 256-bit tags. Those tags depend on a block hash, which is one obstacle to placing it in our model (see the remarks after Lemma 4).

### Channels (Theorem 8)

We take $k=M=2^{32}$ and $2^{41}$, a year's payments rounded up to a power of two, so $\log V$ is about 19 and 10 within the supply. We also take $w=256$, $n=64$ and $\zeta=2^{-10}$, and neglect $\gamma$ and $\eta$. The parties are registered, so free trials do not determine $\Lambda$, and we take the range 108 to 122 as a hypothesis. For comparison, free trials would give that range for restores of work $2^{20}$ down to $2^{6}$.

| Bound | Bytes at 100 | Bytes at 50,000 |
|-|-|-|
| (a), two probes: $f=0.156$ and $0.099$ | 14.0–15.5 | 13.7–15.3 |
| (b), $\varepsilon=2^{-64}$ | 10.4 | 9.2 |
| (b), $\varepsilon=2^{-40}$ | 7.4 | 6.2 |
| (c), $\kappa=256$ and $\varepsilon=2^{-64}$: $f=0.078$ | 15.1–16.8 | 14.0–15.6 |

Part (b) overtakes (a) at 7 to 12 probes for $\varepsilon=2^{-64}$, and at 12 to 18 for $2^{-40}$. A Merkle path in a table of this size has 32 or 41 words.

The probes are all the reads that decide the withdrawal, whoever makes them, and $M$ counts every cell that they can address. Suppose that the two reads are lookups by 256-bit tag among $k$ entries. A cuckoo hash table of $4k$ cells of 512 bits answers them in four probes, and (a) gives 12.0–13.2 and 12.2–13.6 bytes.

In the last row the payer is barely tied to its payees: by (d), any test that reliably recognizes its own keys also accepts a random key with probability about $1/16$ or more. A 256-bit seed can pick out at most 8 channels from among $2^{32}$, and with 8 channels $f$ is about $1/2$.

### Collateral (Theorems 9 and 10, Lemmas 12 and 13)

With $m$ receipts withheld, we take $g=m+1$, $W=T=64$, and all $g$-subsets as patterns. The second column below is Theorem 9(a) for hidden 40-bit values, after the transfer. The others give the check width $b$ at which the bound reaches about 1 after the stated number of queries. For Lemma 12 that refers to the first term, and Lemma 13 is for the indexed oracle only.

| Receipts withheld | Lower bound in bytes | Lemma 12, $2^{128}$ classical queries | Lemma 13, $2^{64}$ quantum queries | Lemma 13, $2^{128}$ quantum queries |
|-|-|-|-|-|
| 0 | 20.6 | 128 | 139 | 267 |
| 1 | 13.1 | 67 | 72 | 136 |
| 2 | 10.6 | 47 | 50 | 93 |
| 3 | 9.3 | 36 | 39 | 71 |
| 5 | 8.0 | 26 | 27 | 48 |

With one receipt withheld, the lower bound falls to 11.9 bytes at $W=2^{20}T$. With visible values within the supply, at $W=T$ and $k=2^{29}$ and $2^{38}$, it is 11.0 and 9.9 bytes.

For 67-bit checks in tables of $n=2^{29}$ and $2^{38}$ keys, the estimates of Section F put one false hit, for some group, at $2^{67}$ queries. Two hits for one group in two tables cost $2^{91}$ and $2^{100}$ if the group is fixed, and $2^{79.5}$ and $2^{84}$ if the attacker makes up groups. The general argument of Theorem 10 is much weaker. At $\kappa=256$, $\beta=67$, $\alpha=1/68$, $W_0=2^{20}$ and $k=n$, it spends $2^{118}$ and $2^{127}$ work per period, and guarantees evidence in an expected 0.9% of the periods. For evidence from two periods, the best $\alpha$ is about 0.04. That takes 80 periods, and work divided by success probability is $2^{132}$ and $2^{141}$. So at $\lambda=128$ the argument rules out only $\beta$ below about 63 and 54, against 78 and 69 for evidence from one period.

### Names (Theorem 14)

We take the number of holders $N$, and $|Y|$, to be about $2^{32}$ and $2^{41}$, with $\chi=\chi'=2^{-40}$. That is a rate of honest collisions, and resisting an attacker who searches for them needs more. Part (a) at $s=1/2$ gives $\log M\ge 70$ and 79.

For part (c) we assume $n_B=2^{16}$ and $n_A=2^{16}N$. With $\delta$ optimized, it gives 57.5 and 62.0 bits for $\eta=Q^2/2^{256}$, and 56.8 and 61.3 for $\eta=Q/2^{128}$. At $\delta=2^{-40}$ it matches the statistical 70 and 79, if $\eta$ stays small up to $2^{153}$ and $2^{162}$ queries.

## I. Related work and Lean

The closest lower bounds concern what validators store and what users must do in return. [Christ and Bonneau](https://eprint.iacr.org/2022/1478) show that a stateless blockchain needs either a global state of linear size or a near-linear rate of updates to users' proofs. [Bonneau, Chen, Christ and Karantaidou](https://eprint.iacr.org/2025/234) and [Abusalah, Anthoine, Avitabile and Giunta](https://eprint.iacr.org/2025/1558) bound how often the witnesses of a short accumulator must change. [Dziembowski, Fabiański, Faust and Riahi](https://eprint.iacr.org/2020/175) show that in Plasma systems, which keep transactions off chain, honest parties can be forced to send a great deal of data to the chain. We count instead the data that anyone at all must keep for a seed to read.

Several bounds elsewhere have the same shape as ours. [Kiayias and Samari](https://doi.org/10.1007/978-3-642-36373-3_12) show that private broadcast encryption in the atomic model needs ciphertexts that grow linearly with the number of receivers, as [Aono and Shikata](https://eprint.iacr.org/2023/351) recount. [Mahmoody, Qi and Rahimi](https://eprint.iacr.org/2022/1285) prove a binomial trade-off like that of Theorem 11 for registration-based encryption. [Chaidos, Kiayias, Reyzin and Zinovyev](https://eprint.iacr.org/2023/1655) give short certificates for an approximate lower bound on a count. [Clayton, Patton and Shrimpton](https://eprint.iacr.org/2019/1221) analyze filters under attack, and repair them with salts or keys, much as Section F does. [Yamashita, Tibouchi and Abe](https://eprint.iacr.org/2019/859) study black-box separations that allow proofs about the oracle, the difficulty that Lemma 4 addresses.

Theorem 15 is a completeness result of a known type. [Kraschewski, Maji, Prabhakaran and Sahai](https://eprint.iacr.org/2014/080) characterize the finite two-party functions that are complete against active adversaries, and [Maji, Prabhakaran and Rosulek](https://eprint.iacr.org/2013/042) survey the field. [Fischer and Wright](https://doi.org/10.1007/bf00190803) (Journal of Cryptology, 1996) exchange keys using a random deal of cards, and [Swanson and Stinson](https://eprint.iacr.org/2012/376) study the related Russian cards problem. [Grigoriev and Shpilrain](https://eprint.iacr.org/2013/055) deal cards among three or more players without one-way functions.

Some designs save storage in ways that lie outside our models. Owners hold data of their own in the Shielded CSV of [Nick, Eagen and Linus](https://eprint.iacr.org/2025/068), the Bonsai of [O'Grady, Meier and Policharla](https://eprint.iacr.org/2026/1987), and the mutator sets of [Szepieniec and Værge](https://eprint.iacr.org/2023/1208). [Dachman-Soled et al.](https://eprint.iacr.org/2024/1139) replace a list of spent tokens with encrypted state for each client, and [Cachin and Wicht](https://eprint.iacr.org/2025/1124) use smaller anonymity sets that can be pruned. Closer to our dealt names, [Hansen, Nielsen and Simkin](https://eprint.iacr.org/2024/246) rely on a service with private state, which a committee can run, and [Liang et al.](https://eprint.iacr.org/2021/1197) relax the privacy of mixing.

Our lower bounds are proved on paper. The [Lean files](../../lean/wallets/kept-bytes-short-names/README.md) prove Lemmas 16 and 17, for a ledger whose order and statuses are final, with a ledger that meets (H1) to (H6) and a counterexample for each hypothesis. They also prove Theorem 11(b) and two facts behind Section D: withholding the $m$ largest receipts covers $m$ false ones, and a running total whose steps are capped at $D$, read step by step from a true entry, gains at most $D$ from each false entry. The [code](../../code/wallets/kept-bytes-short-names/README.md) tests Lemmas 2 and 12 and Theorems 11, 14(a), 15 and 18 on small cases.
