# A lower bound for payment tokens made of one-use keys

## 1. Paying without a signature

The *device* that holds a wallet's seed normally approves a payment by signing it, and hash-based signatures are large. Could it reveal a few secrets instead?

Let the device commit in advance to a table of one-use keys, or *tokens*. To approve a payment, it releases keys worth that amount. They travel through the *host*, the untrusted computer that drives the device. The device keeps no state, so the ledger prevents reuse by burning an identifier at each payment. The aim is *capped loss*: exposed keys can move at most the sums that were approved at their release. The booklets that Section 4 of [the options for stateful wallets](../wallets/wallet-options.md) sketches are tables of this kind, each bound to one payee. Here we ask how many keys a table needs.

Price each key by the cheapest approval that exposes it. The keys then behave like coins in a purse, which needs change at every scale. Suppose that the host can have any payment of its choice approved, spelled by keys of its choice, and then withhold it. A fixed table that caps loss and can pay any one amount in a range $N$ times, with little rounding, then needs about $0.69N$ keys for each doubling of the range (Theorem 1). Ordinary coins nearly meet this rate (Proposition 3).

## 2. How many keys a table needs

Start with ordinary coins. We want to be ready for six payments, each of 1, 2 or 3 units, and nobody gives change. Setting aside a 1 and a 2 for each payment takes twelve coins. Pooling them does a little better. Six payments of 1 need six 1s. Six payments of 2 need a total of 12 in coins no larger than 2, so we add three 2s. Six payments of 3 need a total of 18, so we add two 3s. That makes $6(1+\frac12+\frac13)=11$ coins, and they turn out to pay any mixture of the three amounts.

Keys allow far more than coins do. An amount might be spelled by an arbitrary subset of the table, and two payments might share a key. We show that the harmonic sum remains a lower bound all the same.

### The model

Let $T$ be a finite set of keys. A key derived from another, as in a hash chain, counts as one more. A *code* $z$ is one way to pay. It shows a set of keys $K(z)\subseteq T$, burns a set of identifiers, and has a nonnegative *cap*, the most that it can pay. A family of codes is *separate* if no two share an identifier, so that the ledger can accept them all.

Suppose that an attacker can have any code of its choice exposed by one approval for its cap, as often as it likes, and can withhold the code from the ledger. This attacker is the host. If the device encrypts the keys to the payee, the host must also be able to decrypt them, say as the payee of these approvals or with that payee's decryption key. The attacker collects several codes, pools their keys and spends whichever codes those keys spell. Capped loss then requires the following property, which is the hypothesis of every lower bound in this section.

**Price.** If every key of a separate family is a key of one of the codes $e_1,\ldots,e_m$, where $m\ge 0$, then the total cap of the family is at most the total cap of the $e_j$.

An attacker who can derive further keys only makes capped loss more demanding, so Price is still necessary.

With one code on each side, Price says that a code's keys determine its cap, so there are finitely many caps. Let the *price* $p(l)$ of a key $l$ be the least cap of a code that shows it, or $\infty$ if none does. The counterpart of "the total in coins no larger than $x$" is

```math
F(x)=\sum_{l\in T,\ p(l)\le x}p(l).
```

Fix an integer $N\ge 1$ and a *slack* $\varepsilon\ge 0$, the fraction by which an amount may be rounded up. The table is *ready at* $v$ if some separate family of $N$ codes has all its caps in $[v,(1+\varepsilon)v]$. Write $`H_j=\sum_{i=1}^{j}1/i`$.

### The lower bound

**Theorem 1 (size of the table).** Assume Price, and let $`0<v_0\le v_1=2^Rv_0`$. Codes may show any number of keys, and may share them.

(i) If the table is ready at every real $v\in[v_0,v_1]$, then

```math
|T|\ge\frac{N(1+R\ln 2)}{1+\varepsilon}.
```

(ii) If $v_0$ and $v_1$ are integers and the table is ready at every integer in $[v_0,v_1]$, then

```math
|T|\ge\frac{N(1+H_{v_1}-H_{v_0})}{1+\varepsilon},
```

which is at most $N/v_0$ below the bound in (i).

*Proof.* Take the family at $v$, and for each of its keys a cheapest code that shows it. These codes expose the whole family, so by Price the prices of its keys sum to at least $Nv$. Each of those prices is at most $(1+\varepsilon)v$, and so

```math
F((1+\varepsilon)v)\ge Nv.
```

An integral turns this total value into a count. A key of price $`0<p<\infty`$ adds $p$ to $F(x)$ for all $x\ge p$, and $`\int_p^{\infty}p\,dx/x^2=1`$. Summing over the keys and putting $x=(1+\varepsilon)y$,

```math
|T|\ge\int_0^{\infty}\frac{F(x)}{x^2}\,dx=\frac{1}{1+\varepsilon}\int_0^{\infty}\frac{F((1+\varepsilon)y)}{y^2}\,dy.
```

Since $F$ is monotone, the last numerator is at least $Nv_1$ for $y>v_1$, and that range contributes at least $N$ to the integral. On $[v_0,v_1]$ the numerator is at least $Ny$ in case (i), which contributes $NR\ln 2$. In case (ii) it is at least $N\lfloor y\rfloor$, which contributes $`N(H_{v_1}-H_{v_0})`$ because $`\int_v^{v+1}v\,dy/y^2=1/(v+1)`$. The last claim follows from $`H_{v_1}-H_{v_0}\ge\ln\frac{v_1+1}{v_0+1}\ge R\ln 2-1/v_0`$. ∎

For [example](../../code/signing/payment-token-floors/), take amounts from $2^{10}$ to $2^{31}$ units, so that $R=21$, with slack $2^{-8}$. Each payment kept ready costs at least 15.49 keys. So for any table of $2^{14}$ keys that satisfies Price, some amount in the range can be paid at most 1,057 times.

Small integer amounts do need their own bound. The three coins 1, 1 and 2 can pay 1 twice or 2 twice, where the formula in (i) would ask for $2(1+\ln 2)>3$.

### Codes that show few keys

A device that is to send little should show few keys. One of them must then carry a large share of the amount, and that key is of no use at much smaller amounts.

**Proposition 2 (few keys shown).** Assume Price, and take the setting of Theorem 1(i) with $R>0$. Suppose that at each amount the $N$ codes can be chosen with at most $k$ keys each.

(i) If they can also be chosen with pairwise disjoint sets of keys, and $k(1+\varepsilon)>1$, then

```math
|T|\ge N\left\lceil\frac{R}{\log_2(k(1+\varepsilon))}\right\rceil.
```

(ii) In any case, the rate $s=|T|/(NR)$ satisfies $`s\,(1-2^{-k/s})\ge\ln 2/(1+\varepsilon)`$.

*Proof.* (i) Apply Price to a single code $z$ of the family at $v$. The prices of the keys in $K(z)$ sum to at least $v$, so one of them is at least $v/k$. The codes share no keys, so $N$ different keys have prices in $[v/k,(1+\varepsilon)v]$. These intervals are disjoint for amounts spaced by a ratio above $k(1+\varepsilon)$, and the ceiling counts how many such amounts fit in $[v_0,v_1]$.

(ii) List the finite prices as $p_1\le\dots\le p_n$, and put $p_i=\infty$ for $i>n$. The family at $v$ shows at most $kN$ keys, so the bound $Nv$ in the proof of Theorem 1 already holds for the last $kN$ prices up to $x=(1+\varepsilon)v$. Key $i$ is among them only if $`p_i\le x<p_{i+kN}`$. Integrate against $dx/x^2$ over $I=[(1+\varepsilon)v_0,(1+\varepsilon)v_1]$, for a total of at least $NR\ln 2/(1+\varepsilon)$. Let $\bar p_i$ be the point of $I$ nearest to $p_i$, and put $`t_i=\log_2(\bar p_{i+kN}/\bar p_i)`$. Key $i$ contributes at most $1-2^{-t_i}$, and the $t_i$ telescope to at most $kNR$. Give the other keys $t_i=0$. By concavity, the contributions sum to at most $`|T|\,(1-2^{-kNR/|T|})`$. ∎

A booklet shows one token for each payment. Its $N$ slots serve as identifiers, and a token's cap is the top of its range of value. If the ranges are adjacent, each has ratio $1+\varepsilon$ and together they make up $[v_0,v_1]$, the booklet meets part (i) with equality at $k=1$.

As $\varepsilon\to 0$, part (i) gives $N$ keys per doubling at $k=2$, against the $0.69N$ that Theorem 1 gives for any $k$. At $k=3$ it gives only $0.63N$, and part (ii) gives $0.73N$. What is the exact rate for three keys when $N$ is large?

### Coins nearly meet the bound

For coins, our question is a variant of the $k$-payment problem, which [Patt-Shamir, Tsiounis and Frankel](https://doi.org/10.1137/s0895480197318118) solve in "Exact analysis of exact change". They split a budget $B$ into coins that make any $k$ payments of total at most $B$, one after another, and place the least number of coins between $kH_{B/k}$ and $(k+1)H_{B/k}$. With $k=N$ and $B=NV$ these are the bounds below. Theorem 1 extends the lower bound to every table that satisfies Price.

**Proposition 3 (coins).** Let $\varepsilon=0$. Among tables that satisfy Price and are ready at $1,\ldots,V$, the least $|T|$ lies in $[NH_V,(N+1)H_V)$. Some table with fewer than $(N+1)H_V$ keys also pays any $N$ of these amounts, chosen one after another.

*Proof.* The lower bound is Theorem 1(ii). For the upper bound, let coins of integer weight serve as both keys and identifiers. A code is a set of coins, and its cap is their total weight. Price holds, and a coin's price is its weight.

For $j=1,\ldots,V$, add coins of weight $j$ until $F(j)\ge Nj$. Then $`F(j)<(N+1)j`$, and summation by parts gives the number of coins as

```math
\frac{F(V)}{V}+\sum_{j<V}\frac{F(j)}{j(j+1)}<(N+1)H_V.
```

To pay, always spend the heaviest coin that fits. Let $F$ now count only unspent coins. With $d$ left to pay and $M$ payments to follow, we maintain

```math
F(j)\ge Mj+\min(j,d)\quad\text{for all }j\le V.
```

Each payment starts with $F(j)\ge(M+1)j$, which implies this. If $d>0$, then $F(d)\ge d$, so there is a heaviest coin of weight $c\le d$. Spend it, and lower $d$ by $c$. For $`j<c`$, $F(j)$ does not change. For $j\ge c$, it was at least $Mj+d$, because $F$ was constant on $[c,d]$, and it drops by $c$ just as $d$ does. ∎

With slack $\varepsilon>0$, we can round amounts up to multiples of $\varepsilon v_0$ and use these coins with $V=\lceil 2^R/\varepsilon\rceil$. So the rate of $N\ln 2$ keys per doubling in Theorem 1(i) is tight for large $N$ and small $\varepsilon$, though a gap remains in the additive term. Our example takes fewer than $20.7(N+1)$ coins, against the lower bound of $15.49N$.

### What the bounds leave out

These bounds count the keys of one fixed table. They do not bound hash calls or bytes, or cover a design that signs new tables as it goes, which we expect unlimited use to require. Nor do they cover a device that draws the code for an amount at random, out of the host's control. Price then need not hold, since the host can no longer choose which code an approval exposes. We expect such a device to cap loss, except with negligible probability, on some tables that violate Price, but we do not construct one here.

The proofs also take one approval for each key that a family shows, so a table that faces a limited number of approvals can be smaller. To cap loss against at most $m$ approvals, it is enough that the keys are independent secrets, that each code burns an identifier of its own and that no code is covered by the keys of $m$ others. For $`0<\varepsilon\le 1`$, take $N$ codes at each cap $v_0(1+\varepsilon)^j$ that the range needs. The cover-free family in Lemma E1 of [stateless sums](../commitments/stateless-sums-balance.md) serves them with $O(m^2\log^2(NR/\varepsilon))$ keys. But honest payments are approvals too, so $m\ge N$, and this table is below the bound of Theorem 1 only when $R$ far exceeds $N$.

## 3. What Lean proves

The [Lean proofs](../../lean/signing/payment-token-floors) work in the model of Section 2, with families as lists and Price as a hypothesis of the lower bounds. They cover Theorem 1 (`key_floor_real`, `key_floor_int` and `floors_gap`), Proposition 2(i) (`few_keys`), Proposition 3 (`coins_lower` and `coins_upper`) and the coins for $\varepsilon>0$ (`coins_slack`). Proposition 2(ii) is argued on paper.
