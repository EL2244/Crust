# Stateless addresses from hashes must trade privacy against scanning work

A Zcash wallet can hand out as many addresses as it likes without writing any of them down. Nobody can tell that two of them belong together, and yet one trial decryption tells the wallet whether a payment was sent to any of them. Sapling and Orchard get this from curves, as [the chapter on delivery](../../09-delivery.md) explains. This page asks how much of it survives with only a hash function, modeled as a random oracle.

Here is the obvious scheme. The wallet has $T$ symmetric keys, and each address is one of them, picked at random. A sender marks a payment with a *token*, made of a nonce and the hash of the key with that nonce. The wallet tries its $T$ keys on every token. Two things leak. A few times $T$ payers hold most of the keys between them, so together they recognize other payers' tokens. And two addresses of the wallet are equal with probability $1/T$, which links them.

Suppose that senders, like the wallet, keep no state, and make each token without seeing earlier ones. We prove that no cleverer use of the oracle then escapes this trade-off, against observers who have unlimited computation and polynomially many queries. Let a stateless wallet recognize a token with $T$ queries. Then $O(T+1)$ holders of its addresses, once shown enough tokens of another of its addresses, recognize the next one with constant advantage (Theorem 1). And if many tokens of one address are unlinkable to those who hold no address, then two addresses of the wallet can be linked with advantage about $1/T$ (Theorem 4).

An ideal trapdoor permutation closes the first leak but not the second, so a KEM used as a black box cannot close the second either (Theorem 8). Algebraic structure can close both. [The diversified KEM](diversified-kem.md) does so with lattices, and here we ask how little is enough. If each address has one payer, closing both leaks does not imply key agreement in a black-box way (Theorem 9). Learning parity with noise (LPN) and its sparse variant then suffice, asymptotically and against polynomial-time observers (Theorem 10), although [Yu and Zhang](https://eprint.iacr.org/2016/514) show that LPN gives public-key encryption too at the hardness usually assumed.

The same job turns up outside payments. Section 10 applies the results to key detection, to RFID tags, and to two questions of [Boneh, Kim and Wu](https://eprint.iacr.org/2017/477) on invertible pseudorandom functions, where a key constrained to a prefix can serve as an address.

## 1. The idea

In the obvious scheme, the wallet recognizes a token by repeating the sender's query. It does not know which address the sender used, so its $T$ queries are $T$ guesses. The proofs show that every scheme that hides its tokens comes down to this, once an address has been used often enough.

An address, with whatever the wallet computed in advance, is a limited stock of secret bits. Tokens that depend on those bits alone use them up, as messages use up a one-time pad. So suppose that a long run of tokens stays hidden from the other payers. Then the next token looks like one meant for another wallet, even to someone who is shown the address and the wallet's key but may not query the oracle. Turn that around: a token meant for another wallet could have come from any of this wallet's addresses, and only fresh queries can tell.

Take such a token, and ask of each address which points its sender would have queried to make it. The wallet must query one of those points, or it has nothing to decide by. A point that an earlier address also leads to is no help, because the holder of that address can query it too. So each address needs a query of its own, and $T$ queries cannot serve many more than $T$ addresses.

The second bound reads the same fact differently. Given any token, an address of the wallet predicts one of the wallet's $T$ queries. Two of its addresses predict the same one with probability at least about $1/T$. Once commonly queried points are set aside, addresses of different wallets almost never do.

For a sense of scale, take $T=2^{12}$. Against the obvious scheme, $2^{14}$ holders have advantage 0.98. Now take any error-free scheme with 128-bit addresses, 256-bit oracle answers, no queries at setup, and one query each to issue an address and to make a token. With $2^{15.4}$ tokens of the target address and about $2^{49}$ queries, [we compute](../../code/delivery/blind-address-issue/holder_tokens.py) that Theorem 1 guarantees the same holders an advantage of 1/4. With more of each, the guarantee approaches 3/4. The other bounds are further from practice. Theorem 4 uses observers who make over $T^4$ queries, in its hypothesis as well as its conclusion, and Theorem 8 over $T^{32}$. The bounds of Section 6, which need only two tokens, are mostly vacuous at a wallet's sizes.

## 2. Model and basic facts

### Schemes and games

Let $`H:\{0,1\}^{*}\to\{0,1\}^{\ell}`$ be a random oracle. We call the recipient's wallet the *master*. A *blind-issue scheme* has four oracle algorithms, each with fresh randomness and no state. So the master does not know which addresses it has issued, and a sender sees no earlier tokens.

| Algorithm | Output | Queries |
|-|-|-|
| $\mathsf{Gen}$, with $\kappa$ random bits | a master key $k$ | $P$, which counts all setup work |
| $\mathsf{Issue}(k)$ | an address $a$ of $s$ bits | $r$ |
| $\mathsf{Send}(a)$ | a token $x$ | $q\ge 1$ |
| $\mathsf{Find}(k,x)$ | accept or reject | $T$ |

Addresses are thus i.i.d. given $(H,k)$. A *foreign* token is $\mathsf{Send}(\mathsf{Issue}(\mathsf{Gen}()))$, with a fresh master of its own, and takes $n=P+r+q$ queries to make. Find rejects one of its own tokens with probability $\eta$ and accepts a foreign one with probability $\varphi$. The gap $\alpha=1-\eta-\varphi$ measures how well the scheme works.

An observer, or *tester*, plays one of two games.

- In the *token game* it gets $t$ addresses of $k$, and so plays their *holders*. It sees $m-1$ tokens of one more address $`a^{*}`$ of $k$, and must tell a further token of $`a^{*}`$ from a foreign one. Its advantage is the difference between its acceptance probabilities, and the best advantage is $\varepsilon(t,m)$. A tester with $t=0$ is *keyless*.
- In the *address game* it gets $t$ addresses of $k$, and must tell a further address of $k$ from an address of a fresh master. The best advantage is $\delta_t$, and $\delta=\delta_1$.

We count queries, not time. Each theorem gives its testers a budget of queries, to which $\varepsilon$ and $\delta$ then refer, and probabilities are over $H$ too. The algorithms and testers are classical. The lower bounds therefore also cover classical schemes meant to resist quantum testers with as many queries. Our upper bounds and separations cover only classical testers, parties and reductions, apart from Proposition 6 and Theorem 10, which we extend to quantum testers.

A tester sees Find's verdicts only where a theorem grants them, and none does so in the address game. No scheme would survive them there: the tester makes a token of the challenge address and asks for the verdict under $k$, which gives advantage $\alpha$.

The token tester never gets $`a^{*}`$, so a holder may recognize every token of its own address. In effect each address has one payer, which is less than [a reusable address](../../goals.md#r41) needs. Hiding tokens from the holder as well would give key agreement at once: one party sends an address, and the other sends a secret bit by replying with a token of that address or a foreign one.

### Views and lazy runs

The *view* of an oracle algorithm holds its randomness, the points that it queried and the answers, and $\mathrm{pts}(\cdot)$ is its set of points. The three views that made a foreign token are its *makers' views*. A *record* is a point with $H$'s answer there. A *lazy* run over some records answers from them where it can, and otherwise makes up uniform answers. It needs no queries, so a tester can imagine as many lazy runs as it likes.

We write $\mathrm{TV}$ for total variation distance. Divergence $\mathrm{KL}$ and mutual information $I$ are in bits, so Pinsker's inequality reads $\mathrm{TV}\le\sqrt{\ln 2\cdot\mathrm{KL}/2}$. Throughout, $\log$ is $\log_2$, $Q$ is a number of queries, and $c_0$ is a constant that depends only on $\alpha$.

**F0 (lazy runs).** Given the view of an oracle algorithm, $H$ is uniform outside its points. So a later run is lazy over that view, and it equals the lazy run over a part of the view until it queries a point of the rest.

The next two facts say that repeating an experiment finds the points that it often queries.

**F1 (sole owners).** Let sets $C_0,\ldots,C_B$ be i.i.d. given data that fix a set $Z$. With probability at most $\mathbb{E}|Z\cap\bigcup C_i|/(B+1)$, the set $C_0$ has a point of $Z$ that no other $C_i$ has. This follows by symmetry, since each point has at most one sole owner.

**F1' (missed points are rare).** Suppose also that $|C_i|\le Q$ and $QB\ge 3$. Among the points outside $C_1,\ldots,C_B$, let $`\theta^{*}`$ be the largest probability of lying in $C_0$. Then $`\mathbb{E}\,\theta^{*}\le(1+\ln QB)/B`$. Indeed, at most $Q/\theta$ points have probability $\theta$ or more, so $`\Pr[\theta^{*}\ge\theta]\le(Q/\theta)e^{-B\theta}`$, which we integrate from $\ln(QB)/B$.

The last two say that information passes between algorithms only through shared queries and the strings that they are handed.

**F2 (shared points).** Let an algorithm with input $\Phi_0$, fresh randomness and view $\Phi'$ run after a view $\Phi$ that contains $\Phi_0$. Then

```math
I(\Phi;\Phi'\mid\Phi_0)\le\ell\,\mathbb{E}|\mathrm{pts}(\Phi')\cap\mathrm{pts}(\Phi)\setminus\mathrm{pts}(\Phi_0)|.
```

Indeed, $I$ is at most the divergence from the lazy run over $\Phi_0$. By F0, an answer adds at most $\ell$ bits to that on $\mathrm{pts}(\Phi)$, and nothing elsewhere.

**F3 (handed strings).** Let an oracle algorithm be handed strings of $S$ bits in all. They may have any joint distribution with $H$ and the algorithm's randomness, as long as those two stay uniform. Let $\mathcal{P}$ be the distribution of its view, and $\mathcal{Q}$ the distribution when the strings are uniform and independent. Then $\mathcal{P}\le 2^S\mathcal{Q}$. Now split the run into stages, and take the divergence of each stage, given the past, from the lazy stage with uniform strings. By the chain rule, these add up to at most $S$.

## 3. Examples that shape the statements

A few small schemes show why the theorems need their conditions. In them $F=H(\text{seed},\cdot)$ is the master's secret function, $y$ is a nonce, $d$ is a random index, tags have $w$ bits and keys have $\lambda$ bits. We ignore nonce collisions and terms in $2^{-\lambda}$.

**Class keys.** This is the obvious scheme, with $G$ keys $g_i=F(i)$ made in Gen. An address is $a=g_i$ and a token is $(y,H(g_i,y))$. Then $T=G$, $\varepsilon(t,m)=1-(1-1/G)^t$ and $\delta=1/G$.

**Tables.** Setup must be counted. Let Gen expand each class key into a table of $L=O(m)$ tags, from $H(g_i,\cdot)$. A token names three positions and gives the xor of their entries. Find only looks them up, so $T=0$, with $P=O(Gmw/\ell)$ and $s=\lambda$. Yet keyless testers link $m$ tokens with advantage only $O(1/L)$.

**Mask.** A single token can stay hidden from any number of holders. Let $a=(g_i,d,F(d))$ and $x=(y,H(g_i,y)\oplus(d,F(d)))$. Find removes each possible mask and checks $F(d)$, so $T=2G$. A holder of $g_i$ can remove the mask but cannot make the check. So $\varepsilon(t,1)=0$ for every $t$, already at $G=1$.

**Puzzle.** Token testers need about $T$ queries. Let $a=(d,F(d))$ and $x=(y,H(i,y)\oplus a)$ for a random $i\le G$. Anyone can solve the puzzle by trying every $i$, so $T=2G$. Here $\delta=0$, and $Q$ queries link two tokens with advantage of order $(Q/G)^2$.

**Shuffled keys.** Address testers need many more queries than Send makes. Give each of $G$ classes $L$ keys $`g_{i,j}=F(i,j)`$. An address of class $i$ lists the entries $`(y_j,H(y_j)\oplus(j,g_{i,j}))`$ in random order. Send opens one entry and sends $`(j,y,H(g_{i,j},y))`$, so $T=2G$. To link two addresses a tester must open the same $j$ in both, and $Q$ queries give an advantage of order only $Q^2/(LG)$.

**Columns.** Against few holders, a scheme can do far better than class keys. An address holds one of $v$ keys from each of $c$ columns, as in the RFID scheme of [Damgård and Østergaard](https://eprint.iacr.org/2006/234). The token is $`(y,\bigoplus_jH(\text{key}_j,y))`$, an xor that [Cheon, Hong and Tsudik](https://eprint.iacr.org/2009/092) use with two columns. Find computes all $cv$ values, and if they are $cv+w$ bits wide it can test the token by Gaussian elimination. The holders need all $c$ of the target's keys, so $\varepsilon(t,m)=(1-(1-1/v)^t)^c$, while $\delta\le c/v$.

### Two schemes for two tokens

If a tester sees only two tokens of an address, privacy may survive far more than $T$ holders. Section 6 measures its bounds against the next two schemes, and proves their rates. In both, $p$ is a power of 2, an address has $U$ parts, and a token uses a random part $j$. The tester gets none of Find's verdicts, and any tokens of other addresses that it sees count in $t$.

**Labels.** An address is a key, which determines labels $`d_j=H(\text{key},j)\in\mathbb{F}_p^2`$, together with their tags $F(j,d_j)$. A token shows $j$ with its label and tag, so $T=1$, $r=2U$ and $\varphi=2^{-w}$. Two tokens link if they use the same $j$, and a holder recognizes a label that it shares. So $\varepsilon(t,2)\le 1/U+t/p^2$.

**Two lines.** Here more work by Find buys more privacy. Part $j$ holds two fresh points $d,d'$ of the plane $`\mathbb{F}_p^2`$ and a pair of vectors $(f_0,f_1)=F(j,d)+F'(j,d')$ in $`\mathbb{F}_p^v`$, where $F'$ is a second secret function. A token shows $j$, a random slope $`y\in\mathbb{F}_p`$, the lines of that slope through $d$ and $d'$, and $f_0+yf_1$. Find evaluates $F$ and $F'$ along the lines and looks for a pair of points that fits, so $T=2p$, $r=2U$ and $\varphi\le p^{2-v}$. Lines of different slopes always meet, so a repeated $j$ gives nothing away unless $y$ repeats too, or the target's pair can be computed from the holders' pairs. The result is $\varepsilon(t,2)=O(1/(rT)+t/p^4)$ for $t\le p^2/2$.

At $p=2^{16}$, $U=\lambda=128$ and $\varphi=2^{-16}$, an address takes [272 bytes with labels and 2,560 with two lines](../../code/delivery/blind-address-issue/two_token_cells.py).

## 4. The master needs a query for each holder

**Theorem 1 (holders recognize tokens).** Take any blind-issue scheme. Let $t,m\ge 1$ and $B,B_0\ge 0$, and put $\nu=r+P/t$. A tester with $B_0P+t(B+m+1)(n+B_0T+tq)$ queries shows that

```math
\varepsilon(t-1,B+m)\ \ge\ \alpha-\frac{T}{t}-\frac{n}{B_0+1}-\frac{2\nu}{B+1}-\sqrt{\frac{2\ln 2\,(s+\ell\nu+\ell qB)}{m}}.
```

The main term is $\alpha-T/t$. The tester shrinks the others by choosing $B_0$, $B$ and then $m$ large. So for constant $\alpha>0$, $O(T+1)$ holders who see $O(s+\ell q(r+P/t))$ tokens of one address win with constant advantage. We may take $\nu=B=0$ if Gen and Issue query only a *private function*, a random function of the master's own that Send and the testers cannot query.

*Proof.* The tester cannot run Find. Instead it queries what each of its addresses *would have queried*, had it made the token. We describe this *learner*, and then an event that is likely for the tokens of an address and unlikely for foreign ones. Deciding the event takes the master's secrets, so the last step shows that a tester who has seen many tokens does almost as well without them.

*The learner.* The tester generates $B_0$ *dummy masters*, and $\Gamma_1$ holds their views. The learner $`\mathsf{L}_0(x)`$ runs Find on $x$ under each of them, to catch the points that any master would query. Its output $Y_0$ is $x$ with these views. Then each address $a_u$, for $u=1,\ldots,t$, adds a *level*.

- A *run* is $\mathsf{Send}(a_u)$ followed by $`\mathsf{L}_{u-1}`$ on its token. $D_u$ is $a_u$ with the views of $B$ runs, which catch the points that are usual for this address.
- $\Lambda_u(\cdot\mid\Gamma_u,D_u,Y)$ is the distribution of Send's view $V$ in a lazy run over $\Gamma_u,D_u$, given that $`\mathsf{L}_{u-1}`$ outputs $Y$. It gives the empty view if $Y$ is impossible. Drawing from it needs no query.
- $`\mathsf{L}_u(x)`$ computes $`Y_{u-1}=\mathsf{L}_{u-1}(x)`$, draws a view $V_u$ from $\Lambda_u$, and queries $H$ at $\mathrm{pts}(V_u)$. Its output $Y_u$ is all of this. Only $H$'s true answers count as records.
- A *sample* is a fair bit, a token of $a_u$ or a foreign token as the bit says, and $`\mathsf{L}_{u-1}`$ on that token. $`\Gamma_{u+1}`$ holds $\Gamma_u$, $D_u$, one more run and $m$ samples, with all their views.

Let $K_u$ hold the views of Gen and of Issue for $a_1,\ldots,a_u$, and put $\Phi_u=(K_u,\Gamma_u,D_u)$. The mean number of the master's points that level $u$ uncovers is $`\nu_u=\mathbb{E}|\mathrm{pts}(K_u)\cap\mathrm{pts}(\Gamma_{u+1})\setminus\mathrm{pts}(\Gamma_u)|`$. These sets are disjoint subsets of $\mathrm{pts}(K_t)$, so $\sum\nu_u\le P+tr=t\nu$.

*The event.* Let $`\mathcal{R}_u`$ be the distribution of $`(\Phi_u,\mathsf{L}_{u-1}(x))`$ for a token $x$ of $a_u$, and $`\mathcal{F}_u`$ its distribution for a foreign $x$. Given $(\Phi_u,Y)$, draw $V$ from $\Lambda_u$ and run $\mathsf{Find}(k,x)$ lazily over $\Phi_u,Y$. The event $\mathsf{Hit}$ is that this Find accepts, or queries a point of $V$ outside these records.

*Step 1: the address's tokens hit.* We claim that $`\mathcal{R}_u(\mathsf{Hit})\ge 1-\eta-2\beta_u`$, where $\beta_u=\nu_u/(B+1)$. By F0, a true run equals the lazy run over $\Gamma_u,D_u$ until it queries a point of $K_u$ outside them. That has probability at most $\beta_u$, by F1 for $Z=\mathrm{pts}(K_u)\setminus\mathrm{pts}(\Gamma_u)$ and the $B+1$ runs made of the true run and those of $D_u$, which are i.i.d. given $H$, $K_u$ and $\Gamma_u$. The true run has the law of the extra run in $\Gamma_{u+1}$, so the mean in F1 is at most $\nu_u$. In the lazy run, which reads nothing of $K_u$ beyond $\Gamma_u,D_u$, Send's view follows $\Lambda_u$ given $(\Phi_u,Y)$. Passing from the true run to the lazy one moves $(\Phi_u,Y,V)$ by at most $\beta_u$ in total variation. There a drawn $V$ has the sender's law jointly with $(\Phi_u,Y)$, and passing back costs $\beta_u$ again. So we may replace the drawn $V$ by the sender's true view, at a cost of $2\beta_u$. The true Find then equals the lazy one until it queries a point of $V$ outside the records, and it accepts with probability $1-\eta$.

*Step 2: foreign tokens seldom hit.* We claim that $`\mathcal{F}_u(\mathsf{Hit})\le\varphi+n/(B_0+1)+h_u`$, with $\sum h_u\le T$. Take a single experiment with all $t$ addresses, one foreign $x$, the learner $`\mathsf{L}_t(x)`$, and the true Find on $x$, which queries a set $`C^{*}`$. For each $u$, the triple $`(\Phi_u,Y_{u-1},V_u)`$ has the distribution used in $`\mathcal{F}_u(\mathsf{Hit})`$. Apply F0 to the experiment up to $`\mathsf{L}_{u-1}(x)`$ and the draw of $V_u$, which reads only records. The true Find, which accepts with probability $\varphi$, then equals the lazy one until it queries a point of the makers' views outside $\Phi_u$ and $`Y_{u-1}`$, and so outside $Y_0$. Given $H$ and those views, the sets that Find queries on $x$ under $k$ and under the dummy masters are i.i.d., so F1 bounds that probability by $n/(B_0+1)$. What remains is the probability $h_u$ that $`C^{*}`$ meets $`\mathrm{pts}(V_u)\setminus\mathrm{pts}(Y_{u-1})`$. These sets are disjoint and $`|C^{*}|\le T`$, so $\sum h_u\le T$.

*Step 3: the secrets hardly help.* Steps 1 and 2 put $`\mathcal{R}_u`$ and $`\mathcal{F}_u`$ at least $\alpha-2\beta_u-n/(B_0+1)-h_u$ apart. We give a tester whose advantage $`\mathrm{adv}_u`$ satisfies

```math
\mathrm{TV}(\mathcal{R}_u,\mathcal{F}_u)\le\mathrm{adv}_u+\sqrt{2\ln 2\,b_u/m},\qquad b_u=s+\ell(\nu_u+qB).
```

It builds $\Gamma_u$ from $u-1$ of its addresses, and lets the target $`a^{*}`$ play $a_u$. It applies $`\mathsf{L}_{u-1}`$ to $B$ of the target's tokens, and the outputs $\Xi_0$ are a part of $D_u$. Next it draws a uniform $j\le m$ and plays $j-1$ samples, keeping their bits and outputs as $\Xi$. Last, it applies $`\mathsf{L}_{u-1}`$ to the challenge token and picks the likelier case.

Given $(\Gamma_u,\Xi_0)$, the outputs of $m$ samples carry at most $b_u$ bits of information about $\Phi_u$. The address accounts for $s$ of them. The rest is F2, with $\Phi_0=(\Gamma_u,\Xi_0,a_u)$ and $\Phi=\Phi_u$. These samples are the $m$ samples of $`\Gamma_{u+1}`$, so on average they meet at most $\nu_u$ points of $K_u$ outside $\Gamma_u$, and the $B$ views of Send have at most $qB$ points. By the chain rule, sample $j$ adds at most $b_u/m$ on average over $j$, and what it adds is the mean of the information under the two values of its bit. Under either value, Pinsker's inequality puts $(\Phi_u,\Xi,Y)$ near the distribution in which $Y$ is drawn given $(\Gamma_u,\Xi_0,\Xi)$ alone. Those two distributions differ by just the tester's advantage at $j$. Since $(\Phi_u,Y)$ follows $`\mathcal{R}_u`$ or $`\mathcal{F}_u`$ at every $j$, averaging over $j$ gives the inequality, by concavity of the square root. Averaging over a uniform $u$ gives the theorem. $\square$

The term $T/t$ is tight up to a factor $e$. Take $T$ class keys, and issue each of $T-1$ of them with probability $1/t$. The target has one of these rare keys, and no holder shares it, with probability about $(T-1)/(et)$, and $1-\varepsilon$ is about the same. As for the number of tokens, tables match the term $\ell qP/t$ up to a factor $qw$, but we have no scheme that needs $\ell qr$.

### When Find names the address

A wallet may want to know *which* of its addresses a token came from. We call such a scheme a *naming scheme*. Its tester must tell apart the tokens of two addresses of the same master, and foreign tokens play no part.

**Theorem 2 (naming).** Let Find output a name, and let the name $\mathrm{id}(a)$ of an address be fixed by Issue's view. Put $\eta=\Pr[\mathsf{Find}(k,\mathsf{Send}(a))\ne\mathrm{id}(a)]$, and $\psi=\Pr[\mathrm{id}(a)=\mathrm{id}(a')]$ for two addresses of $k$. With $t,m,B,\nu$ as in Theorem 1, let a tester hold $t-1$ addresses and see $B+m$ labeled tokens of each of two more, $a$ and $a'$. It must say which of these made a challenge token. For every $J$, with $\nu'=\nu+r/t$, a tester with $2t(B+m+1)(1+tJ)q$ queries has advantage at least

```math
1-2\eta-\psi-\frac{2T}{t}-\frac{2}{J+1}-\frac{2\nu'}{B+1}-\sqrt{\frac{4\ln 2\,(s+\ell\nu'+\ell qB)}{m}}.
```

Here $T$ may be Find's mean number of queries on its own tokens.

*Proof.* The event is now a race: whose points does Find query first? We change the learner in three ways. There is no $`\mathsf{L}_0`$, each $`\mathsf{L}_u`$ draws $J$ views and queries all their points, and $`\Gamma_{u+1}`$ adds $m+1$ runs of $a_u$. Let $K^{+}$ be $`K_{u-1}`$ with Issue's views for $a$ and $a'$, and put $\Phi_u=(K^{+},\Gamma_u,D,D')$. A sample's bit chooses between $a$ and $a'$, whose tokens give the distributions $\mathcal{R}$ and $\mathcal{R}'$. Step 3 bounds the distance between these, with twice as many bits.

Draw $J$ views for each of the two addresses. Let $\Delta$ be the points of $D$ and of the views for $a$, and define $\Delta'$ likewise. Run Find lazily over $(K^{+},\Gamma_u,Y)$, and let $z$ be the first point of $\Delta\cup\Delta'$ that it queries outside these records. Now $\mathsf{Hit}$ says that $z\notin\Delta'$, or that there is no $z$ and Find names $a$. It can occur together with its mirror image $\mathsf{Hit}'$ only if the two names agree, so

```math
\mathcal{R}'(\mathsf{Hit})\le 1-\mathcal{R}'(\mathsf{Hit}')+\psi=1-\mathcal{R}(\mathsf{Hit})+\psi.
```

It remains to show that $\mathcal{R}(\mathsf{Hit})$ is large. Under $\mathcal{R}$, the lazy Find equals the true one until it queries a point of $D$, of $D'$ or of the sender's true view $V$. It meets $V$ strictly before $\Delta$ with probability at most $1/(J+1)+\beta_u$. Here $\beta_u=\nu'_u/(B+1)$, and $\nu'_u$ is the mean number of points of $K^{+}$ outside $\Gamma_u$ that the $B$ runs of $D$ and $m+1$ further runs of $a$ query. This bounds the mean in F1, and what the samples of $a$ uncover in Step 3, while those of $a'$ uncover as much by symmetry. Indeed, this event does not involve $D'$, and by F1 the true run is lazy over $\Gamma_u,D$ except with probability $\beta_u$. In the lazy run, $V$ and the $J$ draws are i.i.d. given $(K^{+},\Gamma_u,D,Y)$, the lazy Find does not depend on them, and the first point of their union that it queries has at most one sole owner. Otherwise any $z$ lies in $`C^{*}`$, so $\mathsf{Hit}$ holds if the true Find names $a$ and misses $`\Delta'\setminus\mathrm{pts}(\Gamma_u,Y_{u-1})`$. Take a single experiment in which $a$ is outside the levels and $a'=a_u$. There $D'$ and the draws for $a'$ are $D_u$ and the draws of $`\mathsf{L}_u`$, so these sets lie in $`\mathrm{pts}(\Gamma_{u+1},Y_u)\setminus\mathrm{pts}(\Gamma_u,Y_{u-1})`$ and are disjoint, and the probabilities $h_u$ of meeting them add up to at most $T$. For $\beta_u$, take instead an experiment in which $a=a_u$ and $a'$ is outside the levels. The runs of $a$ then lie in $\Gamma_{u+1}$, so the points of $K^{+}$ that they uncover are disjoint across $u$, and $\sum\nu'_u\le P+tr+r=t\nu'$. So $\mathcal{R}(\mathsf{Hit})\ge 1-\eta-1/(J+1)-\beta_u-h_u$, and $\mathrm{TV}(\mathcal{R},\mathcal{R}')\ge 2\mathcal{R}(\mathsf{Hit})-1-\psi$. Step 3 and the average over a uniform $u$ give the theorem. $\square$

When the master issues addresses from a private function, the bound survives interaction, losing a factor linear in the number of messages.

**Theorem 3 (interaction).** Let Send and Find exchange $\varrho-1$ messages in fixed turns before Find outputs a name, and let the token be their transcript. Let Gen and Issue query only a private function. For $`0<\gamma\le 1/2`$ and every $J$, a passive tester as in Theorem 2, with $m\varrho tJq$ queries, has advantage at least

```math
1-10\sqrt{\eta^{+}}-4\varrho\gamma-\sqrt{4\ln 2\,s/m},\qquad \eta^{+}=\eta+\psi+\varrho T/t+(1-\gamma)^J.
```

So $T\ge t/(300\varrho)$ if $`\eta+\psi<1/200`$, $m\gg s$ and every tester's advantage stays below 0.08.

*Proof.* We follow the likelihoods of the two senders as the transcript grows. By the time that Find heads for the right sender's points, it must have learned from the transcript who that is, and then the likelihoods have drawn apart.

*The learner.* Let $x^j$ be the first $`j<\varrho`$ messages and $Y$ a set of records. Give each view $V$ of $\mathsf{Send}(a)$ that is consistent with $x^j$ and $Y$ the weight $`\Pr[\text{its randomness}]\,2^{-\ell|\mathrm{pts}(V)\setminus\mathrm{pts}(Y)|}`$. Let $W_j^a$ be the total weight and $\Lambda^a$ the normalized distribution. If Send moves next, $V^{+}$ is $V$ with that move, run lazily, and otherwise it is $V$. The records $Y_j^u$ of level $u$ after $j$ messages join $Y_j^{u-1}$, $`Y_{j-1}^u`$ and $H$'s answers on $J$ draws $V^{+}$ for $a_u$, given $x^j$ and $Y_j^{u-1}$. From now on fix $u$, and write $Y_j$ for $Y_j^{u-1}$.

*The event.* A *time* is a $j$ with a number of further queries by Find, and $C$ holds Find's points so far and its next one, if Find makes one before the next message. A state is *good* if every point that both parties have queried lies in $Y_j$. Leave out the levels from $u$ on, which do not feed back. The probability of a state is then that of all the randomness, times $2^{-\ell}$ for each point queried by Send, Find or the learner. Gen and Issue query no point of $H$, and the learner's draws depend only on $x^j$ and records. In a good state, the points of $V$ outside $Y_j$ are queried by no one else. So the probability of a good state is the weight of $V$ times a factor that is the same for the senders $a$ and $a'$. Let $\mathsf{b}^a$ be the probability under $\Lambda^a$ that $V^{+}$ meets $C$ outside $Y_j$, or 0 if $W_j^a=0$. Let $\varsigma$ be the first time at which $\max(\mathsf{b}^a,\mathsf{b}^{a'})\ge\gamma$. Now $\mathsf{Hit}$ says that $`\mathsf{b}^{a'}<\gamma`$ at $\varsigma$, or that there is no $\varsigma$ and Find names $a$.

Call the computation of a message, or of the name, a *move*, so that there are $\varrho$ moves. Under $\mathcal{R}$, each move spoils a good state before $\varsigma$ with probability at most $\gamma/(1-\gamma)$. Indeed, given a good state at the start of the move, $V$ follows $\Lambda^a$ conditioned on goodness, which has probability above $1-\gamma$. Until the state is spoiled, the move runs as it would lazily over $Y_j$ and the mover's records: if Send moves, this is how $V^{+}$ is drawn, and if Find moves, its points do not depend on $V$. During the move $\Lambda^a$ and $Y_j$ stay fixed while $C$ only grows, so $\mathsf{b}^a<\gamma$ at the last time before $\varsigma$ covers all the points that the move queries before $\varsigma$. If $\mathsf{b}^{a'}\ge\gamma$, then a draw for $a'=a_u$ puts a point of $`C^{*}`$ into $Y_j^u\setminus Y_j^{u-1}$, except with probability $(1-\gamma)^J$. The probabilities $h_u$ of these events add up to at most $\varrho T$. So $1-\mathcal{R}(\mathsf{Hit})\le\eta+(1-\gamma)^J+h_u$. As in Theorem 2, $\mathsf{Hit}$ and its mirror image can both hold only if there is no $\varsigma$ and the names agree, and $a,a'$ play symmetric parts below level $u$, so $\mathcal{R}'(\mathsf{Hit})\le 1-\mathcal{R}(\mathsf{Hit})+\psi$. Both are therefore at most $\eta_u^{+}$, which is $\eta^{+}$ with $h_u$ in place of $\varrho T/t$.

*The test.* At the first $j$ for which $W_j^a/W_j^{a'}$ leaves the interval $(\sqrt{\eta_u^{+}},1/\sqrt{\eta_u^{+}})$, name the address with the larger weight. Count it as an error if the ratio never leaves. Wherever $`\mathsf{b}^{a'}<\gamma`$, the probability of good states under $\mathcal{R}$ is at most $2W_j^a/W_j^{a'}$ times their probability under $\mathcal{R}'$. Indeed, under $\mathcal{R}$ such a state has at most the common factor times $W_j^a$. Under $\mathcal{R}'$ it has at least the factor times the weight of the good views of $a'$, which is at least $(1-\mathsf{b}^{a'})W_j^{a'}\ge W_j^{a'}/2$.

Under $\mathcal{R}$, when $\mathsf{Hit}$ holds and the states stay good, the test can err in two ways. The ratio may first leave downward by time $\varsigma$. These events are disjoint in $j$, so together they have probability at most $2\sqrt{\eta_u^{+}}$. Or the ratio may not have left by $\varsigma$, or by the end if there is no $\varsigma$. By the bound on $\mathcal{R}'(\mathsf{Hit})$, that too has probability at most $2\sqrt{\eta_u^{+}}$. Adding $1-\mathcal{R}(\mathsf{Hit})\le\eta_u^{+}\le\sqrt{\eta_u^{+}}$ and the spoiled states, for either sender the test errs with probability at most $5\sqrt{\eta_u^{+}}+2\varrho\gamma$. Averaging over $u$, by concavity of the square root, puts $\mathcal{R}$ and $\mathcal{R}'$ at least $1-10\sqrt{\eta^{+}}-4\varrho\gamma$ apart. The test reads only $a$, $a'$, the transcript and $Y$, so Step 3 with $\Phi=(a,a')$ turns it into a tester. Since $(a,a')$ has at most $2s$ bits and Issue queries no point of $H$, this needs no runs and loses $\sqrt{4\ln 2\,s/m}$. $\square$

Theorems 1 to 3 also cover keys that are made jointly. Let Gen output a list of addresses with their names, exchangeable given $H$, $k$ and the private function, as it is after a shuffle. The same proofs then apply, with $r=0$ and with $K_u$ the view of Gen.

## 5. Cheap scanning links addresses

We turn to the second leak, and allow the master one more trick: it may share work among many tokens. Let Find read a *window* of $N$ tokens at once. It shuffles them, makes $X\ge 1$ queries in all, and lists the slots that it accepts. The errors $\eta$ and $\varphi$ refer to slot 1 when the other slots hold foreign tokens. The model of Section 2 is the case $N=1$, $X=T$, and a first reading can take $N=N'=1$ below.

**Theorem 4 (addresses link).** Fix $N'\le N$ and $B,B_0,B_1,m,R,M$, with $qB\ge 3$ and $N',m,R\ge 1$. Put $Q=q+B_0(X+Nn)+RMq$ and

```math
\alpha'=\alpha-\varepsilon(0,B+m)-\frac{n}{B_0+1}-\frac{2(P+r)}{B+1}-\frac{2(N-1)Q}{B_1+1}-\frac{(N'-1)q(1+\ln qB)}{B}-\sqrt{\frac{2\ln 2\,(s+\ell(P+r+qB))}{m}}.
```

Then, for testers with $O((RMB+RB_1+m+N)(Q+n))$ queries in both games,

```math
\delta\ \ge\ \frac{N'}{X}\max\left(0,\ \alpha'-\frac{X}{RN'}\right)^2-\frac{qN'}{M+1}.
```

To read this, let $\alpha>0$ be constant, and suppose that keyless testers cannot link $2m$ tokens of one address, so that $\varepsilon(0,2m)=o(1)$, where $m\gg s+\ell q(P+r+1)$. For $N=1$, take $P+r+1\ll B\ll m/(\ell q)$. The tester's other choices then bring $\alpha'$ close to $\alpha$, and

```math
\delta T\ge(1-o(1))\alpha^2.
```

The testers in both games then make about $(qBT^2+m)(q^2T^2+n(T+n))$ queries.

For windows, let $P=0$ and count all setup in $X$. Taking $B$ to be a small constant multiple of $m/(\ell q)$, and $N'=\min(N,\lceil cB/(q\ln m)\rceil)$ for a small constant $c$, gives

```math
X\ge\frac{c_0}{\delta}\min\left(N,\ \frac{m}{\ell q^2\ln m}\right).
```

So each token still costs at least $c_0/\delta$ queries, in windows of up to $m/(\ell q^2\ln m)$ tokens.

*Proof.* A keyless tester has no addresses of $k$ from which to build levels, so it makes its own. The argument of Theorem 1 then shows that a view drawn for an address of $k$ contains one of Find's queries, and we compare the views drawn for two addresses.

*The learner.* In $`\mathsf{L}_0`$, the dummy masters fill their windows with fresh foreign tokens. Each level $u\le R$ has $M$ *dummy addresses*. The tester issues each from a fresh master, and makes its $D$. Then $`\mathsf{L}_u`$ draws a view for each dummy address and queries all their points. $`\Gamma_{u+1}`$ holds all this. Like $\Gamma_1$, it also holds $B_1$ foreign tokens, with their makers' views and the learner so far, $`\mathsf{L}_u`$, run on them.

*The event.* For an address $a$ of $k$, let $K$ hold the views of Gen and Issue, and put $\Phi=(K,\Gamma_u,D(a),\Upsilon)$. Here $\Upsilon$ is the rest of the window. It holds foreign tokens $x_2,\ldots,x_N$ with their makers' views and, for $2\le j\le N'$, the output $`Y_j=\mathsf{L}_{u-1}(x_j)`$ and a view $V_j$ drawn for $a$. As before, $V$ is the view drawn for slot 1. The event $\mathsf{Hit}^{+}$ is that the lazy Find accepts slot 1, or that it queries a point of $V$ outside the records while $V$ shares no point outside the records with any $V_j$.

Step 1 has two new losses. The term $\beta$ grows by $(N-1)Q/(B_1+1)$, for the true run may also query a point of the makers' views of some $x_j$, or of $Y_j$, outside $\Gamma_u$ and $D(a)$. Given $H$, $a$ and the data of $`\mathsf{L}_{u-1}`$, which does not read the $B_1$ foreign tokens of $\Gamma_u$, the true run queries a fixed set of at most $Q$ points. Also $x_j$ with its makers' views, and with $`\mathsf{L}_{u-1}(x_j)`$ if $j\le N'$, is i.i.d. with the same parts of those $B_1$ tokens, so F1 applies. The $V_j$ are not records. They are drawn with fresh randomness given $\Gamma_u$, $D(a)$ and $Y_j$, and so they leave the law of $H$ unchanged. And the true $V$ meets the $(N'-1)q$ points of the $V_j$ outside $D(a)$ with probability at most $`(N'-1)q\,\mathbb{E}\,\theta^{*}`$, which F1' bounds, applied to $V$ and the $B$ views of Send in $D(a)$. Indeed, given $H$, $a$ and $D(a)$, each $V_j$ is independent of the true $V$, since $Y_j$ comes from a foreign token. In Step 3 the tester makes the records of $\Upsilon$ before its samples, and conditions on them as on $\Gamma_u$. The $V_j$ carry no further information about the samples, so at most $s+\ell(P+r+qB)$ bits are at stake. From Step 2 we keep the comparison of the true Find with the lazy one. The master's window and the dummy masters' windows hold $x$ among i.i.d. foreign tokens, so F1 still gives $n/(B_0+1)$.

*An address predicts Find's queries.* Let the true Find run on $N$ foreign tokens and query the set $`C^{*}`$. Write $V_1=V$, and let $`\overline{Y}_u=\bigcup_{j\le N'}\mathrm{pts}(\mathsf{L}_u(x_j))`$ be the learner's points. By Steps 1 and 3, $\mathsf{Hit}^{+}$ has probability at least $\alpha'+\varphi+n/(B_0+1)$ when slot 1 is foreign. The true Find accepts slot 1 with probability $\varphi$, and equals the lazy one except with probability $n/(B_0+1)$. The shuffle makes all slots alike. So each $V_j$ with $j\le N'$ has, with probability at least $\alpha'$, a point of $`C^{*}`$ that lies in no other $V_i$ and outside $`\overline{Y}_{u-1}`$. These points differ for different $j$. Let $Z$ be the set $`C^{*}\cap\bigcup V_j\setminus\overline{Y}_u`$, cut down to the first $N'$ points that Find queries. Passing from $`\overline{Y}_{u-1}`$ to $`\overline{Y}_u`$ removes the points that this level's dummy addresses predict too. The sets $`C^{*}\cap\overline{Y}_u\setminus\overline{Y}_{u-1}`$ are disjoint, so for a uniform $u$ we have $\mathbb{E}|Z|\ge N'\alpha'-X/R$.

*The address tester.* Given $a$ and $a'$, it draws $u$, builds $\Gamma_u$ and this level's dummy addresses, and makes $D(a)$ and $D(a')$. It makes $N'$ foreign tokens $x_j$, runs $`\mathsf{L}_u`$ on them, and draws views for $a$ and for $a'$ given each $`\mathsf{L}_{u-1}(x_j)`$. It says "same master" if the views for $a$ and $a'$ share a point that is in no view that $`\mathsf{L}_u`$ drew for this level's dummy addresses. For the analysis only, let the $x_j$ fill $N'$ slots of a window on which the true Find of $k$ runs. A point of $Z\cap Z'$ lies outside $`\overline{Y}_u`$, so it makes the tester say "same master". With one master, fix $H$, $k$, the window, Find's randomness and the learner's outputs. Then $a$ and $a'$ are i.i.d. outputs of Issue, so $Z$ and $Z'$ are i.i.d. subsets of $`C^{*}`$. By Cauchy–Schwarz, they meet with probability at least

```math
\mathbb{E}|Z\cap Z'|/N'\ge(\mathbb{E}|Z|)^2/(XN').
```

With two masters, $a'$ is i.i.d. with the dummy addresses, so by F1 the tester says "same master" with probability at most $qN'/(M+1)$. $\square$

The bound for $N=1$ is tight. If a fraction $\alpha$ of addresses use one of $T$ class keys and the rest use fresh random keys, whose tokens Find misses, then $\delta=\alpha^2/T$. Tables, rebuilt for each window, have $X=O(mw/(\ell\delta))$, so the bound for long windows is tight up to a factor $q^2w\ln m$.

**Fixing one oracle.** A construction is *fully black-box* if it uses its primitive, and its security proof uses the attacker, only as oracles. Later sections rule such constructions out, which needs a single oracle at which a tester succeeds, whereas our bounds average over $H$. So fix the testers of the proof above. Its last two bounds hold given $H$, with $\mathbb{E}[|Z|\mid H]$ in place of $\mathbb{E}|Z|$. Take $N=1$ and $\alpha''=\alpha'-T/R$. Then this conditional mean is at least $\alpha''/2$ on at least a fraction $\alpha''/2$ of oracles. If the token tester fails on almost all oracles, its mean advantage tends to 0, so $\alpha''$ can be brought close to $\alpha$. By the reverse Fatou lemma, a set of oracles of positive measure then has $\delta\ge\alpha^2/(5T)$ for infinitely many $\lambda$.

The same holds beside the trapdoor permutation of Theorem 8. For Theorem 5 we argue in the same way, with the quantity $\mathrm{hit}$ of its proof and a failing address tester. The constant mean advantages of Theorems 1, 2 and 9 need only Markov's inequality and the last step.

## 6. Two tokens can be enough

Theorems 1 and 4 use up the secrets of an address by watching many of its tokens. What if an address is used only twice? A tester can still use up the secrets of the master, by collecting many addresses.

The labels scheme shows what to look for. Under *any* master, Find queries that master's function at the token's label. So a tester can generate a master of its own, run Find on two tokens, and watch for a repeated query. Such a test has some advantage against every scheme whose addresses stay unlinkable in large numbers. There, nothing ties a token to its master except the $r$ points that Issue queried, so Find must return to one of them. And since Find cannot tell in advance whose address made the token, it heads for a small set of points on the tokens of a foreign address too.

In this section $r,T\ge 1$ and $`z_{+}=\max(z,0)`$.

**Theorem 5 (unlinkable addresses link tokens).** Fix $t,m,B,B_0$ and $M$, with $TM\ge 3$. Put

```math
\tau=\sqrt{\frac{\ln 2\,(\kappa+\ell(P+MT))}{2t}},\qquad \alpha_1=\alpha-2\tau-\delta_{t-1}-\frac{P+r}{B_0+1}.
```

Let address testers make $B_0P+(M+t)n+2tB(q+B_0T)$ queries, and token testers $P+(M+m+1)(n+T)$. Then

```math
m\,\varepsilon(0,m)+\binom{m}{2}\frac{1}{B}\ \ge\ \frac{(\alpha_1)_{+}^m}{r^{m-1}}-\frac{T}{\binom{M+m-1}{m-1}},
```

```math
2\varepsilon(0,2)+\frac{1}{B}\ \ge\ \frac{(\alpha_1-r(1+\ln TM)/M)_{+}^2}{rT}.
```

To read this, let $\alpha>0$ be constant and $`\delta_{t-1}\le\alpha/2`$. By the first bound, a keyless tester links two tokens with advantage $c_0/r$ once $t\gg\kappa+\ell(P+rT^2)$. The second gives only $c_0/(rT)$, but already for $t\gg\kappa+\ell(P+rT\ln erT)$. Proposition 6 will show that both rates are tight, the first at $T=1$ and the second for $T\gg\ell r\ln erT$.

These are very many addresses. Take $\ell=256$, $\alpha=1$ and $`\kappa=P=\delta_{t-1}=0`$. For $T=2^{12}$ and $r=8$, [we compute](../../code/delivery/blind-address-issue/string_thresholds.py) that the two-token bounds turn positive at $t=2^{39.5}$ and $t=2^{30.2}$, where Theorem 1, given many tokens, needed only $2^{14}$ holders. Even for $T=1$ and $r=64$, it takes $2^{18.5}$ addresses. At $`\delta_{t-1}=1/2`$, each exponent grows by 3 to 4.

*Proof.* We define a score that is high for the master's addresses and takes no queries to compute. Unlinkability makes it high for foreign addresses too, which is what the tests need.

*The score.* Let $\mathcal{X}$ be a list of $M$ foreign tokens, with their makers' views and randomness for Find. Let $\bar{K}$ hold $\mathcal{X}$, the view of Gen and the views of Find on $\mathcal{X}$. Given $\mathcal{X}$, its entropy is at most $\kappa+\ell(P+MT)$. Now $\Gamma_1$ holds $\mathcal{X}$ and $B_0$ dummy masters. $D(a)$ holds $a$, the views of $B$ runs of $\mathsf{Send}(a)$, and the views of the dummy masters' Finds on those tokens. $`\Gamma_{u+1}`$ adds $D(a_u)$, and also $D(a^{\circ})$ for a fresh foreign address $a^{\circ}$, with its makers' views.

For $\omega=(\Gamma_1,\bar{K},D)$, run Find lazily over $\omega$ on a random token of $D$. The score $\Psi(\omega)$ is the largest probability, over sets $Z$ of $r$ points outside $\omega$, that this run accepts or queries a point of $Z$. It is 0 if the records of $\omega$ clash. With Issue's points as $Z$, F0 gives $\mathbb{E}\Psi\ge 1-\eta$ on $(\bar{K},D(a_u))$.

*Foreign addresses score high too.* For a uniform $u\le t$, draw a *twin* $\bar{K}'$ from the distribution of $\bar{K}$ given $\Gamma_u$. The chain rule spreads the entropy of $\bar{K}$ over the $t$ levels. So by Pinsker's inequality and the concavity of the square root, replacing $\bar{K}$ by its twin moves $(\Gamma_u,\bar{K},D(a_u))$ by at most $\tau$ on average over $u$, and likewise $(\Gamma_u,\bar{K},D(a^{\circ}))$, since the twin is independent of either $D$ given $\Gamma_u$. An address tester builds $\Gamma_u$ from $u-1$ of its addresses and $u-1$ foreign addresses of its own, makes $D$ of the challenge, draws the twin and accepts with probability $\Psi$. It accepts an address of $k$ with probability at least $1-\eta-\tau$, and a foreign one with at most $\delta_{t-1}$ less. Hence $`\mathbb{E}\Psi\ge 1-\eta-2\tau-\delta_{t-1}`$ on $(\bar{K},D(a^{\circ}))$.

*The tester plays the master.* Now let a keyless tester generate $k$ itself, with $a^{\circ}$ as its target. Let $C(x)$ be the points outside $\bar{K}$ that its Find queries on $x$. On a token of the target, this Find accepts with probability $\varphi$. It equals the lazy one until it queries a point of the makers' views outside $\omega$, which by F1 has probability at most $(P+r)/(B_0+1)$. So $C(x)$ meets the best $Z$ with a probability $\mathrm{hit}$ whose mean is at least $\alpha_1$. The terms in $1/B$ pay for two runs picking the same token of $D$.

*The first test* asks whether the sets $C(x)$ of all $m$ tokens share a point. For the target's tokens, their first points in $Z$ agree with probability at least $\mathrm{hit}^m/r^{m-1}$. Foreign tokens are i.i.d. with those of $\mathcal{X}$. So a point that Find queries on them with frequency $\mathrm{fr}$ is shared with probability at most $\mathrm{fr}^{m}(1-\mathrm{fr})^M\le\mathrm{fr}/\binom{M+m-1}{m-1}$, and the frequencies add up to at most $T$. A hybrid argument over the $m$ tokens gives the first bound.

*The second test* makes a foreign token $x'$ and computes $|C(x_1)\cap C(x_2)|-|C(x')\cap C(x_2)|$, which lies in $[-T,T]$. Its means for the two kinds of challenge $x_2$ differ by the sum, over all points, of the squared difference between the target's frequency and the foreign one. The points of $Z$ alone contribute at least $`(\mathrm{hit}-r\theta^{*})_{+}^2/r`$, where $`\theta^{*}`$ is the largest foreign frequency outside $\bar{K}$. F1' bounds its mean. A repeated token of $D$ leaves $x_2$ uniform, so it changes only the first term, which lies in $[0,T]$. The advantage therefore loses at most $1/(2B)$. $\square$

### Both rates are tight

**Proposition 6 (the two schemes).** Against testers with $Q$ queries, the following hold up to terms $O((Q+t+1)2^{-\lambda})$.

(a) The labels scheme has $\varepsilon(t,2)\le 1/U+t/p^2$, $\delta_t\le tU/p^2$ and $\varepsilon(0,2)\ge(1-p^{-2})/U$.

(b) For $`t<p^2`$ and $\beta=t/(p^4-t^2)$, the two-lines scheme has $\varepsilon(t,2)\le 1/(Up)+3\beta$, $\delta_t\le U\beta$ and $\varepsilon(0,2)\ge(1-p^{-2})/(Up)$.

Let $\varphi=o(1)$. With labels, addresses stay unlinkable for $t\ll p^2/U$. So for $\lambda+\ell U\ll t\ll p^2/U$ the first bound of Theorem 5 gives $\varepsilon(0,2)\ge(1-o(1))/(2r)$, and the truth is about $1/U=2/r$. With two lines, $`\delta_t\le 2U/(3p^2)`$ for $t\le p^2/2=T^2/8$. So for $\lambda+\ell rT\ln erT\ll t\le T^2/8$ the second bound gives $\varepsilon(0,2)\ge(1-o(1))/(2rT)$, and the truth is about $1/(Up)=4/(rT)$. This range needs $T\gg\ell r\ln erT$. The two bounds are thus met up to factors of 4 and 8.

*Proof.* Replace the secret functions of both masters, and in the token game the label functions of the target and of the foreign address, by independent random functions. A tester notices only by a query that contains a hidden seed or key, or if one of these strings equals another or a holder's key, which the term in $2^{-\lambda}$ covers. For the lower bounds, accept if the challenge equals the token shown. A token of the target does so when $j$ repeats, with $y$ in (b). A foreign token must also match a uniform label, or two uniform lines.

(a) A foreign token is a uniform triple of index, label and tag. So is a token of the target, given all else, unless it repeats the index shown or its label, which is then fresh, equals a holder's label of that index. Likewise the tags of a further address of $k$ are fresh values of $F$, unless one of its $U$ labels equals a holder's.

(b) Fix a part $j$. Draw each holder's pair of points as an edge of a bipartite graph, with a copy of $`\mathbb{F}_p^2`$ on each side, and mark the edge with the holder's pair of vectors. Let $d,d'$ be the points of a further address of $k$. Suppose that they lie in different components. Adding any $\Delta$ to $F(j,\cdot)$ on the left vertices of the component of $d$, and subtracting it from $F'(j,\cdot)$ on the right ones, keeps every mark and shifts $F(j,d)+F'(j,d')$ by $\Delta$. So this pair is uniform, given all points and marks. A shortest path from $d$ to $d'$ uses $2i+1$ distinct holders, and imposes $2i+2$ equations, each on a new uniform point. Hence $d$ and $d'$ are connected with probability at most $`\sum_{i\ge 0}t^{2i+1}p^{-4i-4}=\beta`$.

In the address game, a union bound over the $U$ parts gives the claim. In the token game, replace the target's pairs in the parts that the two tokens use by uniform pairs. This costs $2\beta$ if the challenge is the target's, and $\beta$ if it is foreign. A foreign challenge is now uniform and independent of the token shown, and so is a challenge from another part of the target. For the same part and slopes $y_1\ne y_2$, the map from a point to its two lines is a bijection, and so is the map from $(f_0,f_1)$ to $(f_0+y_1f_1,f_0+y_2f_1)$. So the two cases differ only when both $j$ and $y$ repeat, which has probability $1/(Up)$. $\square$

In [a small simulation](../../code/delivery/blind-address-issue/two_token_cells.py), the probability that $d$ and $d'$ are connected stays just below $\beta$, and it rises sharply as $t$ passes $p^2$.

Against quantum queries only the first step of the proof changes. After the replacement, the hidden seeds and keys, at most four, are independent of the oracle and of all that the tester is shown, so a measured query contains one with probability at most $4\cdot 2^{-\lambda}$. The one-way to hiding theorem of [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904) (their Theorem 3) then costs at most $4Q2^{-\lambda/2}$ for each case of the challenge. So the upper bounds hold with $8Q2^{-\lambda/2}$ in place of the term in $Q$, which at $\lambda=128$ reaches 1 at $Q=2^{61}$.

### Schemes whose addresses link

Theorem 5 says nothing when addresses link easily. To reach such schemes, we hand the addresses to the token tester, and need one more tool.

Suppose that a table has divergence $\sigma$ from a uniform one. By Shearer's lemma, a random part that contains each entry with probability at most $\rho$ has divergence at most $\rho\sigma$ on average. That part must be chosen without looking at the table, whereas Find chooses each query from earlier answers. The next fact allows this, at the price of a factor $O(\iota)$, where $\iota$ need only be logarithmic in the number of bits read.

**F4 (adaptive Shearer).** Let an oracle $\mathsf{h}$ with $\ell$-bit answers have any distribution. Let the runs of an algorithm be i.i.d. given $\mathsf{h}$, with randomness that may depend on $\mathsf{h}$. A run queries at most $T$ points, and it queries each point $z$ with frequency $`\mathrm{fr}_{\mathsf{h}}(z)\le\rho`$, for every $\mathsf{h}$ in the support. Let $N_0=\iota/(2e\rho)\ge\iota\ge 1$ be integers, rounding $\rho$ up if necessary. Let $\sigma$ bound the divergence of $N_0$ runs from $N_0$ runs on one uniform oracle, whose randomness is i.i.d. from any fixed distribution. Then, given its randomness, the answers of one run diverge from fresh uniform answers by at most

```math
15.1\,\iota\rho\sigma+2\iota^2\ell T4^{-\iota}.
```

*Proof.* The chain rule spreads $\sigma$ over the runs, so a typical run diverges little, given the earlier ones. We want the first run, and reach it by polynomial extrapolation.

Read the answers bit by bit. A node $o$ of the decision tree is the randomness with all bits read so far. Let $\chi=\pm 1$ be the next bit, of the answer at a point $z$, and $`\bar{\chi}_o`$ its mean. Its divergence lies between $`\bar{\chi}_o^2/(2\ln 2)`$ and $`\bar{\chi}_o^2`$. Put

```math
\mathsf{m}(j)=\mathbb{E}[\chi\cdot 1(\text{none of }j\text{ more runs queries }z)\mid o]=\mathbb{E}[\chi(1-\mathrm{fr}_{\mathsf{h}}(z))^j\mid o].
```

Let $\sigma_j$ be the divergence of run $j+1$ given $j$ runs, so that $`\sum_{j<N_0}\sigma_j\le\sigma`$. Condition on the views of the $j$ runs. Jensen's inequality and exchangeability then give $`\sum_o\Pr[o]\,\mathsf{m}(j)^2\le 2\ln 2\,\sigma_j`$.

The polynomial $`\mathsf{p}(j)=\sum_{i<\iota}\binom{j}{i}\mathbb{E}[\chi(-\mathrm{fr}_{\mathsf{h}}(z))^i\mid o]`$ has degree below $\iota$, and $`\mathsf{p}(0)=\bar{\chi}_o`$. For $`j<N_0`$, the Bonferroni inequalities give $|\mathsf{p}-\mathsf{m}|\le(N_0\rho)^{\iota}/\iota!\le 2^{-\iota}$. Also $`\mathsf{p}(0)^2\le\iota^2\,\mathrm{mean}_{j<N_0}\,\mathsf{p}(j)^2`$, because the $i$-th normalized discrete Chebyshev polynomial has square at most $(2i+1)/N_0$ at 0. So $`\bar{\chi}_o^2\le 2\iota^2(\mathrm{mean}\,\mathsf{m}^2+4^{-\iota})`$, which we sum over the $\ell T$ nodes of a run. $\square$

F4 tolerates runs that sometimes query a *heavy* point, one whose frequency exceeds $\rho$. Mark each such run, let it make no query, and count the mark as part of its randomness. If a run is marked with probability $\xi$, compare with marks that are i.i.d. with that mean. Apply the chain rule to the $N_0$ views first and to their marks second. Each mark adds at most the binary entropy $h(\xi)$, and the modified runs are a function of views and marks. So $\sigma$ grows by at most $N_0h(\xi)$, and the bound by $O(\iota^2h(\xi))$.

With this tool, holders link two tokens in every scheme. The bound is asymptotic, and vacuous at a wallet's sizes.

**Theorem 7 (holders link two tokens).** Take any blind-issue scheme with constant $\alpha>0$ and $\ell T\ge 2$, and put $\bar{r}=(r+s\log\ell T)\log^3\ell T$. Testers with polynomially many queries show that $\varepsilon(t-1,2)\ge c_0/\bar{r}$ once $t\gg\kappa+\ell(P+\bar{r}T^2)$, and that $\varepsilon(t-1,2)\ge c_0/(\bar{r}T)$ once $t\gg\kappa+\ell(P+\bar{r}T\ln e\bar{r}T)$.

*Proof.* The tester imagines a master that fits all it has seen, and runs that master's Find. Either this Find is nearly lazy, and then it accepts the target's tokens, or it returns to heavy points, and then the tests of Theorem 5 apply.

*The tester.* Let $\mathcal{X}$, $\bar{K}$, $\tau$ and the score $\Psi$ be as in Theorem 5, with no dummy masters, so that $\Gamma_1=\mathcal{X}$ and $D(a)$ holds $a$ and $B$ views of Send. Let $\Gamma$ be the tester's view so far, and let $K^{+}$ hold $\bar{K}$ and Issue's views for the addresses in $\Gamma$. A *round* draws a twin of $K^{+}$ given $\Gamma$, and $\tilde{H}$ answers from the twin where it can, and otherwise from $H$. Under $\tilde{H}$, the round makes $L$ foreign tokens and runs the twin's Find on them. It ends by querying $H$ at the twin's points. Only $H$'s true answers count as records of $\Gamma$, and the twin is part of the tester's randomness. *Phase* $u$ has a uniform number $J\le R$ of rounds. Right after its last round has drawn its twin, and before the rest of that round, it takes $a_u$, makes $D(a_u)$ under $\tilde{H}$, and runs the twin's Find $N_0$ times under $\tilde{H}$, each time on a random token of $D(a_u)$. The tester draws $u\le t$, plays $u-1$ phases, and plays phase $u$ as far as its last twin. It then runs that twin's Find, under $\tilde{H}$, on the tokens of the game. All probabilities below are averaged over $u$ and $J$.

*The ideal world.* The pair of $\Gamma$ and the twin is distributed as $(\Gamma,K^{+})$. So by F0, a lazy continuation over $\Gamma$ and the twin is a true run in a world whose master is the twin. We call this world *ideal*.

*Two small losses.* Imagine phase $u$ continued to $R$ rounds without its address. The twins' points outside $\Gamma$ are disjoint from round to round. So a run under $H$ that queries $Q$ points, and whose input does not depend on the phase, meets those of round $J$ with probability at most $Q/R$. Otherwise it is also a run under $\tilde{H}$. This costs $\beta=Bq/R$ for $D(a_u)$, and $Ln/R$ for $L$ foreign tokens. Next, by F3 the divergences of these $R$ rounds from lazy ones add up to at most $ts$. So $L$ foreign tokens made under $H$, with the twin's Finds on them, are within $\gamma=Ln/R+\sqrt{ts/R}$ of the ideal world. There Find accepts them with probability $\varphi$, and its runs on them are i.i.d. with those on $\mathcal{X}$, given the oracle and Gen's view.

*The score is high.* Let $\bar{K}'$ be the part of the twin that matches $\bar{K}$, and put $\omega=(\Gamma_1,\bar{K}',D(a_u))$. Let $D^{H}$ be $D(a_u)$ made under $H$ with the same randomness. As in Theorem 5, $\mathbb{E}\Psi\ge 1-\eta$ on $(\bar{K},D^{H})$. Pass to $D(a_u)$, replace $\bar{K}$ by a second twin, drawn like the first given $\Gamma$ at the start of round $J$, and pass back to $D^{H}$. The replacement costs $\tau$, since round $J$ and $D(a_u)$ enter $\Gamma$ in this phase, and the chain rule spreads the entropy of $\bar{K}$ over the phases. Given that $\Gamma$, the two twins are i.i.d. and independent of $D^{H}$. So one more passage gives $\mathbb{E}\Psi(\omega)\ge 1-\eta-\tau-3\beta$.

*The runs diverge little.* Apply F3 to all $t$ phases. The stages that take an address, make its $D$ and run the $N_0$ Finds diverge by at most $s$ on average from lazy stages with a uniform string for the address. Such a lazy stage is a true run in the ideal world, on a string that is independent of the oracle and of the twin. Forget everything but $\omega$ and the $N_0$ runs. In that world $\omega$ consists of whole views and this string, so by F0 the oracle is uniform outside $\omega$. Forgetting does not increase divergence. So by the chain rule, given $\omega$, the $N_0$ runs diverge from $N_0$ runs on one oracle that is uniform outside $\omega$ by at most $s$ on average. They are i.i.d. given $\omega$ and $\tilde{H}$.

*The first case.* Count only points outside $\omega$, and let a run be marked with probability $\xi$. Apply F4 for each $\omega$, with marks, and average by concavity. A run that rejects when it is marked is within

```math
\Delta=\sqrt{15.1\,\iota\rho s+2.8\,\iota^2h(\xi)+2\iota^2\ell T4^{-\iota}}
```

of the lazy run sharing its randomness and mark, and that lazy run differs from the score's lazy run with probability at most $\xi$. The true run that rejects when marked never queries a heavy point, and since $\omega$ determines the best $Z$, this run meets $Z$ with probability at most $r\rho$. The twin's Find therefore accepts a token of $D(a_u)$ with probability no less than $\mathbb{E}\Psi(\omega)-\xi-\Delta-r\rho$. Since the target's challenge is a random token of $D^{H}$, another $\beta$ is lost, and a foreign one is accepted with probability at most $\varphi+\gamma$. Therefore

```math
\varepsilon(t-1,1)\ge\alpha-\tau-4\beta-\gamma-\xi-\Delta-r\rho.
```

Take $\iota=\lceil\log\ell T\rceil+O(1)$ and $1/\rho$ a large multiple of $r+\iota s$. For a small constant $c$, put $\xi_0=c/\log^3\ell T$. If $\xi\le\xi_0$, the right side is at least $\alpha/2$ once $\tau\le\alpha/8$ and $R$ is large.

*The second case.* Let $\xi>\xi_0$, so that $\xi\rho\ge c_0/\bar{r}$. Two tokens of the target are two different tokens of $D^{H}$, so they can be replaced by two random tokens of $D(a_u)$ at a cost of $\beta+1/B$. Let $C(x)$ be the points outside $\bar{K}'$ that the twin's Find queries on $x$.

For the first test, the first heavy point of a marked run is queried by a second run with probability above $\rho$. So two of the target's sets $C(x)$ meet with probability at least $\xi\rho-\beta-1/B$. Two foreign ones meet with probability at most $T/(M+1)+\gamma$, as in Theorem 5. Take $M\gg\bar{r}T$. Changing one token at a time shows that the difference is at most $2\varepsilon(t-1,2)$.

For the second test, fix $H$, the twin and $D(a_u)$. Let $`\theta^{*}`$ be the largest foreign frequency outside $\bar{K}'$. The target's frequencies at heavy points exceed $\rho$, and add up to at least the probability of a mark. So if $`\theta^{*}\le\rho/2`$, the squared differences add up to at least $\rho/4$ times that probability. To bound the other event, take $j\ge 4$, $L=\lceil 4j/\rho\rceil$ and $M\ge 2L$. If $`\theta^{*}>\rho/2`$, then with probability at least $1/2$ some point outside $\bar{K}'$ lies in at least $j$ of the sets $C(x)$ of $L$ fresh foreign tokens, since that number is binomial with mean above $2j$. In the ideal world, the bound of the first test of Theorem 5 puts that event below

```math
T\binom{L}{j}\Big/\binom{M+j-1}{j-1}\le\frac{5T}{\rho}\,2^{1-j}.
```

With $j=\log(T/(\rho\xi_0))+O(1)$ and $R$ large, $`\theta^{*}>\rho/2`$ has probability at most $\xi_0/2$. The advantage is then at least $\rho\xi/(16T)-O(\beta+1/B)$, with $M=O(\bar{r}\ln e\bar{r}T)$. For either choice of $M$, $\tau\le\alpha/8$ needs only $t\gg\kappa+\ell(P+MT)$, and polynomial $B$ and $R$ make the other losses small. $\square$

## 7. A trapdoor permutation does not hide addresses

Public-key encryption closes the first leak at once. Let every address hold the master's public key and a pair $(d,F(d))$, and let a token be an encryption of that pair. If ciphertexts do not reveal their public key, then no number of holders can recognize another's tokens, and $T=O(1)$. But every address shows the same key, so $\delta=1$. Could a cleverer use of encryption hide that too?

Not as a black box. Decryption lets Find reach the sender's query from the far end. A holder cannot follow it there, which is why Theorem 1 does not carry over to schemes that encrypt. But the address tester of Theorem 4 only compares the queries that two addresses predict, and it can name a decryption without being able to perform it.

So add an ideal trapdoor permutation to $H$. For each length $\lambda$, key generation $\mathsf{g}$ is a random injection from $\lambda$ to $3\lambda$ bits, $\mathsf{e}(pk,\cdot)$ is a random permutation of $\lambda$ bits for every $pk$ of $3\lambda$ bits, and $\mathsf{d}(sk,\cdot)=\mathsf{e}(\mathsf{g}(sk),\cdot)^{-1}$. An algorithm queries $\mathsf{g}(sk)$ before $\mathsf{d}(sk,\cdot)$, and that query counts. Now $\ell$ is the length of the longest answer. Images are uniform strings under every public key, so the scheme above works with this oracle, once a nonce is put beside $(d,F(d))$.

**Theorem 8 (trapdoor permutations).** Fix a length $\lambda_0$, let $Q_0$ bound the number of queries at greater lengths in all the runs of the proof, the testers' included, and put $\zeta_1=Q_0^22^{-\lambda_0}$. Let $XB_0\ge 3$ in Theorem 4. Then Theorems 4 and 5 hold beside this oracle, with three changes.

- $P,r,q,n$ are doubled, except in $\tau$ and in the testers' budgets.
- The gaps $\alpha'$ and $\alpha_1$ lose $O(\zeta_1)$, and $\alpha'$ loses a further $Mq(1+\ln XB_0)/B_0$.
- The testers make twice as many queries, and $2^{4\lambda_0+1}$ more.

*Proof.* We go through what changes in the two proofs. $\Gamma_1$ queries all of $\mathsf{g}$ and $\mathsf{e}$ at lengths up to $\lambda_0$. These are $2^{\lambda}+2^{4\lambda}$ points at length $\lambda$, and they fix $\mathsf{d}$ there too. An entry $\mathsf{e}(pk,y)=y'$ can be reached from two sides, so we give it a forward *handle* $(pk,y)$ and a backward handle $(pk,y')$. Points of $H$ and inputs $sk$ of $\mathsf{g}$ are handles too, each of its own type. A query has one *input handle*, and adds at most two handles to a view. A lazy run answers uniformly at a handle outside its records.

Since $H,\mathsf{g},\mathsf{e}$ are independent, a query whose input handle lies outside the full view has an answer that is uniform outside $Q_0$ values, and its other handle is fresh. At a length above $\lambda_0$, that answer is within $Q_02^{-\lambda_0}$ of uniform. Over $Q_0$ queries this is F0 up to $\zeta_1$, with input handles as the points queried and all handles as the points of a view. Each proof passes between a true run and a lazy one a constant number of times, always in bounding $\alpha'$ or $\alpha_1$. The distributions from which views are drawn are defined by lazy runs, and need no correction. F1 and F1' hold exactly for sets of handles. We may assume $\zeta_1\le 1/2$, and then F2 gains $O(\zeta_1)$ bits, against the same lazy run. In Step 3 these bits join at least $\ell qB\ge 3$ others under the square root, so they cost $O(\zeta_1)$ there too.

In Theorem 4, the learners query every handle of a drawn view, except backward handles $(pk,y')$ for which no $sk$ with $\mathsf{g}(sk)=pk$ is in $\Gamma_u$ or $Y$. The set $`C^{*}`$ holds Find's input handles, so it keeps its size $X$. A true run leaves a lazy one when its input handle is a handle of a view that the lazy one does not read. So Steps 1 to 3 stand, with up to two handles for each query of Gen, Issue, Send and the makers. In $\mathsf{Hit}^{+}$, F1' bounds the probability that the input handles of the true $V$ meet the handles of the $V_j$, and its other handles are recorded, or fresh. A fresh one is uniform outside $Q_0$ values, so it meets a handle of the $V_j$ with probability $O(\zeta_1)$.

What is new is that a dummy address may predict a backward handle that the learner cannot query. We remove these handles from $Z$ as well, so that $Z$ still avoids all the dummies' views. The views drawn for slot $j$ have at most $Mq$ of them. Such a handle is in $`C^{*}`$ only if Find queries the one $sk$ behind it, which no dummy master's Find queried on $x_j$. Given the oracle and $x_j$, the sets of keys that Find queries under $k$ and under the dummy masters are i.i.d., of size at most $X$, and the dummies' views do not depend on the first. So by F1', each of these handles is in $`C^{*}`$ with mean probability at most $(1+\ln XB_0)/B_0$, which gives the further loss for each slot. The address tester compares handles of drawn views, and needs no query for that.

In Theorem 5, the score ranges over sets of $2r$ handles and still takes no queries, since each query of Issue adds at most two handles and Find meets one through its input handle. Records clash if they give a handle two answers. For the same reason F1 in the keyless test counts $2(P+r)$ handles of the makers' views. Find has at most $T$ input handles, so the sets $C(x)$, their frequencies and F1' keep $T$, and $\tau$ stays, since the entropy of $\bar{K}$ counts answers of at most $\ell$ bits, not handles. The keyless tester runs Find under keys that it generated itself. $\square$

So no fully black-box construction from trapdoor permutations and hashes has $T\ll 1/\delta$ while keeping many tokens of an address unlinkable. At an oracle fixed as in Section 5, one of the testers wins, while a reduction that calls it makes polynomially many queries, and so fails against the primitive at almost every oracle. The oracle also gives a KEM, with ciphertext $\mathsf{e}(pk,y)$ and key $H(pk,y)$ for a random $y$. This KEM never errs and never rejects, and it is secure and anonymous under chosen-ciphertext attacks. So no such construction from a KEM with these properties exists either.

The testers are polynomial but enormous. With $Q_0$ about $T^4$ and $2^{\lambda_0}\gg Q_0^2$, they make over $T^{32}$ queries. At $T=2^{12}$ [that is](../../code/delivery/blind-address-issue/holder_tokens.py) $2^{384}$, enough to run Find on every token shown under every master key made from 256 random bits. The hypothesis on tokens is against the same budget, so at that size the bound on $\delta$ says nothing about a scheme with such keys.

## 8. The job does not need key agreement

Black-box public-key encryption is not enough, then. With one payer per address, it is not necessary either. We give an oracle that does the whole job, and beside which key agreement is impossible. The oracle lets the master open any of its tokens, and lets anyone who knows an address open the tokens of that address. So an address is a secret that payer and master already share, and sending it in public gives an eavesdropper the same access.

For each length $\lambda$ and every $k$ of $\lambda$ bits, let $\mathsf{Adr}(k,\cdot)$ be a random injection from $\lambda$ to $3\lambda$ bits. For every $a$ of $3\lambda$ bits, let $\mathsf{Tok}(a,\cdot)$ be one from $\lambda$ to $6\lambda$ bits. All are independent. Algorithms may query these and $H$, and they have three backward queries: $\mathsf{Adr}^{-1}(k,a)$, $\mathsf{Tok}^{-1}(a,x)$ and $\mathsf{Fnd}(k,x)$. The last returns the first $(d,a,y)$ with $a=\mathsf{Adr}(k,d)$ and $x=\mathsf{Tok}(a,y)$, or "none".

**Theorem 9 (no key agreement).** (a) Take addresses $a=\mathsf{Adr}(k,d)$ and tokens $x=\mathsf{Tok}(a,y)$ for random $d$ and $y$, and let Find accept if $\mathsf{Fnd}$ finds something. This scheme has $T=1$, and $\varepsilon,\delta_t\le(Q+t+m)^22^{-\lambda}$ against $Q$ queries. The bound on $\varepsilon$ holds even if the tester can ask for Find's verdict, or for $(d,y)$, on any token but the challenge.

(b) Let two parties, with $Q$ queries and $Q$ messages each, agree on a key with probability $\alpha_0$. Then an eavesdropper with $\mathrm{poly}(Q,1/\gamma)$ queries finds the key with probability $\alpha_0-\gamma$.

*Proof.* (a) All values are fresh unless the tester makes a query with $k$ or $`a^{*}`$. Find's verdicts follow from the shown tokens and the tester's own queries to $\mathsf{Tok}$.

(b) As in the argument of [Barak and Mahmoody](https://eprint.iacr.org/2008/032) for a random oracle, Eve learns everything that Alice and Bob have both touched. Their views are then nearly independent, so a view that she draws for Alice agrees with Bob's about as often as the real one does. The care goes into $\mathsf{Fnd}$, whose answers depend on two tables at once.

Call $(k,d,a)$ and $(a,y,x)$ the oracle's *triples*. The handles $\mathcal{N}(\cdot)$ of a view are each $k$, $(k,d)$, $a$, $(a,y)$, $x$ and point of $H$ that occurs in a query or in a triple seen. A pair $(\mathsf{A},\mathsf{B})$ of views for Alice and Bob is *good* if Eve has every handle in $\mathcal{N}(\mathsf{A})\cap\mathcal{N}(\mathsf{B})$. Let $\pi$ be the distribution of the pair, given the transcript and Eve's view.

*Eve.* Let each step of the protocol be one query and one message, perhaps empty. Eve first queries everything at lengths up to $\lambda_0$. Before each step, and at the end, she repeats the following a uniform number of times below $R$. She draws a pair $(\mathsf{A}',\mathsf{B}')$ from $\pi$, and takes its handles and those of its next query. She then queries all forward points, and makes the three backward queries on all known pairs, until nothing is added. The triples that she finds are the parties', her own or lucky guesses, so she has $O(Q^2R)$ handles. Let $Q_0$, a large multiple of $Q^4R^2$, bound the queries at lengths above $\lambda_0$, and put $\zeta_2=Q_0^22^{-2\lambda_0+2}$. Eve stops, and fails, if she would exceed $Q_0$. Without a lucky guess she has $O(Q^2R)$ handles and stays below $Q_0$, so her records are closed under the three backward queries, as (i) needs. A lucky guess has probability $O(Q_02^{-2\lambda_0})$.

*(i) On good pairs, $\pi$ is nearly a product.* Let $\mathsf{A}$ and $\mathsf{B}$ each fit the transcript and Eve's records, and form a good pair. We claim that they fit together. Two triples clash only if they share a forward point, or $(k,a)$, or $(a,x)$. If one party's triple refutes the other's "none" for $(k,a)$ or $(a,x)$, then that pair is in both views. Other answers for these pairs are triples, since the maps are injective. Refuting an answer for $(k,x)$ takes two triples, $(k,d,a)$ and $(a,y,x)$. If both are the other party's, then $k$ and $x$ are in both views. Otherwise Eve has $a$, and $k$ or $x$. She also does if a triple of each party refutes an answer of her own. In every case Eve has queried that pair, and her record decides.

Common triples are Eve's. Given her records, which fix the oracle at lengths up to $\lambda_0$, a consistent set of further answers has probability $(1\pm\zeta_2)\prod 2^{-\text{length}}$, over its new triples and points of $H$. So $\pi(\mathsf{A},\mathsf{B})=(1\pm\zeta_2)\pi_1(\mathsf{A})\pi_2(\mathsf{B})$ on good pairs, for some functions $\pi_1,\pi_2$.

*(ii) A query seldom touches the other party's private handles.* The true pair $(\mathsf{A},\mathsf{B})$ and Eve's next draw $(\mathsf{A}',\mathsf{B}')$ are i.i.d. from $\pi$. The true pair and its next query have at most $12Q$ handles. The new handles of successive draws are disjoint, so they meet these with mean probability at most $\gamma_0=12Q/R$. Where both pairs and both cross pairs are good, swapping $\mathsf{B}$ and $\mathsf{B}'$ changes probabilities by a factor $1\pm 5\zeta_2$.

Let $\mathrm{Bad}$ say that $(\mathsf{A},\mathsf{B})$ is good, and that an input handle of Alice's next query is a handle of $\mathsf{B}$ but not of Eve. The *input handles* of a query are all the handles that occur in it, so $k$ as well as $(k,d)$ for $\mathsf{Adr}(k,d)$, and $a$ as well as $(a,y)$ for $\mathsf{Tok}(a,y)$. Suppose that $(\mathsf{A}',\mathsf{B}')$ is good too. Then either a cross pair is not good, or after the swap that handle is new in $\mathsf{B}'$. So

```math
\Pr[\mathrm{Bad}]^2\le\mathbb{E}[\pi(\mathrm{Bad})\,\pi(\mathrm{good})]\le\gamma_0+(1+5\zeta_2)\gamma_0.
```

*(iii) Neither does its answer.* If no input handle is private to the other party, then any triple of that party in the answer is Eve's, by the cases of (i). An unseen triple has a fresh image, or is found backward with probability $O(Q_02^{-2\lambda_0})$. So the true pair stays good throughout, except with probability $2Q\sqrt{3\gamma_0}+\zeta_2$. At the end Eve outputs the key of $\mathsf{A}'$. By the swap, it agrees with Bob's with probability $\alpha_0-O(Q\sqrt{\gamma_0}+\zeta_2)$. Take $R=O(Q^3/\gamma^2)$, and then $2^{\lambda_0}$ a large multiple of $Q_0/\sqrt{\gamma}$, so that $\zeta_2$ is below $\gamma$ and below $1/10$. $\square$

For constant $\gamma$, Eve queries all pairs of $O(Q^5)$ handles, so $Q_0$ and $2^{\lambda_0}$ are about $Q^{10}$. Exhausting the short lengths then takes her about $Q^{40}$ queries.

This places the job among the usual primitives, as far as fully black-box constructions go. Hiding many tokens from any number of holders, at $T=O(1)$, takes more than hashes (Theorem 1). It follows from key-private encryption (Section 7), but does not give key agreement (Theorem 9). With unlinkable addresses as well it still gives none, and yet even trapdoor permutations do not provide it (Theorem 8).

## 9. Adding ciphertexts: a scheme from LPN

One way past both bounds is the ability to add ciphertexts. Let the master have a secret-key encryption scheme whose ciphertexts look random and can be added. An address is an encryption of its name $d$, with many encryptions of 0. To make a token, the sender adds a few of the latter to the former. Addresses look random, so they do not link, and one decryption names the address of any token.

[The diversified KEM](diversified-kem.md) reaches practical sizes with a similar use of Module-LWE, in which an address is a batch of samples under one secret. Here we want to see how weak an assumption suffices, and the result is only asymptotic.

LPN, in dimension $n'$ and at a constant noise rate $`\mu<1/2`$, says that $(\mathbf{A},\mathbf{As}+\mathbf{e})$ is pseudorandom over $`\mathbb{F}_2`$. We use the usual normal form, with $\mathbf{s}$ drawn like the noise. A sum of $j$ noise bits has bias $(1-2\mu)^j$, so we can afford to add only logarithmically many ciphertexts. That hides a limited number of tokens from a tester who never sees the address. To hide any number, the sender adds a little noise of its own, which makes the tokens samples of *sparse LPN* with the address as the secret. That assumption has a uniform secret and random rows of super-constant weight, and says that the noisy products are pseudorandom given the rows (see [Dao, Ishai, Jain and Lin](https://eprint.iacr.org/2023/1593)). We use it at logarithmic weight, in dimension $L$ and at noise rate $L^{-c_2}$, for some constant $`c_2<1/2`$.

**Theorem 10 (addresses from LPN).** (a) Assume LPN. Then there is a naming scheme with polynomial-time algorithms and negligible $\eta,\varphi,\psi,\delta_t$ and $\varepsilon(t,m)$ against polynomial-time testers, for all polynomial $t$ and any polynomial $m$ fixed in advance. (b) Assume sparse LPN too. Then $m$ need not be fixed in advance. The bound on $\varepsilon$ holds even if the tester can query Find on any token but the challenge.

*The scheme.* Choose $w'=c_1\log n'$ so that $(1-2\mu)^{2w'+1}\ge(n')^{-0.1}$. Let $\mathrm{Rep}$ be a repetition code from $\lambda$ to $n''=\mathrm{poly}(n')$ bits, and $f$ a pseudorandom function.

- The master key is a seed and an $n'\times n''$ matrix $\mathbf{S}$ of bits of rate $\mu$.
- Issue draws $d$ and sets $(k_d,\mathbf{A},\mathbf{E})=f(\text{seed},d)$. Both matrices have $L+1$ rows, with $\mathbf{A}$ uniform and $\mathbf{E}$ of rate $\mu$. It computes $\mathbf{B}=\mathbf{AS}+\mathbf{E}$ and adds $\mathrm{Rep}(d)$ to row 0. The address is $(k_d,\mathbf{A},\mathbf{B})$.
- Send draws $y$ and sets $(\mathbf{r},\mathbf{e},\mathrm{tag})=f(k_d,y)$, with $\mathbf{r}$ of weight $w'$. The token is $y$, the tag and $`(\mathbf{x}_A|\mathbf{x}_B)=(1,\mathbf{r})(\mathbf{A}|\mathbf{B})+\mathbf{e}`$.
- Find decodes $`\mathbf{x}_B+\mathbf{x}_A\mathbf{S}`$ to $d$, recomputes the token from $(d,y)$, and compares.

In (a), $\mathbf{e}=0$ and $L=n'mw'$. In (b), $L=(n')^{1/c_2}$ and $`\mathbf{e}=(\mathbf{e}_A|\mathbf{e}_B)`$ has rate $1/n'$. It is reset to 0 if $`\mathbf{e}_A`$ has weight above $w'$, or if $`\mathbf{e}_B`$ fills a fraction $(n')^{-0.1}/8$ of a block of the code.

*Proof.* Replace $f(\text{seed},\cdot)$ by a random function. Find decodes

```math
\mathbf{x}_B+\mathbf{x}_A\mathbf{S}=\mathrm{Rep}(d)+(1,\mathbf{r})\mathbf{E}+\mathbf{e}_A\mathbf{S}+\mathbf{e}_B.
```

For fixed $`(\mathbf{r},\mathbf{e}_A)`$, the two middle terms sum to independent bits of bias at least $(n')^{-0.1}$. There are only $2^{O(\log^2n')}$ such pairs, so with long enough blocks, all but $2^{-\lambda}$ of addresses have *all* their tokens decoded correctly. Hence Find accepts exactly the tokens of held addresses and the tokens shown, unless the tester forges a tag. The reduction from forgery holds $\mathbf{S}$, and after it we can answer for Find without $\mathbf{S}$.

Now replace $f$ under the target's key by a random function too. One LPN hybrid per column of $\mathbf{S}$, with $(t+1)(L+1)$ samples, makes every $(\mathbf{A}|\mathbf{B})$ uniform, so addresses are independent. In (a), each $\mathbf{r}$ picks a row that was not used before, except with probability $(mw'/L)^{w'}$, so $m$ tokens are uniform. In (b), a reset has probability at most $1/w'!+2^{-\lambda}$, and one sparse-LPN hybrid for each of the $n'+n''$ columns, with $m$ samples, makes the tokens uniform. $\square$

The reductions run the tester once and pass it only classical strings. So the theorem also holds against quantum polynomial-time testers whose queries to Find are classical, if the assumptions and $f$ resist quantum attackers.

The scheme of (a) has $`m<s`$, where Theorems 1 and 4 say nothing, so it beats only the bounds of Section 6. The scheme of (b) beats them all. Tokens with equal $\mathbf{r}$ link, so $\varepsilon\ge 2^{-O(\log^2n')}$, which is negligible but far from exponentially small. Tokens are also long, at $n'+n''$ bits besides the nonce and tag, and we know no way to reach $O(\lambda)$ bits from these assumptions.

Are these assumptions really weaker than public-key encryption? At polynomial hardness, neither alone is known to give it, as Dao, Ishai, Jain and Lin and [Corrigan-Gibbs, Henzinger, Kalai and Vaikuntanathan](https://eprint.iacr.org/2024/1760) discuss. But a pair of assumptions can do more, as [Agrawal et al.](https://eprint.iacr.org/2023/488) show for a form of LPN together with $k$-XOR. And at hardness $2^{\omega(\sqrt{n'})}$, which is commonly assumed, [Yu and Zhang](https://eprint.iacr.org/2016/514) build public-key encryption from LPN with $\mu\le 1/10$, by the same sums of logarithmic weight.

Read in the other direction, the construction shows that adding ciphertexts is beyond our oracles. Even a single addition would beat the two-token bound.

**Corollary 11 (one addition).** Consider secret-key encryption whose ciphertexts, in any number, are pseudorandom elements of one public samplable group, with unique encodings and no secret common setup. Suppose that the sum of two encryptions of 0 decrypts to 0, while a uniform element does so with probability at most 1/2. Such encryption has no fully black-box construction from one-way functions or trapdoor permutations.

One source of such encryption is a 2-bounded input-homomorphic weak PRF, as defined by [Alamati, Montgomery, Patranabis and Roy](https://eprint.iacr.org/2019/108).

*Proof.* Let encryption make $r_0\ge 1$ queries. An address is $L=400r_0$ encryptions of 0, a token is the sum of two of them, and Find accepts if it decrypts to 0. So $r=Lr_0$ and $\varphi\le 1/2+o(1)$. Addresses are pseudorandom, and the sums of two different pairs of uniform elements are jointly uniform. Up to a negligible term, then, $\varepsilon(0,2)\le 1/\binom{L}{2}$. But with $M\gg rT$ and $\alpha_1\to 1/2$, Theorems 5 and 8 give $2\varepsilon(0,2)\ge(1-o(1))/(32Lr_0)$ on a set of oracles of positive measure. That is more than $4/(L(L-1))$. $\square$

## 10. The same job in three other settings

### Key detection

A receiver holds $n_1$ independent keys, and must tell which of them made a tag, while to anyone without the keys the tags stay anonymous. [Auerbach et al.](https://eprint.iacr.org/2026/1926) prove, in their Theorem 11, that with $T$ random-oracle queries the receiver succeeds with probability at most $(T+1)/n_1$, plus a negligible term. They allow it precomputed advice of polynomial size, and need anonymity only against polynomial-time testers. Their tags consist of nested oracle values and a part that does not depend on the key.

We expect the proof of Theorem 1 to give $(T+1)/n_1+o(1)$, advice included, for tags of any shape that look uniform over polynomially many uses. Level $u$ would use key $u$, and "outputs index $u$" would replace "accepts". Our testers have unlimited computation, so neither result would contain the other. Auerbach et al. also ask for faster detection from "more structured primitives". Theorem 10 gives it, but only for keys that the receiver issues. A bypass that they name is also for keys from one master: [Goyal and Vaikuntanathan](https://eprint.iacr.org/2022/179) aggregate keys of identity-based encryption, with a decryption that is told which identity was used. [Len, Grubbs and Ristenpart](https://eprint.iacr.org/2022/1680) formalize key identification for authenticated encryption.

### RFID tags

A reader must identify one of $n_1$ tags, which an observer should be unable to tell apart even after opening other tags. Let each tag have an independent symmetric key, modeled as a random oracle of its own, and use no other cryptography. [Damgård and Østergaard](https://eprint.iacr.org/2006/234) prove, in their Theorem 1, that the reader must then use about half of the $n_1$ keys, if privacy is to survive the opening of $n_1-2$ tags. This settles a conjecture of [Juels and Weis](https://eprint.iacr.org/2006/137), who defined strong privacy for RFID tags. The proof needs only one session of any length, a weak form of soundness, and an efficient active adversary.

Our bounds reach keys that are made jointly, like the columns of Damgård and Østergaard's own scheme. Let tags and reader be stateless, and let the reader name the tag from one message, with error $\eta=o(1)$. If privacy is to last for $m\gg s+\ell qP/n_1$ sessions with the other tags open, Theorem 2 gives $2T\ge(1-o(1))(n_1-1)$. Theorem 3 covers several messages, without setup queries, and gives $T\ge(n_1-1)/(300\varrho)$. With jointly made keys, a single session escapes these bounds, as does a reader that need not name the tag.

[Burmester, de Medeiros and Motta](https://eprint.iacr.org/2007/402) make the reader's work constant with a trapdoor function. In our model, where the two challenge tags stay closed, Theorem 9 shows that private naming with one query gives no fully black-box key agreement.

### Invertible pseudorandom functions

An *invertible pseudorandom function* (IPF) is an injective PRF with an inversion algorithm, and a pseudorandom permutation (PRP) is a special case. A key constrained to a prefix evaluates and inverts the function on inputs with that prefix, while other values stay pseudorandom. [Boneh, Kim and Wu](https://eprint.iacr.org/2017/477) construct constrained IPFs for one key from LWE, and for many keys from obfuscation. They ask: "Can we build a prefix-constrained IPF from one-way functions?" Their Definitions 3.10 to 3.12 give the adversary many constrained keys, and oracles for evaluation and inversion.

This is our problem again. The key of a prefix is an address, its value at a suffix is a token, and the master cannot invert a value without naming the prefix. So in black-box terms, the answer depends on how many keys are given out.

**Corollary 12 (prefix-constrained IPFs).**

(a) Let prefix and suffix have super-logarithmic length. There is no fully black-box construction of a many-key prefix-constrained IPF or PRP from one-way functions. Security for $t$ keys forces inversion to make $T$ queries, with $2T\ge(1-o(1))t$.

(b) One-way functions and a public random string give an IPF that is secure for $O(1)$ bit-fixing keys, and hence for $O(1)$ prefixes of any lengths. At one prefix length, they give one for any number $t$ of keys fixed in advance.

(c) At one prefix length, the assumptions of Theorem 10(b) and such a string give an IPF for any number of keys. Such IPFs give no black-box key agreement.

A bit-fixing key covers the inputs with given bits at given positions. The public string makes the function injective for all keys at once, and is a small departure from Boneh, Kim and Wu's Definition 3.2, which has none. We expect that perfectly correct public-key encryption with pseudorandom ciphertexts gives (c) as well.

*Proof.* (a) Take the key of a random prefix as an address, its value at a random suffix as a token, and the prefix as its name. Theorem 2 gives advantage $1-\lambda^{-4}$, which is at most twice the advantage in the IPF game. Markov's inequality and the Borel–Cantelli lemma fix an oracle, and the reverse Fatou lemma does so for the second claim. Both claims stand if the function also reads a public random string and, as in (b) and (c), is correct for all but a fraction $2^{-\lambda}$ of the strings. Theorem 2 holds at each string, and the bad strings cost the tester only $O(2^{-\lambda})$ on average.

(b) This is the columns scheme, with the nonce computed from the input by a PRF, as in the synthetic-IV (SIV) mode of encryption. Derive $n_2$ pairs of keys $`(k_j,k'_j)`$ from a seed, and give each input $\upsilon$ a set $\Sigma(\upsilon)$ of them. For bit-fixing keys, it has the pairs indexed by $t$ positions and the bits of $\upsilon$ there, as in the constrained PRF of [Davidson, Katsumata, Nishimaki and Yamada](https://eprint.iacr.org/2018/982). At one prefix length, it is the prefix's set in a $t$-cover-free family. A constrained key holds the pairs that its inputs use. With public uniform strings $`\mathsf{r}_j`$, the value at $\upsilon$ is

```math
y=\bigoplus_{j\in\Sigma(\upsilon)}f(k'_j,\upsilon),\qquad(0^{w_0},\upsilon)\oplus\bigoplus_{j\in\Sigma(\upsilon)}\big(f(k_j,y)\oplus\mathsf{r}_j\big).
```

To invert, find the pads that restore the zeros, by Gaussian elimination over the pairs held, and then recompute the value. Take $w_0=n_2+|\upsilon|+|\text{seed}|+\lambda$. For all but $2^{-\lambda}$ of the public strings, the pads are then linearly independent at every seed and $\upsilon$.

For security, answer inversion queries from earlier evaluations and the keys given out. A wrong answer means that the adversary forged $y$, at an input $\upsilon$ that the reduction can find with the $k_j$ alone. No evaluation and no key given out by then covers $\upsilon$, so some pair of $\Sigma(\upsilon)$ was then held by no one. A reduction that guesses this pair and the query, and knows every other key, predicts its value at $\upsilon$. We make this change first, while all keys are real. Then guess a pair, and abort unless it is the first pair of the challenge's set $`\Sigma(\upsilon^{*})`$ that no holder has at the end. This happens with probability exactly $1/n_2$ whatever the adversary's view, so the abort does not bias the advantage. It makes $`y^{*}`$ fresh, and then the pad.

(c) For prefix $d$ and suffix $\upsilon$, make the token of Theorem 10 with nonce $y=f'(k_d,\upsilon)$, append $\upsilon\oplus f''(k_d,y)$, and recheck $y$ when inverting. Here $f,f',f''$ use separate domains that name all lengths, and $\mathbf{S}$ comes from the seed on a domain of its own. Xor the randomness of $\mathbf{S}$ and $\mathbf{E}$ with the public string, and lengthen the blocks for a union bound over all seeds and $d$. The reduction guesses the place of the challenge prefix $`d^{*}`$ among the prefixes seen, and a wrong inversion again means a forged $y$. The reduction decodes $d$ with $\mathbf{S}$ and unmasks a suffix $\upsilon$ that was not evaluated, with $y=f'(k_d,\upsilon)$, even if $y$ itself was seen before. It bounds this while it still holds $\mathbf{S}$, before the LPN hybrids. For the last claim, the proof of Theorem 9(a) allows $d$ and the suffix to be chosen, and a uniform string in place of a foreign token. At length $\lambda$, the map $(d,\upsilon)\mapsto\mathsf{Tok}(\mathsf{Adr}(k,d),\upsilon)$ has a collision for some $k$ with probability at most $2^{\lambda}2^{4\lambda-1}2^{-6\lambda}=2^{-\lambda-1}$. Below length 10, let the function pad its input with zeros instead. It is then injective for every key at every length, for all but $2^{-10}$ of the oracles. A key agreement built on it is correct at those oracles, so Eve fails with mean probability below $2^{-9}$. As in Section 5, a set of such oracles of positive measure lets her succeed with probability 0.9 for infinitely many $\lambda$, while the IPF is secure at almost every oracle. $\square$

Boneh, Kim and Wu also ask "do prefix-constrained PRPs exist?", and [Liu, Montgomery and Zhandry](https://eprint.iacr.org/2022/1620) list the question as open. A permutation has no room for a nonce or a row of zeros. Instead we encrypt the suffix under a key that depends on the prefix, and then the prefix under a key that depends on the result. The master undoes the two steps in reverse order. A holder must take the second step for its own prefix without learning the second key, and that is where we use stronger tools. One is obfuscation. The other is the *shift-hiding shiftable function* of [Peikert and Shiehian](https://eprint.iacr.org/2017/1094), a keyed function with derived keys that compute approximately its sum with a hidden function, the shift.

**Proposition 13 (prefix-constrained PRPs).** Fix one prefix length, and let prefix and suffix have super-logarithmic length. Prefix-constrained PRPs exist (a) for many keys, from indistinguishability obfuscation and one-way functions. They exist (b) for one key, chosen before the parameters, from one-way functions and a shift-hiding shiftable function with these properties for the shift used below.

- A key for a shift can be simulated without the shift.
- Evaluation with such a key differs from the function plus the shift by a negligible fraction of the modulus.
- Except with negligible probability, no efficient adversary finds a point where evaluation with a simulated key is that near the rounding border.

In (b), constrained evaluation is computationally correct, as in Remark 5.1 of Boneh, Kim and Wu: inputs on which it errs are hard to find. Peikert and Shiehian prove the three properties as their Lemmas 3.2, 3.8 and 3.7, for shifts of a circuit size fixed at setup and a modulus of $\lambda^{\mathrm{poly}(\lambda)}$. They assume LWE with subexponential approximation factors, and a one-dimensional rounded form of SIS that is no easier than LWE at their parameters.

*Proof.* With strong PRPs $\mathsf{E}$, independent keys $k_1,k_2$, and a function $f''$ chosen below, map $(d,\upsilon)$ to the two halves

```math
y=\mathsf{E}(f(k_1,d),\upsilon),\qquad\mathsf{E}(f(k_2,y),d)\oplus f''(y).
```

This is a permutation. To see that it is a strong PRP, replace both halves by independent ideal tweakable permutations. A new answer is then uniform, up to birthday terms in the two lengths, unless the half computed first repeats an earlier one. The function $f''$ only permutes the outputs. The key for $d$ is $f(k_1,d)$, with a program that computes the second half from $y$. A holder tests the second half before inverting the first.

Guess the place of $`d^{*}`$ among the prefixes seen, inversion answers included, and make its permutation ideal. Whether the challenge is real or random, its first half $`y^{*}`$ is now fresh, and may be drawn at the start. Abort if it occurs as a first half, in a query or an answer, before the challenge.

(a) Take $f''=0$ and $f$ puncturable, and obfuscate the programs. Puncture $k_2$ at $`y^{*}`$, and hardwire each program's value there.

(b) Take $f''$ to be the shiftable function, rounded mod 2. The program is its key for the shift $y\mapsto\mathsf{E}(f(k_2,y),d)$, scaled by half the modulus, which preserves the distance to the border. By the three properties, we may compute $f''$ from the program and the shift, and then simulate the program, which avoids the border.

The abort and the border event can be tested efficiently, so their probabilities carry across the hybrids. In both cases $`\mathsf{E}(f(k_2,y^{*}),\cdot)`$ is then ideal, and real and random challenges differ by $O(Q2^{-|d|}+Q2^{-|\upsilon|})$. $\square$

With a random oracle and an ideal cipher, [another one-key construction](../signing/prefix-constrained-prp.md) gives an exact key that may be chosen adaptively.

## 11. Limits, open questions and related work

One might hope for a simpler Theorem 4: that $X\ge c_0\min(m,N)/\delta$ as soon as $m>s$ tokens are unlinkable, with address testers that make only twice as many queries as Send. Three examples of Section 3 rule this out. Shuffled keys defeat such cheap address testers. Tables beat the bound as $\ell/w$ grows. And the puzzle beats it if tokens need only resist testers with far fewer than $T$ queries. Theorem 4 avoids these cases with stronger testers, more tokens and the loss of a factor $\ell q^2\ln m$.

Several questions remain open.

- **Cheaper testers.** The puzzle shows that token testers need about $T$ queries, and Theorem 4 uses over $T^4$. Where does the truth lie?
- **The cost of issuing.** Our bounds weaken as $r$ grows, although an address has only $s$ bits. Can $r$ be replaced by $O(sT)$ in the number of tokens, $\ell qr$, or by $s$ in the two-token rate $c_0/r$?
- **Two tokens.** For a given $T$, against how many holders can $\varepsilon(t,2)$ be negligible?
- **Constrained keys.** Do one-way functions give a prefix-constrained PRP for one key, at the lengths of Proposition 13? Can our many-key constructions serve all prefix lengths at once?
- **Other models.** The bounds do not cover senders that read their earlier tokens, issuers that keep state, or schemes that make quantum queries. And does Theorem 5 survive ideal succinct arguments, or garbling as modeled by [Garg, Hajiabadi, Mahmoody and Mohammed](https://eprint.iacr.org/2018/555)?

The proof of Theorem 1 is akin to that of [Hajiabadi, Langrehr, O'Neill and Wang](https://eprint.iacr.org/2024/1877), who separate private-key inner-product encryption from random oracles by covering the encryptor's queries with keys that can decrypt. Earlier separations in this line are those of [Boneh, Papakonstantinou, Rackoff, Vahlis and Waters](https://crypto.stanford.edu/~dabo/pubs/abstracts/noibe.html) for identity-based encryption, and of [Katz and Yerukhimovich](https://doi.org/10.1007/978-3-642-10366-7_12) for predicate encryption. Our Step 3 is close to Lemma 1 of [Garg, Gunn and Wang](https://eprint.iacr.org/2025/1021), that a finite key can hide only finitely many samples. The twins of Section 6 are close to the mutual-information argument of [Li, Li, Li and Liu](https://eprint.iacr.org/2024/830), and F3 to the treatment of presampling by [Guo, Li, Liu and Zhang](https://eprint.iacr.org/2020/1589).

F4 has relatives in the deviation bounds for decision forests of [Tang and Zhang](https://eprint.iacr.org/2015/1070), which lose with the depth, and in the non-adaptive Shearer bound of [Dinur, Keller and Marmor](https://eprint.iacr.org/2025/783). [Benjamini, Schramm and Wilson](https://arxiv.org/abs/math/0410282) and [Schramm and Steif](https://arxiv.org/abs/math/0504586) study algorithms that read each bit rarely.

Theorem 9 is close to the separations of key agreement from constrained PRFs by [Langrehr](https://eprint.iacr.org/2025/1338), and from private constrained PRFs by [Bi, Dai and Ma](https://eprint.iacr.org/2025/1196). We expect the case of bounded $m$ and perfect agreement to follow from Langrehr's result. Theorem 10 is close to Yu and Zhang's encryption, to the pseudorandom codes of [Christ and Gunn](https://eprint.iacr.org/2024/235), and to the subset sums of [Rothblum](https://eccc.weizmann.ac.il/report/2010/146/), which turn homomorphic secret-key encryption into public-key encryption.

Corollary 12(b), (c) and Proposition 13 have the synthetic-IV shape of Boneh, Kim and Wu's constructions: one part of the output is computed from the input, and then serves to encrypt the rest. The two rounds of Proposition 13 appear in the domain extender of [Coron, Dodis, Mandal and Seurin](https://eprint.iacr.org/2009/356). Part (b) of the proposition resembles the constrained PRFs of [Couteau, Meyer, Passelègue and Riahinia](https://eprint.iacr.org/2023/387). We expect a wider, selective form of part (a) to follow from the permutable PRPs of [Shmueli and Zhandry](https://eprint.iacr.org/2025/486), or from Lemma 9 of [Canetti, Luo and Zhang](https://eprint.iacr.org/2026/1398).
