# The price of free wiring: what extraction from a deep proof must lose

A merged proof stands for a long history. Each step took two earlier messages and derived a new one, and the verifier sees only the last message and one short proof. Suppose that this message is bad. Then the history contains a *fault*, a step that turned good inputs into a bad output, perhaps by a forged signature. A security reduction would like to find it. This page asks how much such a reduction must lose, with no random oracle, when the history is deep and *freely wired*: any message may feed any number of later steps, in a pattern that the attacker chooses.

The usual reduction guesses a path down from the top, left or right at each of $D$ levels, and loses a factor $2^D$. If there are only $w$ possible messages, that is wasteful, since many paths lead to the same message. We can instead walk down $t$ levels, guess the message that we reach, forget the path and start again from there. Each walk costs $2^t$, but these costs only add. Each of the $D/t$ guesses multiplies the loss by about $w$. Balancing the two gives a loss of $2^{O(\sqrt{D\log_2 w})}$.

Our main results, Theorems F1 and F2, limit how much better a broad class of black-box reductions can do. They give an attacker with unlimited computation that always proves a bad message, yet almost never reveals a fault and is almost no help against the reduction's assumptions. The attacker draws its history from a distribution with some *negative* probabilities, in which the trail of bad messages fades out without ending anywhere. Choosing its parameters gives a loss of the same shape, $2^{\Omega(\sqrt{D\log_2 w})}$, for depths from $16\log_2w$ up to a small power of $w$.

These lower bounds are asymptotic, and they concern proofs of security rather than the soundness of any scheme. They need a graph far wider than a proof is long: with $2^{13}$ bits of proof and parameters, [we compute](../../code/recursion/free-wiring-price/) that they are vacuous below $w=2^{1170}$. So they describe a difficulty in the theory of [recursion](../../07-recursion.md), and have no consequence for the ledger designs in these notes.

## 0. Results

A reduction loses in two places. Its *loss on extraction* compares the attacker's success with the probability of finding a fault, and so says how hard faults must be to find. Its *loss on the tools* says how secure the encryption and batch arguments inside the proof system must be. The distinction is useful because a designer can enlarge the tools, while the faults may be forgeries of other people's signatures.

The upper bounds trade one loss against the other. The table omits factors polynomial in $D$, $w$ and the security parameter $\lambda$.

| Method | Loss on extraction | Loss on the tools |
|-|-|-|
| Guess a path | $2^D$ | $2^D$ |
| Guess the fault (Theorem U1) | $1$ | $2^D$ |
| Walk in $g$ equal stages (Theorem U2) | $(4w)^g$ | $`(4w)^g\,2^{D/g}`$ |
| Walk in balanced stages (Theorem U2) | $2^{\sqrt{2D\log_2 4w}}$ | $2^{\sqrt{2D\log_2 4w}}$ |

The lower bounds apply to reductions that assume a search or bit-guessing game to be hard, and that either call the attacker at most $w^{1/26}$ times or run in strict polynomial time without knowing how often it succeeds. The rates in section 5 follow the last two rows, if $D$ is large against $\log_2w$, and $D$ and the lengths of the parameters and proofs are below $w^{1/200}$. The first two claims below are for reductions of the first kind whose guarantee is not trivial (section 3), and for signatures or one-way functions whose error is below the leak, as the Corollary in section 5 makes precise. One of the two losses has a leading exponent of at least about $0.07\sqrt{D\log_2 w}$, where the upper bound has about $1.41\sqrt{D\log_2 w}$. Holding the loss on extraction to $w^g$ forces a loss of $2^{\Omega(D/g)}$ on the tools, for $D\ge250g^2\log_2w$. And given one-way functions, the two losses cannot both be polynomial once the depth is more than logarithmic in $\lambda$ and $w$ is a large enough polynomial, provided that the depth and the lengths stay below a polynomial in $\lambda$ that does not depend on $w$.

Guessing the fault and the lower bounds both carry over to proofs that a set of signers satisfies a monotone policy. For a policy with $n$ inputs and depth $d$, Theorem M lowers the loss on extraction from $O(n2^d)$ to $2n$. Deep policies then have aggregate signatures in which only the batch argument and the hash need to be $2^d$-secure, and the signers keep their ordinary keys.

## 1. Two settings

Attackers and reductions are classical circuits. The end of section 2 extends the upper bounds to quantum attackers, and section 10 extends the lower bounds to quantum reductions. We write $\mathrm{ow}(S)$ and $\mathrm{euf}(S)$ for the best probability with which a circuit of size $S$ inverts a given one-way function or forges a signature. A tool is *$`T`$-secure* if circuits of size $\mathrm{poly}(\lambda T)$ have an advantage against it that is negligible in $\lambda T$. So its error stays negligible when multiplied by $T$. Letters that section 2 introduces are local to it, and those introduced in a proof are local to that proof.

### Monotone policies

A *policy* is a monotone function $f$ of $n$ bits, such as "two of these three have signed". A batch argument for $f$ proves that the inputs with valid witnesses satisfy it. A set $J$ of inputs is *necessary* if $f$ is 0 on the string that is 0 exactly on $J$. So whoever makes an accepted proof ought to know a witness for some input in $J$.

[Farber Brodsky, Choudhuri, Jain and Paneth](https://eprint.iacr.org/2024/899) make this precise as *adaptive subset extraction* (their Definition 5.2). Setup outputs a reference string $\mathsf{crs}$ and a trapdoor. It does not read the policy $f$, but $f$ is fixed before it runs, here and in the aggregate signatures of section 2. Given $\mathsf{crs}$, the attacker outputs a statement, which says what the valid witnesses are, together with a proof and a set $J$. From the trapdoor and the proof, the extractor outputs an index $i$ and a witness. Write "extracted" for the event that $i\in J$ and the witness is valid. The requirement is

```math
\Pr[\text{extracted}]\ \ge\ \frac{1}{\alpha}\Pr[\text{the proof is accepted and }J\text{ is necessary}]-\mathrm{negl}(\lambda)
```

for a polynomial $\alpha$, with proofs at most $\mathrm{poly}(\lambda)$ times as long as one witness.

They achieve $\alpha=O(n)$ for policies that read their input once in space $S$, from $2^S$-secure tools (their Theorem 7.2), and $\alpha=O(n2^d)$ for circuits of depth $d=O(\log\lambda)$ (their Theorem A.2). Their overview states the second result, which uses the scheme in section 8 of [Brakerski et al.](https://eprint.iacr.org/2023/1050), for any depth $d$, from $2^d$-secure batch arguments. The aggregate signatures built on it lose $\alpha$ in the reduction to the signers' scheme, which must then be $2^d$-secure as well.

### Merged proofs

For merged proofs, or *proof-carrying data*, we use the definitions in section 2 of [the page on fault extraction](fault-extracting-pcd.md). A step is a *tuple*: an output message, at most two input messages and some local data. A step with no inputs is a *source*. A predicate $\mathbb{C}$, with an index $\beta$ such as a public key, says which tuples are *compliant*. From a compliant tuple and proofs for its inputs, the prover makes a proof for its output. The public parameters $\mathsf{pp}$ have $\ell$ bits, and proofs have $L$ bits.

A circuit $G$, the *decider*, calls each message good or bad. A fault is a compliant tuple with good inputs and a bad output. A good output may well have bad inputs. A trapdoor generator makes parameters with which an extractor tries to turn an accepted proof of a bad message into a fault.

We want a system, for each predicate, whose generator, prover and verifier do not grow with $G$. Question B of [the page on proof-carrying data from LWE](lwe-proof-carrying-data.md) asks whether such a system can have loss $\mathrm{poly}(\lambda,D)$, and Part B there shows that in general it cannot, if one-way functions exist. Here we ask for less. Messages lie in $`[w]\times\{0,\dots,D\}`$, for any $w\le 2^\lambda$ given in $\beta$, and the loss may be $\mathrm{poly}(\lambda,D,w)$.

## 2. Upper bounds: add up the paths

### Policies

A *somewhere-extractable batch argument* proves many statements with a proof about as long as one witness. Its setup can be secretly aimed at one statement, whose witness the trapdoor then extracts. We give it several *slots*, each aimed at a statement of its own, and use it to prove that every wire of the policy's circuit was computed correctly.

Call a wire *bad* if the proof says that it is 1, although it is 0 when exactly the inputs in $J$ are off. If $J$ is necessary, the output is bad. A bad gate has a bad input, so always stepping to the first bad input traces exactly one path from the output to an input in $J$.

No single setup shows us that path, since each opens only the wires that it was aimed at. But every candidate path has a setup of its own, and the attacker cannot tell these setups apart. So the probabilities of the $2^d$ candidates add up as though they were disjoint events in one experiment. Each brings a small error, which is why the tools pay $2^d$. The extractor only has to guess where the path ends.

**The scheme.** It builds on that of Theorem A.2 of Farber Brodsky, Choudhuri, Jain and Paneth. Let $f$ be a monotone circuit of fan-in 2 with $n$ inputs and depth $d$. The prover puts the bits on all wires in a Merkle tree. It then proves one statement for each wire: that an input's bit matches its witness, that a gate is satisfied, and that the output is 1.

The batch argument has $d+1$ ordered slots, where $d$ is fixed at setup. One slot is aimed at a uniform index in $[2^s]$, with $s=\lceil\log_2 n\rceil$, and the extractor reads that slot. Setup makes a key for every $s$. The verifier checks $s$, treats input statements above $n$ as empty, fixes the depth of the tree and the width of its cells, and hashes the list of gates.

**Theorem M (extraction for deep policies).** Take a Merkle tree and a perfectly complete somewhere-extractable batch argument whose reference string and proof have $\mathrm{poly}(\lambda)$ times the length of a witness, for each slot. Let $\mathrm{err}$ be the sum of the advantage in telling where a slot is aimed, the probability that its extraction fails, and the probability of a collision. Let $Q$ be the event that the proof is accepted and $J$ is necessary. Then

```math
\Pr[\text{extracted}]\ \ge\ \frac{\Pr[Q]}{2n}-2^d\,O(\mathrm{err}).
```

This is adaptive subset extraction with $\alpha=2n$, if the batch argument and the tree are $2^d$-secure. Subexponentially secure tools suffice when $d\le\lambda^\xi$ for a suitable constant $\xi$. A deeper policy needs a larger $\lambda$ as well as more slots, so the proof's length grows polynomially with $d$.

*Proof.* Let $P(u')$ be the probability that $Q$ occurs and the wire $u'$ is bad, when a slot is aimed at $u'$. For the output wire $u$, we have $P(u)\ge\Pr[Q]-\mathrm{err}$.

For a path $\pi$ down from $u$, aim a slot at each of its gates. One slot is left spare, and we let $\mathcal{E}$ be any event read from it. Let $`a_\pi(\mathcal{E})`$ be the probability that $Q$ and $\mathcal{E}$ occur, every wire of $\pi$ is bad, and each step goes to the first bad input. A satisfied bad gate has a bad input, and two openings of one wire agree unless they give a collision. So $`a_{\pi0}+a_{\pi1}=a_\pi\pm O(\mathrm{err})`$. Summing over the paths that end at an input,

```math
\sum_\pi a_\pi(\mathcal{E})=\Pr[Q,\ \mathcal{E},\ u\text{ is bad}]\pm 2^d\,O(\mathrm{err}).
```

We use this in both directions. With no event, it shows that $P(u)$ is at most $`\sum_\pi a_\pi`$, up to the error. Now group the paths by the input $x$ at which they end, aim the spare slot at $x$, and let $\mathcal{E}$ say that $x$ is bad. The identity shows that the paths ending at $x$ contribute at most $P(x)$, up to the error. Hence

```math
P(u)\le\sum_x P(x)+n\,2^d\,O(\mathrm{err}).
```

A bad input lies in $J$ and comes with its witness, and the real setup aims at each input with probability at least $1/2n$. ∎

Farber Brodsky, Choudhuri, Jain and Paneth turn such an argument into aggregate signatures. Take a stateless signature scheme with a deterministic verifier. The aggregate key is the root of a Merkle tree over the signers' keys. A valid witness for input $j$ consists of a key, an opening of the root at $j$ to that key, and a valid signature on the message under it. In a forgery, the honest signers who did not sign form a necessary set, so an extracted witness gives a collision or a forged signature. With Theorem M, the reduction to the signers' scheme loses only the factor $2n$ and a guess of the key.

### Merged proofs: guess the fault

The same sum over paths works for merged proofs. The extractor again guesses only where the path ends, which is now a *triple*: the output and the two inputs of the fault. Its guess goes into the parameters under homomorphic encryption. Each prover checks, under encryption, whether its own step matches the guess, and passes any match upward. The fault then rises to the top along whatever path the attacker chose.

We use messages that show their heights, which rise at every step up to $D$, as in Corollary 35 of [the page on fault extraction](fault-extracting-pcd.md). Steps that only copy a message are added, and a step with one input uses it twice. The reduction and the extractor use copying steps to raise the attacker's output, the *top*, to height $D$. The decider ignores heights, and may even be read from the attacker's output.

Let $Q$ be the event that the top is bad and its raised proof is accepted. Let $p=\Pr[Q]$ under the real generator, and let $\varphi$ be the probability, under the trapdoor generator, that $Q$ occurs and the extractor finds a fault. The number $w\ge2$ is a power of 2, and here it counts the messages of all heights together. We state the bounds for a known $w$. If the trapdoor generator guesses $\log_2 w$, at a further factor $\lambda$, one system serves every decider and every $w\le2^\lambda$.

As before, $\mathrm{err}$ sums the errors of the tools, here against circuits as large as the attacker and the decider together. We assume tools that can reach $`\mathrm{err}<2^{-(D+4\lambda)}`$, as subexponentially secure ones do, so that $`w^3\,2^D\,\mathrm{err}`$ is negligible for every $w\le2^\lambda$. If each tool has error at most $2^{-\lambda'^{\xi}}$ against circuits of size $2^{\lambda'^{\xi}}$, for a constant $\xi>0$, we run it at the security parameter $\lambda'=\lceil(2D+5\lambda)^{1/\xi}\rceil$. Then $\mathrm{err}$ sums $\mathrm{poly}(\lambda,D)$ errors, fewer than $2^{D+\lambda}$ for large $\lambda$, each of at most $2^{-(2D+5\lambda)}$ as long as the circuits in question have size at most $2^{2D+5\lambda}$.

**The scheme.** Take homomorphic encryption with a chain of keys, whose evaluation is correct on all strings (Definition 27 of the same page, which builds it from LWE). At each level the parameters encrypt a triple $\tau$, read without heights. The real generator encrypts a null value instead. A new predicate $\mathbb{C}^+$ attaches a ciphertext to each message, and requires it to be the homomorphic evaluation of this update:

> Among the step's own tuple and the plaintexts of its inputs, keep the first that is a compliant tuple of $\mathbb{C}$ with the triple $\tau$.

We prove $\mathbb{C}^+$ by Construction 37 there, which nests batch arguments whose proofs are barely longer than one witness. The only change is that the predicate reads the height, which fixes the ciphertext's level in the chain. The trapdoor generator draws $\tau$ at random, and the extractor decrypts the top's ciphertext.

**Theorem U1 (only the tools pay for depth).** Let all messages lie in $[w]$, and assume a rate-1 batch argument as in Definition 36 of [the page on fault extraction](fault-extracting-pcd.md). Let $\mathrm{err}$ include the IND-CPA advantage once for each of the $(D+1)\lvert\tau\rvert$ encrypted bits. Then proofs have $O(D)\cdot\mathrm{poly}(\lambda',\lvert\text{tuple}\rvert)$ bits, and

```math
p\le 2w^3\,(\varphi+2^{D+3}\,\mathrm{err}).
```

This gives the system that section 1 asks for, with loss $2\lambda w^3$, if LWE and the batch argument are $2^D$-secure and reach the error assumed above. For polynomial $w$, faults need only be polynomially hard to find.

*Proof.* For a path $\pi$ down from the top, aim the batch arguments along $\pi$, so that its tuples can be extracted in the clear. Let $\mathcal{E}$ be any event read from the top and the decryption keys. Let $`a_\pi(\mathcal{E})`$ be the probability that $Q$ and $\mathcal{E}$ occur, every extracted proof is accepted, and each step of $\pi$ goes to the first bad input. Let $`f_\pi(\mathcal{E})`$ be the probability that, in addition, the lowest tuple is a fault. Hiding and extraction give $`a_{\pi0}+a_{\pi1}+f_\pi=a_\pi\pm2\,\mathrm{err}`$, and $`a_\pi=f_\pi`$ at height 0. So

```math
\sum_\pi f_\pi(\mathcal{E})=\Pr[Q,\mathcal{E}]\pm2^{D+1}\,\mathrm{err}.\qquad(\ast)
```

First apply $(\ast)$ with null parameters and no event, so that the $`f_\pi`$ sum to about $p$. There are at most $w^3+w$ triples, counting sources. So with probability at least $`f_\pi/2w^3`$, the path $\pi$ ends in a fault whose triple equals an independent guess $\tau$. Now encrypt $\tau$ in the parameters, which costs $\mathrm{err}$ for each path.

The ciphertext at that fault now holds a compliant tuple with the triple $\tau$. So does every ciphertext above it on $\pi$, because evaluation is correct on all strings and the update discards anything else. Any such tuple is a fault. Let $\mathcal{E}$ say that the top's ciphertext holds a fault, and apply $(\ast)$ again to bound the sum by $\varphi$. ∎

### Merged proofs: walk in stages

To spare the tools as well, we follow the path for only a few levels at a time. At the end of each stage, a random filter picks out the message that the path has reached, and the next stage starts from whatever message the filter catches. Catching a different bad message is just as useful. The filter only has to miss the good ones.

**The scheme.** Each message now carries three encrypted *slots*, each under its own chain of keys. The parameters hold an encrypted *query* for each slot, which is null in the real system. A query $(h,\psi,\pi)$ has a height $h$, a path $\pi$ of $j$ steps, and a pairwise independent filter $\psi$ that hits each message with probability $1/2w$, or with probability 1 if $h=D$. The update fills the slot with a chain of tuples, its *record*:

- At height $h-j$, the record is the step's own tuple.
- From there up to $h$, a step adds its tuple to the record of the input that $\pi$ names.
- At height $h$, the record is kept only if $\psi$ hits the step's output, which becomes the record's *head*.
- Above $h$, a step adds its tuple to the first record among its inputs, if there is one.

A slot can also be aimed at a triple, as before. The update preserves four facts about the decrypted slots:

- (I0) Slots with equal queries have equal contents.
- (I1) A record is a chain of compliant tuples from the top, which ends at height $h-j$ or at a source, and whose head is hit. A message of height $h$ that is hit has a record.
- (I2) If two queries differ only in that one extends the other's path $\pi$, their records have the same head and the same tuples down to height $h-j$.
- (I3) If a record's lowest step has height $h-j$ and $\psi'$ hits its output, then a slot with the query $(h-j,\psi',\text{empty path})$ is filled. If a record has a tuple with the triple $\tau$, then a slot aimed at $\tau$ is filled.

This time we prove $\mathbb{C}^+$ with the system of Theorem 34 of [the page on fault extraction](fault-extracting-pcd.md). By Lemma 6 there, a small test that every step preserves holds on accepted outputs. The four facts are such tests. None involves $G$, so the system does not grow with $G$.

**Theorem U2 (walking in stages).** Let all messages lie in $[w]$. Split the depth into $B$ stages, $`t_0+\dots+t_{B-1}=D`$, and put $\delta=1/4w$ and $\rho=\sum_b\delta^{-b}2^{t_b}$. Take $\mathrm{err}$ against circuits as large as the attacker and $w$ copies of the decider. Then proofs have $\mathrm{poly}(\lambda',D,\lvert\mathbb{C}\rvert)$ bits, since a record holds up to $D+1$ tuples, and

```math
p\le\rho\,\varphi+\frac{\rho}{\delta}\,O(D\cdot\mathrm{err}).
```

To balance the stages, take $t_0=\lceil\sqrt{2D\log_2 4w}\rceil$ and $t_b=t_0-b\log_2 4w$ until the lengths reach $D$, shortening the last stage to fit. This gives $\log_2\rho\le\sqrt{2D\log_2 4w}+1+\log_2 D$. Another trapdoor generator gives

```math
p\le4w^3\,\delta^{1-B}\,\varphi+w^3\rho\,O(\mathrm{err}).
```

Both bounds hold for any $\mathrm{err}$, and $`\mathrm{err}<2^{-4\lambda}/\rho`$ makes their last terms negligible. So for $D$ polynomial in $\lambda$, the tools can run at $\lambda'=\lceil(\log_2\rho+5\lambda)^{1/\xi}\rceil$, with $\rho$ taken at the largest $w$ served. For example, at depth 1,000 with $2^{20}$ messages, $\rho$ is below $2^{221}$ and the factor $\rho D/\delta$ in the first bound is below $2^{253}$, where guessing a path loses $2^{1000}$.

With $B=1$ no filter is used, and the second bound gives the losses of Theorem U1 up to constant factors. This needs only the index batch argument of Theorem 34 in place of a rate-1 one, but the proofs grow with $\lvert\mathbb{C}\rvert$ rather than with one tuple.

*Proof.* Let stage $b$ start at height $h_b$. Aim slot 2 at that height with a random filter, and let $p_b$ be the probability that $Q$ occurs and its head is bad. Then $p_0=p$.

Follow the first bad input down from the head. Slots 1 and 3 take turns: one holds the path so far while the other is aimed one step further, and they agree by (I0) and (I2). A slot can be re-aimed whenever the event in question does not use its secret keys. This gives $(\ast)$ within the stage, with error $2^{t_b}O(\mathrm{err})$, for events $\mathcal{E}$ read from slot 2. Let $F_b$ be the sum of the $`f_\pi`$ over the paths that end in a fault within the stage, counting height 0 in the last stage.

The remaining paths, of total probability $p_b-F_b$, reach a bad message at height $`h_{b+1}`$. By pairwise independence, a fresh filter $\psi'$ hits that message and no good message with probability at least $\delta$. Aim slot 2 at height $`h_{b+1}`$ with $\psi'$. By (I3) it then has a head, which is bad, and this is our event $\mathcal{E}$. So

```math
\delta\,(p_b-F_b)\le p_{b+1}+2^{t_b}\,O(\mathrm{err}).
```

The trapdoor generator picks stage $b$ with probability $\delta^{-b}2^{t_b}/\rho$, and guesses a whole path within it. If $\varphi_b$ is its success given $b$, then $F_b\le2^{t_b}(\varphi_b+O(D\cdot\mathrm{err}))$, which gives the first bound. If it guesses a triple instead, then $F_b\le2w^3(\varphi+2^{t_b}O(\mathrm{err}))$ as in Theorem U1, which gives the second. ∎

These theorems save on exponential hardness, and do not reach a new depth at polynomial hardness. For $w=\lambda^{\Theta(1)}$, the loss $\rho$ is polynomial only when $D=O(\log\lambda)$.

### Quantum attackers

Theorems M, U1 and U2 hold with the same bounds against quantum attackers, if every assumption and error term is taken against quantum circuits. The attacker's input and output are classical, and it may hold an advice state that depends only on $\lambda$.

*Proof.* Every probability that we compare is that of an event which a classical circuit reads from the attacker's output and the secrets drawn. Neighboring experiments differ in one key or one encrypted string, and the other steps hand one string to the game of a tool. So each step runs the attacker once, on one copy of its advice. The results that we use from [the page on fault extraction](fault-extracting-pcd.md) hold against quantum attackers by its Proposition 51. ∎

## 3. The class of reductions

A black-box proof of security consists of a game, which is assumed to be hard, and a reduction that wins the game by calling an attacker. Our lower bounds cover the following class.

**The game** is a search game or a bit-guessing game, with threshold 0 or $1/2$. Its hardness is *two-sided*: for every circuit of size $S$,

```math
\bigl\lvert\Pr[\text{win}]-\text{threshold}\bigr\rvert\le\mathrm{adv}(S).
```

The challenger computes its messages efficiently. It is independent of what the attacker holds, although the reduction may tell it $(\beta,G)$ or $f$. The game may be tuned to $w$, or to a promised size of the attacker.

**The attacker** is any randomized map from parameters to outputs. It is called at the same $\lambda$ as the game, with fresh randomness that the reduction does not see. The reduction must work with it even if it is larger than promised.

**The reduction** calls the attacker $q$ times, and has size $S$ together with the challenger. It *proves* a bound on extraction with loss $\rho_c$ if it beats the threshold by $1/\rho_c$ with every attacker that succeeds with probability at least $1/2$ and violates the bound. Sections 4 and 5 make this precise. Thus $\rho_c$ is the loss on the tools.

The proofs of Theorems M, U1 and U2 lie in this class with $q=1$. Each of their hybrid steps is used in a direction known in advance, so a reduction can pick one step at random. Here we take the security of each tool as the game, and do not look inside its own proof.

### Why negative weights defeat it

An efficient attacker is no help against a hard game, since the reduction could run it unaided. Neither is a random mixture of efficient attackers. The same is nearly true of a *signed* mixture, whose weights sum to 1 but may be negative.

Call the sum of the absolute weights the *norm*, $\kappa$. A run with $q$ calls expands into a signed mixture of efficient runs, of norm $\kappa^q$. Each of these lies within $\mathrm{adv}$ of the threshold, on either side, so the whole lies within $`\kappa^q\,\mathrm{adv}`$. Our attacker will be a true algorithm, with unlimited computation, whose answers are very close to those of such a mixture.

For a graph of width $W$, our mixture has norm at most $\kappa=1+6/W^{1/2}$. So $\kappa^q\le\exp(6)$ for up to $W^{1/2}$ calls. A reduction that gains less than $`2\kappa^q\,\mathrm{adv}`$ does hardly better than a circuit with no attacker at all. We call its guarantee *trivial*.

**Thinning** removes the limit on calls, for a reduction that runs in strictly bounded time without knowing how often the attacker succeeds. Say that a reduction *serves every success probability* if, for some constant $c$ and within one strict bound on its time, it gains $\varepsilon^c/\rho_c$ from every violating attacker that succeeds with probability $\varepsilon$. For policies, such an attacker misses the bound on extraction by $\varepsilon/2\alpha$. For merged proofs, the required probability of finding a fault also carries the factor $\varepsilon^c$.

Let our attacker answer with probability $`\varepsilon=\min(1/2,\,W^{1/2}/q)`$, and refuse otherwise. One call now has norm at most $1+\varepsilon(\kappa-1)$, so $\exp(6)$ replaces $\kappa^q$ for every $q$. In the error terms and conditions of the theorems below, $\varepsilon q$ replaces $q$. The lower bounds on the losses weaken by the factor $\varepsilon^{-c}$. A reduction that runs in expected time escapes this, since it can keep calling until it gets an answer.

### Two ways out of the class

Given the tools of section 2, both two-sided hardness and some limit on calls are necessary. If either is dropped, the conclusion itself can be dressed up as the assumption. For policies, adaptive subset extraction is already a one-sided game: extraction must not succeed too rarely, but nothing stops it from succeeding more often. Repeating that game turns it into a search game.

**Proposition (many calls).** Take the scheme of Theorem M with a $2^d$-secure batch argument and tree. There is a search game that efficient players win with probability at most $\exp(-\lambda/2)$, and from which a reduction with $q=16\lambda\alpha^2$ calls proves adaptive subset extraction with $\alpha=2n$ and constant $\rho_c$.

*Proof.* Play $q$ rounds, each with a fresh $\mathsf{crs}$. A round scores $1/\alpha$ if the proof is accepted and the set is necessary, minus 1 if a witness is extracted. The player wins if the total reaches $q/4\alpha$. For an efficient player, Theorem M bounds the mean of each round given the past by $`2^d\,O(\mathrm{err})`$, which is negligible. A score lies in an interval of length $1+1/\alpha\le3/2$. So the Azuma–Hoeffding inequality bounds the probability of winning by $\exp(-(8/9-o(1))\lambda)$, which is below $\exp(-\lambda/2)$ for large $\lambda$. The reduction simply forwards each round to the attacker. One that violates the bound scores at least $1/2\alpha$ per round on average, and so by the same inequality almost always wins. ∎

So the lower bounds do not rule out falsifiable assumptions as such.

## 4. The ladder, and the lower bound for policies

Both lower bounds use one graph, the *ladder*. It has $D'$ rows above a final row of sources, and each row has $W=2^v$ vertices called *necks*. Under each neck hangs a binary tree of depth $v$, whose leaves are all the necks of the next row. So from any neck, $v$ steps reach any neck of the row below. One neck of the top row is the *root*.

The rows come in $m$ blocks of $k+2$. We take $v\ge12$ even, and use these symbols from now on.

| Symbol | Value | Meaning |
|-|-|-|
| $D'$ | $m(k+2)$, required to be below $W^{1/4}$ | Rows |
| $D$ | $vD'$ | Depth |
| $M$ | at most $W^{9/4}$ | Vertices |
| $y$ | $W^{-1/4}$ | The small quantity in every error |
| $\kappa$ | $1+6y^2$ | Bound on the norm of the signed mixture |
| $e$ | $40y^{k+1}$ | Bound on the negative probability that shows in an answer |
| $\mathrm{leak}$ | $3(4y^2)^m+2Me$ | Bound on the probability that an answer reveals a fault |

The square root in the lower bound can already be seen here. The leak is exponentially small in the smaller of $m$ and $k$, while the depth is proportional to their product.

A message is a vertex together with a pair $(a,b)$, where $a\in[W^{11}]$ and $b$ is a bit. A random table $K$ decides which messages are bad: those with $K[\text{vertex},a]\oplus b=1$. A tuple consists of messages at a vertex and at its two children, or of one message at a source. Each level has at most $w=W^{13}$ messages.

A *coloring* $`z\in\{0,1\}^M`$ says which vertices are to be bad. To realize it, draw $a$ at random at every vertex and put $b=K[\text{vertex},a]\oplus z[\text{vertex}]$. We call the resulting list $x$ of messages a *transcript*. For a uniform $K$ it is uniform, whatever the coloring. Its colors can be read only from the right cells of a large table, which the prover never receives.

### The policy

The policy $f$ says that the root can be derived. It has an input for each tuple $t$, and a gate for each message $\mu$:

```math
\mathsf{g}_\mu=\bigvee_{t\text{ with output }\mu}\bigl(t\wedge\mathsf{g}_{\text{left input of }t}\wedge\mathsf{g}_{\text{right input of }t}\bigr).
```

Here the root has a single message, which is bad, and $f$ is its gate. The circuit has size at most $W^{36}$, depth $2D$ in AND gates, and depth about $22vD$ at fan-in 2. The faults under $K$ form a necessary set, since no bad message can be derived without one.

A witness for $t$ is a preimage of a value $`\mathrm{im}_t`$ under a one-way function on $\lambda$ bits, which is unkeyed or keyed by the attacker. The statement lists these values, and its time bound allows for reading them. An attacker *violates* the loss $\alpha$ if

```math
\frac1\alpha\Pr[\text{the proof is accepted and }J\text{ is necessary}]-\Pr[\text{extracted}]\ \ge\ \frac1{2\alpha}.
```

**Theorem F1 (policies).** Take any complete scheme for $f$, for either witness relation in Definition 5.1 of Farber Brodsky, Choudhuri, Jain and Paneth, whose proofs have $L$ bits with

```math
6k^2\,(L+50v+kv+2)\le W^{1/4}.
```

Its $\mathsf{crs}$ may have any length, and its extractor may also be given the statement and $J$. There is an attacker, with unlimited computation, that always outputs an accepted proof and a necessary set, and for which

```math
\Pr[\text{extracted}]\le\mathrm{leak}+\kappa\,W^{36}\,\mathrm{ow}\bigl(\mathrm{poly}(W,\lambda,\lvert\mathsf{crs}\rvert)\bigr).
```

With this attacker, every reduction in the class with $qe\le1/2$, whatever its advice, has advantage at most

```math
\kappa^q\,\mathrm{adv}(S')+6qe,\qquad S'=S+q\cdot\mathrm{poly}(W,\lambda,\lvert\mathsf{crs}\rvert).
```

In a succinct scheme $L$ does not depend on the policy, so we can choose $W$ afterward to meet the condition. The theorem concerns proofs of adaptive subset extraction, and says nothing about a proof that aggregate signatures are unforgeable by another route.

## 5. The lower bound for merged proofs

For merged proofs the decider is fixed before the parameters, so the reduction may study the table $K$ and hide what it likes about it in $\mathsf{pp}$. What stops it is that $\mathsf{pp}$ is short.

The predicate is simple: a tuple of the ladder is compliant if its local data is a signature on it. The signature scheme is existentially unforgeable and has a deterministic signer with key $\mathsf{sk}$. The index $\beta$ holds the public key and $v,m,k$. The decider $G$ reads the table $K$. Let $\mathsf{Sigs}$ be the list of signatures on all tuples that are not faults. Given only this list, finding a fault means forging a signature.

The reduction receives $(\beta,G,\mathsf{Sigs})$. For every such triple and every successful attacker, it must either beat its game by $1/\rho_c$ or, with probability at least $1/\rho_f$, output a *new signature*: one on a text outside $\mathsf{Sigs}$. Thus $\rho_f$ is the loss on extraction. The reduction's advice must not depend on $\beta$.

**Theorem F2 (merged proofs).** Take any system for this predicate that is complete on honest proofs, even one in which a single prover sees the whole history. Let its parameters have $\ell$ bits and its proofs $L$ bits, with

```math
6k^2\,(\ell+L+50v+kv+2)\le W^{1/4}.
```

Take a reduction in the class with $qe\le1/8$, and put $S'=S+q\cdot\mathrm{poly}(w,\lambda)$. For at least half of all pairs $(\mathsf{sk},K)$, there is an attacker with unlimited computation that always proves a bad message under honest parameters, and with which the reduction has

```math
\Pr[\text{new signature}]\le4\kappa^q\bigl(\mathrm{euf}(S')+q\cdot\mathrm{leak}\bigr),\qquad\text{advantage}\le\kappa^q\,\mathrm{adv}(S')+24qe.
```

### The rates

Section 8 proves Theorems F1 and F2. To turn them into bounds on the losses, we fix $v$ and a depth $D$, and choose a ladder of depth at most $D$. Its messages lie in $`[w]\times\{0,\dots,D\}`$ with $w=W^{13}$, so that $\log_2w=13v$. Losses are at least 1.

**Corollary (the rates).** In parts (i) and (ii), take a reduction with $q\le W^{1/2}$ calls whose guarantee is not trivial. Suppose that the ladder named there meets the condition of Theorem F2 on $\ell$ and $L$, and has $\mathrm{euf}(S')\le q\cdot\mathrm{leak}$.

- (i) Let $k\ge1$ be the largest integer with $v(k+1)(k+2)\le D$, and let $m=k+1$. Then $\max(\rho_f,\rho_c)\ge2^{\sqrt{Dv}/4-3v}/q$.
- (ii) Let $g\ge1$ be an integer and $D\ge250g^2\log_2 w$. Let $m=39g+6$, and let $k$ be the largest integer with $vm(k+2)\le D$. If $\rho_f\le w^g$, then $\rho_c\ge2^{D/(160g+30)}/w$.
- (iii) Let one-way functions exist, let the game be hard for circuits of polynomial size, and let $D=\omega(\log\lambda)$. Let $D$, $\ell$ and $L$ be at most $\lambda^{a}$ for a constant $a\ge1$, whatever $w$ is, and let $\lambda^{8a}\le W\le\mathrm{poly}(\lambda)$. Then the two losses are not both polynomial for any efficient reduction with $q\le W^{1/2}$ calls, nor for one with any polynomial number of calls that serves every success probability. The first kind includes any reduction with $q=\mathrm{poly}(\lambda,D)$, if $w$ is chosen after the reduction.

The same holds for Theorem F1, with $\alpha$ in place of $\rho_f$, with $\ell=0$, and with the hypothesis $`\kappa W^{36}\,\mathrm{ow}\le\mathrm{leak}`$ in place of the one on $\mathrm{euf}$.

*Proof.* We first state what the theorems give for one ladder with $k\ge9$ and $m\le k+1$. The condition on lengths gives $W^{1/4}\ge6\cdot81\cdot59v>2^{18}$, so $v>72$, and it gives $`D'\le6k^2<W^{1/4}`$. Since $q\le y^{-2}$, we have $\kappa^q\le\exp(6)$ and $qe\le40y^{k-1}\le1/8$. So Theorem F2 applies. Its attacker always succeeds, so the reduction must gain $1/\rho_c$ or output a new signature with probability $1/\rho_f$:

```math
\frac1{\rho_c}\le\kappa^q\,\mathrm{adv}(S')+24qe\qquad\text{or}\qquad\frac1{\rho_f}\le4\exp(6)\bigl(\mathrm{euf}(S')+q\cdot\mathrm{leak}\bigr).\qquad(\dagger)
```

If the guarantee is not trivial, then $`\kappa^q\,\mathrm{adv}(S')\le1/2\rho_c`$. With the hypothesis on $\mathrm{euf}$, and $`8\exp(6)<3228`$, this gives

```math
\rho_c\ge\frac1{48qe}\qquad\text{or}\qquad\rho_f\ge\frac1{3228\,q\cdot\mathrm{leak}}.\qquad(\ddagger)
```

Also $M\le y^{-9}$, so that $2Me\le80y^{k-8}$.

(i) The choice of $k$ gives $v(k+3)^2>D$. If $k\le8$, then $`\sqrt{Dv}<11v`$ and the bound is below 1. Let $k\ge9$. Since $4y\le1/2$, we have $3(4y^2)^{k+1}\le y^{k-8}$, so $\mathrm{leak}\le81y^{k-8}$, and $e\le y^{k-8}$. As $`3228\cdot81<2^{18}`$, both cases of $(\ddagger)$ give a loss of at least $2^{v(k-8)/4-18}/q$. The exponent exceeds $\sqrt{Dv}/4-11v/4-18$, and $`18<v/4`$.

(ii) The choice of $k$ gives $k+3>D/(vm)\ge3250g^2/(45g)>72g$, so $k\ge72g-2\ge52g+16>m$. Since $4\le W^{1/6}$, we have $(4y^2)^m\le W^{-m/3}=W^{-13g-2}$, and $y^{k-8}\le W^{-13g-2}$ as well. So $`\mathrm{leak}\le83\,W^{-13g-2}`$, and $`3228\,q\cdot\mathrm{leak}\le2^{19}W^{-13g-3/2}<w^{-g}`$. The second case of $(\ddagger)$ would give $\rho_f>w^g$, so the first holds. It gives $\rho_c\ge y^{-(k+1)}/(1920q)\ge2^{v(k+1)/4-v/2-11}$. Here $v(k+1)/4>D/4m-v/2$ and $4m=156g+24$, so the exponent exceeds $D/(160g+30)-13v$.

(iii) One-way functions give an existentially unforgeable signature scheme ([Rompel](https://doi.org/10.1145/100216.100269)), and a pseudorandom function makes its signer deterministic. Let $k=\lfloor\min(\sqrt{D/v}-2,\ \log_2\lambda)\rfloor$ and $m=k+1$, so that the depth is at most $D$. Since $v=O(\log\lambda)$, this $k$ grows without bound. The left side of the condition on lengths is $O(\lambda^a\log^2\lambda)$, while $W^{1/4}\ge\lambda^{2a}$, so the condition holds for large $\lambda$. As in (i), $qe$ and $q\cdot\mathrm{leak}$ are at most $81y^{k-10}$, which is negligible. The size $S'$ is polynomial, so $\mathrm{adv}(S')$ and $\mathrm{euf}(S')$ are negligible. Then both right sides of $(\dagger)$ are negligible, and one of the losses is not polynomial. For the second kind of reduction, thin the attacker. The right sides keep these bounds, with $\varepsilon q\le W^{1/2}$ for $q$, and the left sides are multiplied by $\varepsilon^c$, which is the inverse of a polynomial. The ladder does not depend on the reduction, so one ladder serves them all.

For policies, the attacker of Theorem F1 always outputs an accepted proof and a necessary set. If it violates $\alpha$, then $`1/\rho_c\le\kappa^q\,\mathrm{adv}(S')+6qe`$. If it does not, then $`1/2\alpha<\mathrm{leak}+\kappa W^{36}\,\mathrm{ow}`$. These take the place of $(\dagger)$, and under the hypotheses of (i) and (ii) they imply $(\ddagger)$ with $\alpha$ for $\rho_f$. ∎

In terms of $w$, the leading exponent of part (i) is $\sqrt{D\log_2w}/(4\sqrt{13})$, or about $0.07\sqrt{D\log_2 w}$. The bound is vacuous for $D\le144v$, which is about $11\log_2 w$. At the other end, $`k^2<D/v`$, so the condition on lengths holds as long as $6(D/v)(\ell+L+50v+\sqrt{Dv}+2)\le W^{1/4}=w^{1/52}$. At larger depths, the largest ladder with $m=k+1$ that meets the condition for the given $\ell$ and $L$ still gives $2^{v(k-8)/4-18}/q$, which no longer grows with $D$.

Let $\ell$, $L$ and $D$ be below $w^{1/200}$, and let $D\ge16\log_2w$. Then both ladders meet the condition on lengths, since $k\le D/v$ and $`24\,w^{3/200}<w^{1/52}v^2`$. In this range Theorem U2 matches both rates for merged proofs, up to the constant in the exponent. Section 2 counts the messages of all heights together, so let $w'$ be the least power of 2 above $w(D+1)$, which has $4w'\le w^{1.01}$. For (i), $\sqrt{Dv}/4>3.6v$, so the lower bound is $2^{\Omega(\sqrt{D\log_2w})}$ even at $q=W^{1/2}$, and balanced stages lose $2^{O(\sqrt{D\log_2w})}$. For (ii) with $g\ge4$, take the second bound of Theorem U2 with $B=\lfloor g/1.01\rfloor-2\ge g/4$ nearly equal stages. It loses at most $(4w')^{B+2}\le w^g$ on extraction and $w^{O(g)}2^{\lceil D/B\rceil}=2^{O(D/g)}$ on the tools. The system of Theorem U2 has parameters and proofs of $\mathrm{poly}(\lambda,D)$ bits for this predicate, so it meets the bound on $\ell$ and $L$ itself once $\lambda$ and $D$ are below a smaller power of $w$.

For the policy $f$ the two sides do not meet: Theorem M walks in a single stage, and its tools pay $2^d$, where the depth $d$ at fan-in 2 is about $22vD$.

## 6. A trail that ends nowhere

We want a random coloring of the ladder in which the root is bad and yet no vertex is ever seen to be a fault. No probability distribution can do this. Every coloring with a bad root has a fault, so one of the $M$ vertices is a fault with probability at least $1/M$. With negative weights we can do far better, in a way that still looks like a distribution to anyone who sees only a few vertices.

Let one random walk start at the root and run down the ladder, making bad every vertex that it meets. Add $N-1$ decoy walks that start at random necks, and let all of them stop after $k+2$ rows. Each ends in a fault. An observer of a few vertices will almost always miss the walks in some row, and below that row cannot tell the root's walk from a decoy. Near the bottom, the observer simply sees $N$ random walks, with probabilities that are nearly polynomials of low degree in $N$.

Now extrapolate to $N=0$. At the top there is still a walk from the root. At the bottom there are no walks at all, and so no faults.

The smallest case is linear extrapolation. Give weight $64/63$ to one walk, and weight $-1/63$ to 64 walks. The weights sum to 1, and the root is always bad. But the weighted number of walks that reach the bottom is $64/63-64/63=0$.

One flaw remains. Near the top the observer sees "minus one decoy", which is a negative probability. We cover it by mixing in a coloring with many decoys, at a small positive weight. Its walks must not stop, so they all run into one neck, and the construction starts again from there. Only after $m$ such blocks does a walk reach a source, and by then its weight is exponentially small in $m$.

### The measure

Put $R_0=W^{1/2}$ and $\eta=4/R_0=4y^2$. We extrapolate from the counts $N_0=1$ and $N_i=R_0i^2$ for $1\le i\le k$. Let $c_0,\dots,c_k$ be their Lagrange weights at 0, so that $`\sum_jc_j\,\mathsf{p}(N_j)=\mathsf{p}(0)`$ for every polynomial $\mathsf{p}$ of degree at most $k$. For $i\ge1$,

```math
c_i=(-1)^i\,\frac{2\,k!^2}{(k+i)!\,(k-i)!\,(R_0i^2-1)},
```

and so $\sum_j\lvert c_j\rvert\le\kappa$.

A *step* $(i,u,u')$ makes bad the $v$ vertices of the tree under neck $u$ of row $i$ that lie on the way to the neck $u'$. Number the rows of a block from 0 to $k+1$. A *walk* through the block has necks $`u_0,\dots,u_{k+1}`$ and an exit $`u_{k+2}`$. In a *free* walk all of these are uniform and independent. A walk *led* from the neck $T$ has $u_0=T$ instead. A block is colored in one of two ways:

- $`\mathsf{Dead}_N(T)`$ has one led walk and $N-1$ free ones, and everything below the block is good.
- $\mathsf{Live}(T)$ has one led walk and $R_0$ free ones, which all share one uniform exit $T'$.

Let $`\nu_{m+1}(T)`$ make the source $T$ bad, and for block $i$ put

```math
\nu_i(T)=(1-\eta)\sum_jc_j\,\mathsf{Dead}_{N_j}(T)+\eta\;\mathsf{Live}(T)\;\nu_{i+1}(T').
```

Our signed measure is $\nu=\nu_1(\text{root})$. It has total mass 1 and norm at most $\kappa$, and its positive and negative terms can each be sampled efficiently. In every term, faults occur only in the last row of a dead block, or at the one bad source.

**Lemma N (a few vertices see no fault).** Fix any $s$ vertices, with $`2.1\,sk^2\le W^{1/4}`$, and put $e_1=13y^{k+1}$. The marginal of $\nu$ on these vertices has negative mass at most $e_1$. If they include a given vertex and its children, the patterns with a fault at that vertex have absolute mass at most $e_1$, plus $\eta^m/W$ if it is a source.

*Proof.* We show the observer a little more. The *trace* of a term on a set of necks lists all steps that start from them, and marks any bad source among them. The color of a vertex is determined by the steps from the neck above it, so it suffices to consider traces on a set $I$ of $s$ necks. Signed measures on traces form a commutative algebra, in which the product takes the union of independent traces. Its unit $\mathbf{1}$ is the empty trace, and we use the $\ell_1$ norm. Put $\gamma=s(R_0k^2+1)/W\le y/2$, which bounds the probability that some uniform walk of a term meets $I$.

*Extrapolation.* In one block, let $\mathsf{Led}$ and $\mathsf{Free}$ be the distributions of the traces of a led and a free walk, so that $`\mathsf{Dead}_N=\mathsf{Led}\cdot\mathsf{Free}^{N-1}`$. A free walk rarely meets $I$: we have $\mathsf{Free}=\theta\mathbf{1}+\mathsf{Hit}$ with $\mathsf{Hit}\ge0$ and $\lVert\mathsf{Hit}\rVert\le s/W$. Expand $\mathsf{Free}^N=\sum_l\binom Nl(\mathsf{Free}-\mathbf{1})^l$. The Lagrange weights keep the term $l=0$ and cancel those with $1\le l\le k$. So, up to $4y^{k+1}$ in norm, $`\sum_jc_j\,\mathsf{Dead}_{N_j}`$ equals

```math
Z=\mathsf{Led}\cdot\mathsf{Free}^{-1}=\sum_l(-1)^l\,\theta^{-1-l}\,\mathsf{Led}\cdot\mathsf{Hit}^l.
```

Compare this, term by term, with the true distribution

```math
\Gamma=\mathsf{Led}\cdot\mathsf{Free}^{R_0}=\sum_l\binom{R_0}{l}\,\theta^{R_0-l}\,\mathsf{Led}\cdot\mathsf{Hit}^l.
```

We have $\theta^{R_0+1}\ge1/2$, and $\binom{R_0}{l}\ge R_0$ for $`0<l<R_0`$. So the negative part of $Z$ satisfies $`Z^-\le(2/R_0)\,\Gamma`$, and $`\lvert Z\rvert\le2\,\Gamma`$, apart from the terms with $l\ge R_0$. Those have mass at most $4\gamma^{k+1}$.

*The trail fades.* Let $`\mathsf{er}_j`$ erase row $j\ge1$ from a trace. This is a homomorphism, and it makes the part of a walk above row $j$ independent of the part below. Below row $j$ a led walk is free, so it cancels:

```math
\mathsf{er}_jZ=\mathsf{Led}_{<j}\,\mathsf{Free}_{>j}\,(\mathsf{Free}_{<j}\,\mathsf{Free}_{>j})^{-1}
```

has nothing in row $j$ or below. With $`\Delta_j=\mathrm{Id}-\mathsf{er}_j`$, write

```math
\mathrm{Id}=\sum_{j=1}^{k+1}\Delta_1\cdots\Delta_{j-1}\,\mathsf{er}_j+\Delta_1\cdots\Delta_{k+1}.
```

Applied to $Z$, only the last term can leave anything in row $k+1$. It kills every trace that misses one of the rows $1,\dots,k+1$, and $\Gamma$ meets them all with probability at most $\gamma^{k+1}$. Call a trace *shallow* if it has nothing in row $k+1$ or anywhere below. Then $Z$ has absolute mass at most $6y^{k+1}$ on the other traces. A fault in a dead block shows a step in row $k+1$, and block $i$ has weight $\eta^{i-1}$, so this bounds the faults. A source is reached only through $m$ live blocks, and is then uniform.

*The live block covers the negative part.* A shallow trace shows no exit, and $T'$ is independent of all the block's necks. So on shallow traces, $`\mathsf{Live}\cdot\nu_{i+1}`$ equals $\Gamma$ times the mass of the empty trace below the block, which is at least $1-\kappa\gamma\ge1/2$. Since $\eta/2=2/R_0$, this pays for $Z^-$. On the other traces, $Z$ is tiny and the live term is no more negative than $`\nu_{i+1}`$. The negative masses therefore satisfy $`\mathrm{neg}_i\le11y^{k+1}+\eta\cdot\mathrm{neg}_{i+1}`$, and so are at most $e_1$. ∎

## 7. A short proof sees only a few vertices

Lemma N fools an observer of a few vertices, but a proof can depend on the whole transcript. The table closes this gap. The colors are split between two parties: the prover holds the pairs $(a,b)$, and the extractor holds $K$. All that passes between them is $\ell$ bits of parameters one way and $L$ bits of proof the other. As in the lifting theorems of communication complexity, so short an exchange does little more than look up the colors of a few vertices.

**Lemma J (short outputs).** Let $\mathsf{pp}=\mathsf{Gen}(K)$ be any function of the table, of at most $\ell$ bits. Let the output $`o=\mathsf{out}_{\mathsf{pp}}(x)`$ be any function of $\mathsf{pp}$ and the transcript, of at most $L+50v$ bits, with $\ell$ and $L$ as in Theorem F2. Define a signed measure on outputs by

```math
\Pi_K(o)=\sum_z\nu(z)\Pr[o\mid K,z].
```

- (a) The negative mass of $\Pi_K$ is at most $e=40y^{k+1}$ on average over $K$. Since $\mathsf{Gen}$ is arbitrary, this holds even for the worst $\mathsf{pp}$ for each $K$.
- (b) Suppose that $o$ includes the messages at a fixed vertex and its children. Then the signed mass of any test on $(K,o)$ that implies a fault there, averaged over $K$, is at most $e$ in absolute value, plus $3\eta^m/W$ if the vertex is a source.

When we apply the lemma, the signing key and all other randomness are fixed, and the output is a proof together with a few messages.

*Proof.* In both parts, the mass in question is that of a union of rectangles $X\times Y$, one for each $(\mathsf{pp},o)$. Here $X$ is the set of transcripts with output $o$, and $Y$ is a set of tables with $\mathsf{Gen}(K)=\mathsf{pp}$: those for which $`\Pi_K(o)<0`$, or for which the test holds. Put $U=W^{11}$ and $s_A=\ell+L+50v+kv+2$, and let $s_B$ be an even number in $(5s_A,6s_A]$.

*Split the transcripts.* While what remains of $X$ has density at least $2^{-s_A}$, take a maximal set $I$ of vertices on which some value has relative probability above $(2U)^{-\lvert I\rvert/2}$, and remove the transcripts with that value as one *part*. If there is no such set, all that remains is one part, with $I$ empty. Then $`\lvert I\rvert<2s_A/\log_2 2U`$. Within a part, by maximality, each value on a set $V$ outside $I$ has probability at most $(2U)^{-\lvert V\rvert/2}$. No two parts have the same $I$ and value, so there are at most $2^{4s_A+1}$ of them.

*Split the tables.* For a given part, the table determines the pattern $\zeta$ of colors on $I$. Split $Y$ into sets $Y_\zeta$ accordingly. Given any $z$, both $x$ and $K$ are uniform. So the leftover transcripts have total probability at most $2^{-kv}$, and so do the sets $Y_\zeta$ of density below $2^{-s_B}$. We set both aside.

*Expand in characters.* Write $\chi_V$ for the parity, as a sign, of the bits in a set $V$ of vertices. For each remaining piece,

```math
\Pr[\text{part}\times Y_\zeta\mid z]=\Pr[\text{part}]\cdot\Pr[Y\mid\zeta]\cdot[z_I=\zeta]\cdot\Bigl(1+\sum_Vh_V\,\chi_V(z)\Bigr).
```

The sum is over nonempty sets $V$ outside $I$, and $h_V$ is the mean of $\chi_V(b\oplus K[a])$ over a transcript in the part and an independent table in $Y_\zeta$.

*The coefficients are small.* Take any set of tables of density at least $2^{-s_B}$. For a choice $a_V$ of one cell at each vertex of $V$, let $\mathrm{bias}(a_V)$ be the mean over that set of the parity $`\chi_{a_V}(K)`$ of those cells. The polynomial $`F=\sum\mathrm{bias}(a_V)\,\chi_{a_V}`$ is linear in the cells of each vertex. So the inequalities of Khintchine and Minkowski give $\lVert F\rVert_r\le r^{\lvert V\rvert/2}\lVert F\rVert_2$, and Hölder's gives $\lVert F\rVert_2^2\le2^{s_B/r}\lVert F\rVert_r$. At $r=s_B$,

```math
\sum_{a_V}\mathrm{bias}(a_V)^2\le4s_B^{\lvert V\rvert}.
```

Within a part, $\Pr[a_V]\le(2/U)^{\lvert V\rvert/2}$. By Cauchy–Schwarz, $\lvert h_V\rvert\le\sigma^{\lvert V\rvert}$ for $\sigma=2s_B^{1/2}(2/U)^{1/4}$, and our sizes give $\sigma M\le y$.

*Apply Lemma N.* The terms of degree above $k$ add at most $y^{k+1}$ at each $z$. The rest of the bracket is an average of functions with values in $[0,2]$, each depending on one set $V$ of at most $k$ vertices. The weights $\sigma^{\lvert V\rvert}$ of this average do not depend on $\zeta$. So Lemma N, on $I\cup V$ with $s=s_A$, bounds the sum over all $\zeta$ at once, by $2e_1\max_\zeta\Pr[Y\mid\zeta]$. In part (b), the output fixes the three messages, so their vertices lie in $I$ and every $\zeta$ shows the fault.

*Sum over the rectangles.* Let $`\mathrm{bias}_{\mathsf{pp}}`$ be the bias over all tables with $\mathsf{Gen}(K)=\mathsf{pp}$. Then $`\max_\zeta\Pr[Y\mid\zeta]\le\Pr[\mathsf{pp}]\sum_V\lvert\mathrm{bias}_{\mathsf{pp}}(a_V)\rvert`$, where $V$ now ranges over all sets. By the bound on biases, this sum has mean at most $(1+\sigma)^M\le1.2$ over a uniform transcript. In total we get $`1.2\,(2e_1+\kappa y^{k+1})+2\kappa\,2^{-kv}\le e`$, and the further term at a source. ∎

## 8. Proofs of the lower bounds

Both proofs have the same plan. For each coloring $z$ there is an efficient algorithm $H_z$ that draws a transcript and proves it honestly. The signed mixture $\sum_z\nu(z)H_z$ shows almost no faults and is of no help in a game, but it cannot be run. By Lemma J, almost none of its negative weight survives into its output. So the real attacker computes the signed distribution of that output by brute force, and samples from its positive part.

*Proof of Theorem F1.* Given $\mathsf{crs}$, the algorithm $H_z$ draws the table $K$, a preimage $r_t$ with its image $`\mathrm{im}_t`$ for every tuple, and a transcript $x$ for $z$. It runs the prover with the preimages of the tuples in $x$ only, and truncates the proof to $L$ bits. It outputs the proof, the images and the set of faults. The attacker draws $K$ and the preimages in the same way, and then samples the proof from the normalized positive part of the mixture. Its output is always an honest proof with a necessary set.

The table is drawn after $\mathsf{crs}$, so Lemma J applies with $\ell=0$, for every $\mathsf{crs}$, all preimages and all randomness of the prover. The root is bad in every term and needs no pair $(a,b)$. The attacker's answer is therefore within $2e$ of the signed one, whose norm is at most $1+2e$. Replacing the attacker by the mixture, call by call, costs at most $2qe(1+2e)^q\le6qe$. The run is then a signed sum of circuits of size $S'$, with mass 1 and norm at most $\kappa^q$, which bounds the advantage.

For the bound on extraction, a witness for a tuple outside $x$ inverts the one-way function, once we guess the tuple. For a fault inside $x$, apply Lemma J(b) at each of the $M$ vertices. The $W$ sources add $3\eta^m$. ∎

*Proof of Theorem F2.* Given $\mathsf{pp}$, the algorithm $H_z$ draws a transcript for $z$ under the fixed table $K$, and signs its tuples. It runs the prover up the ladder, in time $\mathrm{poly}(w,\lambda)$, truncating each proof to $L$ bits, and outputs the root's message and proof. The attacker refuses parameters longer than $\ell$ bits, and otherwise samples from the normalized positive part of $\Pi_K$. This is within $2\lVert\Pi_K^-\rVert$ of $\Pi_K$. Its output is always an honest proof of a bad root, made from entries of $\mathsf{Sigs}$ and signed faults.

*The game.* By Lemma J(a) and Markov's inequality, for three quarters of the pairs $(\mathsf{sk},K)$, every $\mathsf{pp}$ has $\lVert\Pi_K^-\rVert\le4e$. Fix such a pair. Replacing the attacker by $\Pi_K$, call by call, costs at most $8qe(1+8e)^q\le24qe$. The run is then a signed sum of circuits of size $S'$, with mass 1 and norm at most $\kappa^q$.

*New signatures.* Here we average over $(\mathsf{sk},K)$. Once we fix a term of $\nu$ and the randomness for each earlier call, the next $\mathsf{pp}$ is a function of $K$, so the same replacement costs $2qe\kappa^q$. A signature on a text that is neither in $\mathsf{Sigs}$ nor in any call's transcript is a forgery. Otherwise the text is a fault, and we take the first call whose transcript holds it. Fix a term of $\nu$ and the randomness for every other call, and apply Lemma J(b) at each vertex. The mean probability of a new signature is thus at most $\kappa^q(\mathrm{euf}(S')+q\cdot\mathrm{leak})$. Markov's inequality excludes another quarter of the pairs, which leaves half with both bounds. ∎

## 9. Many calls: an open question

A reduction that knows how often the attacker succeeds, and calls it far more than $W^{1/2}$ times, escapes our bounds. Section 3 shows that some game does prove extraction with many calls, but that game merely restates the conclusion. One would like a barrier for the games that people actually assume.

A natural setting is an ideal world in which random tables provide leveled fully homomorphic encryption, an argument system, indistinguishability obfuscation, a hash function and a lossy function. These primitives come in layers, and a program handed to one of them may call only the layers below. [Asharov and Segev](https://eprint.iacr.org/2015/341) prove separations for obfuscation in a world of this kind.

**Question (ideal primitives).** In that world, do Theorems F1 and F2 extend to reductions with any polynomial number of calls, if they assume only the security of those primitives, and neither see nor program the attacker's oracle queries?

## 10. What the bounds cover

Theorem F2 does not care how a system works. Its tools may include fully homomorphic encryption, batch arguments, obfuscation and fixed hash functions. Its parameters may hide anything that fits in $\ell$ bits. Its proofs may carry anything that fits in $L$ bits, such as a path from the root, the parents of a vertex or a sketch of the history.

**Quantum reductions.** Theorems F1 and F2 and thinning hold for a quantum reduction that sends the attacker classical parameters and reads classical answers, with $\mathrm{adv}$ and $\mathrm{euf}$ taken against quantum circuits of size $S'$. Its advice may be a quantum state, which for the bound on new signatures must not depend on $\beta$.

*Proof.* For each history of classical inputs, calls and answers, the reduction and the challenger together fix a distribution of the next $\mathsf{pp}$ or of the final output. So the probability of winning is multilinear in the distributions of the $q$ answers, with the weights of a randomized classical strategy of unlimited time. Replacing the attacker by the mixture therefore costs the same as before. Each term of the signed sum puts some $H_z$ at every call, and is a quantum circuit of size $S'$ whose signing queries are classical.

Lemma J places no bound on time. Sample each of those distributions with randomness independent of $K$, and fix that randomness. Then $\mathsf{pp}$ and the test are functions of $K$ and $o$, as in section 8. The extractor of Theorem F1 is a classical algorithm, so $\mathrm{ow}$ is unchanged. ∎

### Ways around

Two changes to the problem avoid the bound for merged proofs.

- **Long parameters or proofs.** If their length may grow in proportion to $w$, the proof can list the history. Or the parameters can hold the whole table, as in Theorem 34 of [the page on fault extraction](fault-extracting-pcd.md). Lengths between $W^{1/4}$ and $w$ are open.
- **Bad messages that stay bad.** If no compliant tuple has a bad input and a good output, Theorem C2 of [the page on proof-carrying data from LWE](lwe-proof-carrying-data.md) gives a loss linear in the number of messages, for polynomial $w$ and from polynomially hard LWE.

The class also leaves out reductions that use the attacker's code, as in the malleable SNARKs of [Chakraborty et al.](https://eprint.iacr.org/2025/311), and those that call it in superposition, or see or program an oracle.

## 11. Related work

[Brakerski et al.](https://eprint.iacr.org/2023/1050) introduced succinct batch arguments for monotone policies, and [Nassar, Waters and Wu](https://eprint.iacr.org/2023/1967) build them from ordinary batch arguments and additively homomorphic encryption. [Farber Brodsky, Choudhuri, Jain and Paneth](https://eprint.iacr.org/2024/899) define adaptive subset extraction, and obtain aggregate signatures from it over a hash tree of keys. Theorem M builds directly on their work. The reduction for the multi-hop aggregate signatures of [Brakerski, Farber Brodsky, Paneth and Solomon](https://eprint.iacr.org/2026/678) (their section 1.2.4) plants an encrypted target in the parameters, as that of Theorem U1 does.

The lower bounds follow [Gentry and Wichs](https://eprint.iacr.org/2010/610) and [Wichs](https://eprint.iacr.org/2012/459) in building an inefficient attacker that no reduction can use. The separation of Gentry and Wichs allows one-sided games and calls at other security parameters, which ours does not.

Our technique comes from complexity theory. The policy $f$ is a form of [Raz and McKenzie's](https://doi.org/10.1007/s004930050062) function GEN, and extracting from a necessary set is its monotone Karchmer–Wigderson game. Lemma N is related to the pseudo-measures of [de Rezende, Potechin and Risse](https://arxiv.org/abs/2404.16722), to the work of [Göös et al.](https://arxiv.org/abs/2205.02168) on the problem Sink-of-DAG, and to the pairs of locally indistinguishable distributions that [Bogdanov, Ishai, Viola and Williamson](https://eprint.iacr.org/2016/565) obtain from dual polynomials. Lemma J follows the lifting theorems of [Göös, Pitassi and Watson](https://arxiv.org/abs/1703.07666) and of [Kothari, Meka and Raghavendra](https://arxiv.org/abs/1610.02704), whose splitting into dense parts [Coretti, Dodis, Guo and Steinberger](https://eprint.iacr.org/2017/937) also use.
