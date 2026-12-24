# What it costs to keep copies of a stateless wallet unlinked

A payee can find a payment without scanning the chain if the payer files it under a *name* that the payee knows to look up, such as the hash of a shared secret and a counter. That works while the payer keeps count. But the files of a [*stateless wallet*](../../10-wallets.md) are only a cache, and may be lost or copied. If two copies pay the same payee at once, they use the same name, and anyone can link their payments.

The copies could coordinate through the chain itself. Each posts a *ticket*, waits for it to be mined, and looks for the others' tickets before it picks a name. We ask what $r$ such waits can buy, when the servers that index the chain hold no secrets. The model is ideal, all parties are classical, and the copies advance in lock step. There are three main answers.

- **Two copies.** Suppose that the parties only look up long names, which do not depend on positions in a block: the payee $q$ of them, and a copy $t$ rival tickets after each wait. If no payment may fail or be missed, then two copies are linked, or conflict so that only one can be mined, with probability at least $1/(q(1+2t)^r)$, less the negligible chance that strangers share a name (Theorem 2). For $q\ge 2$ a tournament attains this (Theorem 4).
- **Downloads.** Instead of making the copies wait, the payee might download a few bits about every payment on chain, and then decide what to fetch. Against an observer with unlimited computation a similar bound holds. With no waits each bit per payment only halves it, and a weaker form holds with waits (Theorem 3).
- **Many copies.** Suppose that $Q$ copies must look unrelated all at once, among $N$ posts at a time, and that two conflict with probability at most $g$. Asymptotically, for any index and with small errors, either a copy that pays alone or a payee with nothing to find must communicate about $\min(Q,N,1/g)^{1/(r+1)}$ bits (Theorem 1). For a single starting time, a tree protocol has the same exponent, unless $Q$ is the smallest of the three (Theorem 5). The constants are large. At real loads this bound forces at most a few hundred bits with no waits, and is vacuous with even one.

The protocols show how tight the bounds are. None of them is practical.

## 1. The idea

Without waiting, two copies can only guess. Given the key, they act independently, so if the payee looks up $q$ names, they pick the same one with probability at least $1/q$. With two names, they are linked half of the time. The ledger could accept each name only once, but then the two payments conflict instead. This is why our bounds add the probabilities of a link and a conflict.

Now allow one wait, and let the two copies play rock, paper, scissors. Each picks one of the two names and one of three moves, and posts a keyed hash of that pair as its ticket. It then looks up a single rival ticket, the one with the same name and the move that beats its own. If that ticket is there, it switches to the other name. Copies that chose the same name and different moves are now separated, since exactly one of them loses. They are linked only if both choices agree, which has probability $1/6$.

One lookup has bought a factor of three, and it cannot buy more. Take $\sigma$ random choices that would each lead a lone copy to the same name, and suppose that no two of them are linked when run together. Their tickets must all differ, and in each of the $\sigma(\sigma-1)/2$ pairs one must notice the other's. With $t$ lookups each they cover at most $\sigma t$ pairs, so $\sigma\le 1+2t$. Section 4 turns this count into the *pair bound*.

That argument needs a table that lists posts under names. An index could instead mix posts together, so that one answer says something about many. For such an index we count bits, and use the hardness of *set disjointness*: two parties who each hold a subset of $m$ elements must exchange about $m$ bits to learn whether the subsets meet.

Start a crowd of about $m^{r+1}$ copies. At each stage, split the survivors into $m$ groups and mine just one group. A party that communicates far fewer than $m$ bits cannot tell whether one group was mined or none. After $r+1$ stages the crowd has thinned to a single mined payment, and nobody has noticed anything, so the payment is missed. Either no such crowd can form, because $Q$, $N$ or $1/g$ is too small, or someone communicates about $m$ bits. This is the *root bound* of Section 3.

Both bounds concern reads, and say nothing of a payment's size on chain. They do not cover servers that hold a key, or names hidden by an algebraic assumption.

## 2. The model

**The board.** Time is divided into *slots*. In each, an adversary $\mathcal{A}$ mines at most $N$ valid posts, which form that slot's *board*, and drops the rest. Two posts *conflict* if they share a *write-once value*, one that the ledger accepts only once, such as the nullifier that marks a *note* (a coin) as spent. The *index* is a public function, with no key, that maps boards to tables. Servers answer private reads from the tables and keep nothing else.

**Runs.** A key $k$ stands for a whole wallet, with its secrets, notes and history. A *run* is one copy's attempt to pay. It has $k$, its own randomness and a *situation*: a request, a cache and free reads of earlier boards. At stage $i$ it releases a post $x_i$, which is valid only in slot $i$. If $x_i$ is mined, the run reads from the tables and goes on, and otherwise it stops. The posts $x_1,\ldots,x_r$ are tickets, and $`x_{r+1}`$ is the *item*. The run *succeeds* if its item is a payment, and otherwise it *yields*.

*Siblings* are runs that share $k$ and start together. Given $k$, they are independent and identically distributed. Sections 3 and 5 need them only to be exchangeable, as when their requests name distinct notes. *Strangers* are run by $\mathcal{A}$, with independent keys from the same distribution. Posts of different keys never conflict.

A *channel* holds the payments of one payer to one payee. The model also covers a first payment, where the copies are the payee's: a run is then the issue of an address, followed by a send from a fresh payer.

**Costs.** We count the costs of calm times, when the *writer* (the copy that pays) has no siblings and the *reader* (the payee) has nothing to find. (If nobody yields, the worst case is trivial, since $Q$ payments take $Q$ bits to report.) A read costs its bits in both directions, so a *probe* of one table entry costs its address and its answer.

A *lone run* has no sibling and has all its tickets mined. It is within budget if, for each $i$, all its reads and tickets after $x_i$ is mined, up to the end of the run, come to at most $S_i$ bits. Let $P$ be the least probability, over schedules of strangers, that it succeeds within budget.

The reader has no cache, but we give it all of $k$, which only strengthens a lower bound. It misses a mined payment of $k$ with probability at most $\mu$. It is *idle* if no post of $k$ is mined in these slots. It raises an *alarm* if it credits a payment or communicates more than $S$ bits, and an idle reader does so with probability at most $\nu$.

**Idealization.** Hashes of secrets are private random functions $F$, encryption is a private random injection, and proofs are sound and simulated. All spaces are finite, and $\Delta$ is statistical distance.

A real wallet derives $F$ from a short seed. Suppose that it uses the seed only as the key of a PRF, and that encryption and proofs are already ideal. Lemma 2(c) of [the bounds on healing a nullifier](../sets/healing-exposed-nullifiers.md) then compares each efficient experiment with its ideal form. Let $n_s$ be the number of keys in the experiment, which is up to $N+2$ in these slots, and let $\mathrm{Adv}$ be the PRF advantage of tests that run all of it. The probability of a success, a miss, an alarm or a conflict moves by at most $n_s\,\mathrm{Adv}$, the advantage of an efficient test by twice that, and a mean cost by $n_s\,\mathrm{Adv}$ times the largest cost. This carries over Theorems 2 and 3(a), in their form with misses (Section 4). The $\eta$ of Theorem 1 and the tests of Theorem 3(b) and (c) have unlimited computation, so they concern the ideal form only.

## 3. The root bound, for any keyless index

We first say what it means for $Q$ copies to be jointly unlinked.

**Hypothesis (U).**

1. Every run posts at each stage that it reaches, and it yields by posting a dummy item.
2. Posts conflict only within a stage. Any two siblings that release $x_i$ conflict with probability at most $g_i$, however many others are running.
3. Let $\mathcal{A}$ choose at most $Q$ runs, and decide what to drop using only their identities, its own randomness and the graph of conflicts. Show an observer all the boards, the secrets of all other runs, and an anonymous mark on the last mined post of each chosen run. Its view when the chosen runs are siblings is within $\eta$ of its view when they are strangers, dropped at random in the same numbers.

The observer sees only mined posts, and retries are outside the model.

We use the disjointness bound of [Bar-Yossef, Jayram, Kumar and Sivakumar](https://doi.org/10.1109/sfcs.2002.1181944) (FOCS 2002), in the following form. [Bauer, Farshim and Mazaheri](https://eprint.iacr.org/2018/770) use the same method, and give a proof of the cut-and-paste lemma on which it rests.

**Lemma 1 (set disjointness).** Alice has bits $a_j$ and Bob has bits $b_j$, for $j\le m$. Both see an independent public value $\mathcal{R}$, and their transcript has $s+1$ bits. For each $j$ draw a uniform bit $\delta_j$. If $\delta_j=0$, let $b_j=0$ and $a_j$ be uniform, and otherwise the reverse. Let $`T_{ab}`$ be the transcript when pair $j$ is set to $(a,b)$. Then the mean over $j$ of $`\Delta(T_{00},T_{11})`$ is at most $\sqrt{8(s+1)/m}$.

*Proof.* Let $h$ be the Hellinger distance, $h^2=1-\sum\sqrt{pp'}$, so that $\Delta\le\sqrt{2}h$. For a uniform bit $Z$ we have $I(Z;X_Z)\ge h^2(X_0,X_1)$, since the binary entropy of $(1+y)/2$ is at most $\sqrt{1-y^2}$. To see this, write the two as $1-\sum_na_ny^{2n}$ and $1-\sum_nb_ny^{2n}$, with $a_n=1/(2\ln 2\cdot n(2n-1))$ and $b_n=\binom{2n}{n}/(4^n(2n-1))$. Both sequences sum to 1. For $n\ge 2$ we have $a_n\le b_n$, because $n\binom{2n}{n}/4^n$ grows with $n$ and is $3/4>1/(2\ln 2)$ at $n=2$. So $\sum(a_n-b_n)y^{2n}\ge y^2\sum(a_n-b_n)=0$.

Given $(\delta,\mathcal{R})$ the pairs are independent, so the amounts of information $I_j$ that the transcript has about them sum to at most $s+1$. Fix $\mathcal{R}$ and all of $\delta$ but $\delta_j$. The other pairs then act as private randomness, so cut-and-paste gives $`h(T_{10},T_{01})=h(T_{00},T_{11})`$. By the triangle inequality, on average over what we fixed,

```math
I_j\ge\frac{1}{2}\big(h^2(T_{00},T_{10})+h^2(T_{00},T_{01})\big)\ge\frac{1}{4}h^2(T_{00},T_{11}).
```

Jensen's inequality finishes the proof. ∎

In the theorem, $C_i$ is the size of the crowd that enters stage $i$, and $m_i$ is the number of groups. The factors of 2 leave room to discard conflicts.

**Theorem 1 (root bound).** Assume (U). Take integers $`m_1,\ldots,m_{r+1}\ge 2`$, put $`C_i=\prod_{j\ge i}2m_j`$, and suppose that $C_1\le\min(Q,N/2)$. Then

```math
P\le\mu+\nu+\sum_{i\le r}\sqrt{\frac{8(S_i+1)}{m_i}}+\sum_{i\le r+1}\sqrt{\frac{8(S+1)}{m_i}}+(4r+2)\eta+(4r+4)\sum_ig_iC_i.
```

(a) If no run ever yields, the first sum can be dropped.

(b) If the bound $\nu$ on alarms holds on all boards with no item of $k$, even those with its tickets, only the last term of the second sum is needed.

(c) Suppose that $\mu+\nu+(4r+2)\eta\le P/4$, and put $g=\max g_i$ and $D=64(2r+1)^2/P^2+2$. Then

```math
D(S+1)\prod_{i\le r}D(\max(S_i,S)+1)\ge\min\Big(Q,\ \frac{N}{2},\ \frac{P}{22(r+1)g}\Big).
```

If no run ever yields, this holds with $S$ in place of $\max(S_i,S)$.

*Proof.* Put $`C_{r+2}=1`$, $`N_{r+2}=0`$ and $`N_i=C_i/2+N_{i+1}`$, so that $N_i\le 2C_i/3$. In every experiment below, slot $i$ holds $N_i$ posts in random order, from runs that were mined in the earlier slots.

*Worlds.* When $C_i$ siblings release $x_i$, $\mathcal{A}$ goes through them in order, and calls one dead if it conflicts with an earlier live one. On average at most $g_iC_i^2/2$ die. It *keeps* a uniform set of $C_i/2$ live ones and hides the rest. If too few live it aborts, which has probability at most $g_iC_i$. In world $i$, each slot $j\le i$ holds a uniform set of $`C_{j+1}`$ kept siblings. So world 0 mines nothing of $k$, and world $r+1$ mines one item.

In world $i$, let $p_i$ be the probability that there is no abort and that a uniform one of the last $`C_{i+1}`$ siblings, going on alone, succeeds within budget. Let $o_i$ be the probability that there is no abort and that the reader raises an alarm when no sibling goes on. Then $p_0\ge P$ and $o_0\le\nu$. Drawing a run from the kept ones, rather than from all, changes a probability by at most $2g_iC_i$, so $`o_{r+1}\ge p_r-\mu-2g_{r+1}C_{r+1}`$. It remains to show that $o_i$ rises slowly and $p_i$ falls slowly.

*The reader's step, for $i\le r+1$.* Form $m_i$ blocks, each with three groups $G^0,G^1,G'$ of $`C_{i+1}`$ runs. In block $j$, deal kept siblings at random into $G^{a_j}$, and fill the other two groups with strangers. Mine $G^1$ if $b_j=1$, and $G'$ otherwise. The groups then stop, and $`N_{i+1}`$ further strangers go on. There are enough runs, since $`3C_i/2\le N_{i-1}-N_i`$. The result is world $i-1$ if no $j$ has $a_j=b_j=1$, and world $i$ if exactly one does.

Let $\mathcal{R}$ consist of the boards before slot $i$, with a mark on the strangers that go on, and the unhidden posts $x_i$, sorted by group. These posts could all be mined, since there are at most $`N_{i-1}`$ of them, or $2C_1$ if $i=1$. So (U) applies. Up to $\eta$ and aborts, $\mathcal{R}$ is distributed as if there were no siblings, and that distribution does not depend on $a$. Posts are functions of secrets and boards, so given $\mathcal{R}$ the secrets of the marked strangers are independent of everything else, with the same distribution in all worlds.

Now draw $\mathcal{R}$ with no siblings. Alice draws $k$ given $\mathcal{R}$ and her placement $a$, and runs the reader for up to $S$ bits. Bob draws the marked strangers' secrets, builds the boards from $b$, and plays the servers. Last, Alice says whether there was an alarm. Lemma 1 gives

```math
o_i-o_{i-1}\le\sqrt{8(S+1)/m_i}+2\eta+2\sum_jg_jC_j.
```

*The writer's step, for $i\le r$.* Do the same with groups of $`C_{i+1}-1`$ runs, and strangers to fill the counts. One more kept sibling $u$ is always mined, and $\mathcal{R}$ shows its $x_i$ apart. Alice also draws the state of $u$, runs it, and says whether it succeeded within budget. If the sets are disjoint, $u$ goes on alone from world $i-1$. If they meet, it is a uniform one of the $`C_{i+1}`$ siblings mined in world $i$. So $`p_{i-1}-p_i`$ obeys the same bound with $S_i$ for $S$, plus $2g_iC_i$. Adding all the steps gives the main inequality.

For (a), drop the budget, so that $p_r$ is 1 less the probability of an abort. For (b), $o_r\le\nu$ holds directly. For (c), take $m_i=\lceil 32(2r+1)^2(\max(S_i,S)+1)/P^2\rceil$, with $S$ alone at $i=r+1$. The square roots then sum to at most $P/2$, and $\sum C_i\le 4C_1/3$, so a $C_1$ below the stated minimum would contradict the main inequality. ∎

Without yields, then, the reader pays the root by itself. Under (b) the bound is on the product $S\prod S_i$, so yields can make the reader cheap only at the writer's expense.

Lock step matters. Let each copy post a random ticket, wait a secret random number of slots below $H$, and then take the first free name among $F(1),F(2),\ldots$ in a cumulative table. In calm times this costs one probe, and it has $\eta\le\min(Q,N)^2/2H$, since a name is mined twice only by siblings with equal waits. That is at most $N^2/2H$ for any $Q$. At $N=7{,}500$ (Section 8) this last bound is void unless $H$ exceeds $2.8\cdot 10^7$ slots, or 67 years at 75 s each. The theorem also says little if copies that have seen each other settle the matter by a deliberate conflict, since that counts in $g_i$. Such conflicts give no escape from Theorem 2.

**With no waits.** At $r=0$ we can separate the bits that the reader sends from those it receives. Suppose that a wallet might post any of $m$ items, where $m$ may count address requests, channels, dates or dropped attempts. Over the choice of key, let them be independent, and distributed like the $N$ foreign items. Let them all belong to one slot, or each to its own, with the foreign items spread evenly over the slots. For $`0<\theta<1`$ put $c_0=(\theta\ln\theta-\theta+1)/\ln 2$, and suppose that $\rho_0=1-\nu-\mu/\theta$ is positive. Then a reader that sends $a$ bits and receives $b$ has

```math
a+1\ge m\big(\rho_0\log_2(c_0\rho_0N/b)-1\big).
```

So with small errors, it either downloads something for every foreign item or uploads something for every possibility of its own.

This is Theorem 1 of [the bounds on healing a nullifier](../sets/healing-exposed-nullifiers.md). In that page's notation, take one family of $T=m$ slots and $\tau=\theta$, and accept when there is no alarm, so that its errors are $\varepsilon=\nu$ and $\eta=\mu$. For one slot, plant any item at any position, as in its Corollary 1(b) but with a single verdict bit. The means of its $\alpha$ and $\beta$ are then at most $(a+1)/m$ and $b/N$, and the rest of its proof is unchanged.

For $m=N$ we conjecture that a reader which never misses, and sends no short key, needs two bits per foreign item. That is the entropy of saying which $N$ of $2N$ items are its own, as counted in B.7 of [payments when wallets may forget](forgetful-wallet-payments.md).

## 4. The pair bound

For two copies we get exact constants, by restricting to tables that list posts. In this section $\mu=\nu=0$, apart from a remark after Theorem 2, and three conditions hold.

1. Slot $i$ has a public string $z_i$, drawn independently of the posts, which stands for its Merkle roots and block hash. Its board has $2N$ positions and room for $N+2$ posts, and $\mathcal{A}$ fills the unused positions with blanks.
2. A post of stage $i$ is filed under at most $\ell_i$ *cells* of that stage, determined by the post, its position and $z$. (A cell that spans stages counts once in each.) A lone run *watches* some cells, and its posts change only if a sibling files in one of them. The idle reader also watches cells, and credits a payment only if one of them holds a post of $k$.
3. Posts do not depend on the posts of other keys. This excludes a scheme in which a stranger's short tag can be mistaken for a sibling's and shift a run's choice.

A cell may be a long name that no stranger ever hits, or a bucket that many share. To charge for both alike, put $N$ strangers in each slot, and give cell $\gamma$ a weight $`w_{\gamma}`$ of one plus the number of their posts in it. A party's *fan-in* is the total weight that it watches: the names that it tests, or the rows that it reads.

A run is now within budget if its fan-in on slot $i$ is at most $t_i$, after deducting one for each watched cell that holds its own post. Let $q$ be the idle reader's mean fan-in on these slots, and put

```math
L=\sum_i\ell_i,\qquad W=\prod_{i\le r}(1+2t_i).
```

**Theorem 2 (pair bound).** An efficient test on mined posts tells two siblings from two strangers with advantage $\lambda$, where

```math
\lambda+g+\pi+\varphi\ge\frac{P^2}{qW}.
```

Here $g$ is the probability that two siblings conflict before either has seen the other. The term $\pi$ is $1/N$ if the scheme reads positions on the board, and 0 otherwise. The term $\varphi\le L/(N+1)$ is the probability that the test accepts two strangers, which is negligible for long names.

An advantage is a difference of probabilities of acceptance. Here and in Theorem 3, the test is told which posts belong to each of the two runs, which $\mathcal{A}$ knows. For long names the test of Theorem 2 needs no such marks. It can look for a name that any two posts share, and it then accepts strangers with probability at most $\binom{N+2}{2}$ times the chance that two given strangers share a name.

*Proof.* Split each cell $\gamma$ into $`w_{\gamma}`$ sub-cells, and let a post draw a sub-cell in each of its cells. The test accepts if the two runs' posts of some stage share a sub-cell. If the two keys are independent, all $N+2$ runs are exchangeable. With $`\Lambda_{\gamma}`$ posts in cell $\gamma$, stage $i$ then accepts with probability at most

```math
\sum_{\gamma}\frac{\Lambda_{\gamma}(\Lambda_{\gamma}-1)}{(N+2)(N+1)}\cdot\frac{1}{\Lambda_{\gamma}-1}\le\frac{\ell_i}{N+1}.
```

For siblings, fix $k$, $z$, the strangers, the reader's randomness, and a fresh random numbering of each slot's $N$ free positions. We build a graph. A *vertex* is a lone run, given by its situation, its randomness, one number for its positions, and its sub-cells. A vertex $u$ *sees* $v$ if it watches a cell that holds a post of $v$. Until one sees the other, two siblings behave as they would alone.

Call a pair *bad* if, at some stage before either has seen the other, their posts conflict or share a sub-cell. If positions are read, it is also bad if their numbers agree. A random pair is bad with probability at most that of acceptance plus $g+\pi$, which is the left side of the theorem.

Let $\mathcal{S}$ be a set of successful vertices with no bad pair, and let $\sigma_j$ be the greatest number of them that share a sub-cell at stage $j$. In each such pair, one saw the other before stage $j$. The first sighting was through a sub-cell other than the seer's own, or the pair would be bad. A vertex sees at most $`\sum_{i<j}t_i\sigma_i`$ others in that way. Counting pairs gives $`(\sigma_j-1)/2\le\sum_{i<j}t_i\sigma_i`$, and so $`\sigma_j\le\prod_{i<j}(1+2t_i)`$. Every successful vertex has a post in a cell that the reader watches, so $\vert\mathcal{S}\vert\le q'W$, where $q'$ is the reader's fan-in.

By the theorem of [Motzkin and Straus](https://doi.org/10.4153/cjm-1965-053-6) (1965), if a graph's independent sets have at most $A$ vertices, two independent draws from any distribution are equal or adjacent with probability at least $1/A$. A successful vertex is bad with itself. So if the successful vertices have mass $P'$, a pair is bad with probability at least $(P')^2/(q'W)$. Average over what we fixed, by Cauchy–Schwarz. ∎

Theorem 2 and Theorem 3(a) below also allow misses. For $\mu\le P$ they hold with $P-\mu$ in place of $P$. In the proofs, keep only the successful vertices whose payments the reader credits. Each has a post in a watched cell, and their mean mass is at least $P-\mu$. The proofs do not use $\nu$.

Freedom of timing helps only so much. Suppose that runs choose among $H$ timings for their posts, of which $h$ slots allow up to $\binom{h}{r+1}$. If $\pi=\varphi=0$ and no cell spans stages, counting each timing apart gives the same bound divided by $H$.

### Stage by stage, and with common bits

Theorem 2 leaves two hopes. It does not say at which stage the link appears, so a scheme might accept a rare link on tickets in return for a much rarer one on items. And it charges the reader a whole row for each foreign post that it looks at, where a few bits might do.

To allow for the second, let the index be any function of all the runs' posts. It outputs a string $X$ of $cN$ *common bits*, which every reader downloads, and gives each run at most $\ell$ *places* in a table. From $X$ and its key, a reader lists places to fetch, in one round, and the list must include a place of each of its own payments. A key with no posts lists $f$ places on average, and lists any one place with probability at most $\rho$, given $X$ and $z$. For example, $X$ might hold a short label for each payment, and the reader fetch the payments whose labels it recognizes.

**Theorem 3 (stages and common bits).** Let $t_i$ now count a run's own cells in full. Let $\lambda_j$, $g_j$ and $\varphi_j$ be the quantities of Theorem 2 for stage $j$ alone, and put

```math
e_j=\lambda_j+\sum_{i\le j}g_i+\pi+\varphi_j,\qquad V_j=2t_j\prod_{j<i\le r}(1+2t_i),\qquad V_{r+1}=1.
```

(a) If the reader watches only cells of items, $`P\le 2\sum_{j\le r+1}\sqrt{qV_je_j}`$.

(b) Take an index with common bits and $\ell=1$. At $r=0$ and $P=1$, a test with unlimited computation has advantage $\lambda$, where

```math
\lambda+g\ge\frac{2}{e}\cdot\frac{1-\rho}{2^cf}.
```

For any $r$, let $\lambda$ and $g$ cover all stages, and let $\pi$ refer to the positions of tickets. Put $c'=c$ if $\pi=0$, and $c'=c+0.45$ otherwise. If $`0<\varepsilon<1`$ and $P\ge 1-\varepsilon^2/2$, then

```math
\lambda+g+2\pi+\frac{2}{\varepsilon^2}\Big(\sum_{j\le r}\sqrt{V_je_j}\Big)^2\ge\frac{2}{e}\big((1-\varepsilon)^2-\rho\big)(1-\varepsilon)^3\,\frac{2^{-c'/(1-\varepsilon)}}{f}.
```

(c) For any $\ell$ with $\ell\rho\le 1$, at $r=0$ and $P=1$, such a test has $`\lambda+g\ge(2/e)(1-\ell\rho)^2\,2^{-c}/(f\ell)`$.

*Proof of (a).* Use the vertices of Theorem 2, and call two of them *partners* at stage $j$ if they share a sub-cell there before either has seen the other. Such pairs have mass at most $e_j$. Delete each vertex whose partners at stage $j$ have mass above a threshold $\theta_j$. On average this removes mass at most $e_j/\theta_j$. Let $\mathcal{S}$ be the successful vertices that remain, and $\sigma_j$ the greatest mass of them in one sub-cell of stage $j$.

Two vertices in that sub-cell are partners, or one has seen the other, so $`\sigma_j^2\le\sigma_j(\theta_j+2\sum_{i<j}t_i\sigma_i)`$. By induction, the pairs in $\mathcal{S}$ of which one ever sees the other have mass at most $`\zeta=\sum_{j\le r}V_j\theta_j`$, and $`\sigma_{r+1}\le\theta_{r+1}+\zeta`$. The reader's sub-cells cover $\mathcal{S}$, so $`P-\sum e_j/\theta_j\le q(\theta_{r+1}+\zeta)`$. Take $\theta_j=\sqrt{e_j/(qV_j)}$.

*Proof of (b) and (c), with no waits.* The test asks whether two items would tend to produce the same common bits and land in the same place. Fix $z$. Imagine a board of $N$ strangers' items $y_1,\ldots,y_N$, with its string $X$ and a uniform index $i$. Put $G(y)=\Pr[X\mid y_i=y]/\Pr[X]$, and let $`h_{\beta}(y)`$ be the probability that $\beta$ is a place of item $i$, given $X$ and $y_i=y$. The test accepts $y$ and $y'$ with probability

```math
\mathbb{E}_{X,i}\,\min\big(G(y),G(y')\big)\sum_{\beta}h_{\beta}(y)h_{\beta}(y')/\ell\ \le\ 1.
```

Write the minimum as $`\int 1[G(y)>\tau]\,1[G(y')>\tau]\,d\tau`$, and fix $X$, $i$ and $\tau$. Let $\alpha$ be the mass of the items with $G>\tau$, let $`\alpha_{\beta}`$ be that mass weighted by $`h_{\beta}`$, and let $`\chi_{\beta}`$ be the weighted mass given the key. Siblings are independent given the key. So apart from conflicts, which cost $g$ in all, the gap between siblings and strangers is $`\sum_{\beta}(\mathbb{E}\chi_{\beta}^2-\alpha_{\beta}^2)/\ell`$, a sum of variances.

Let $f_X$ be the mean length of a list given $X$. In (b), $`\chi_{\beta}=0`$ unless the key lists $\beta$. Cauchy–Schwarz then gives $`\alpha_{\beta}^2\le\rho\,\mathbb{E}\chi_{\beta}^2`$ and $`\sum\mathbb{E}\chi_{\beta}^2\ge\alpha^2/f_X`$, so the gap is at least $(1-\rho)\alpha^2/f_X$. In (c), the excess $`\chi_{\beta}-\alpha_{\beta}`$, summed over the listed places, has mean at least $(1-\ell\rho)\alpha$, so the variances sum to at least $(1-\ell\rho)^2\alpha^2/f_X$.

Now integrate over $\tau$. Let $G$ and $G'$ be the values at two items drawn given $X$ and $i$, with distribution function $\Psi$. Then

```math
\int\alpha^2\,d\tau=\mathbb{E}\,\frac{1}{\max(G,G')}=\mathbb{E}\,\frac{\Psi(G)+\Psi(G-)}{G}\ge\frac{2}{e}\,2^{-\mathbb{E}\log_2G},
```

by Jensen's inequality and because $\mathbb{E}\ln U=-1$ for $U$ uniform on $[0,1]$. Finally, average over $X$ and $i$, again by Jensen's inequality. The mean of $\log_2f_X$ is at most $\log_2f$. The mean of $\log_2G$ is at most $c$, since the items are independent and so $\sum_iI(y_i;X)\le cN$.

*Proof of (b), with waits.* Delete vertices as in (a), for $j\le r$. Choose the thresholds with $\sum e_j/\theta_j=\varepsilon^2/2$ that make $\zeta$ least; $\zeta$ is then the last term on the left of (b). Let $y$ now be all of a run's posts, with its position number in $1,\ldots,2N$ if positions are read. Call $y$ *good* if its vertex is in $\mathcal{S}$ with probability at least $1-\varepsilon$. The good $y$ have mass $p\ge 1-\varepsilon$.

Set $G=0$ on all other $y$, and take $`\chi_{\beta}`$ on $\mathcal{S}$ only, given the key and the ticket boards. The formula for the gap holds up to $\zeta+g+2\pi$, and $`\mathbb{E}\chi_{\beta}\ge(1-\varepsilon)\alpha_{\beta}`$, so the gap is at least $((1-\varepsilon)^2-\rho)\alpha^2/f_X$. In the integral we draw good items, which brings a factor $\omega^2$, where $\omega=\Pr[\text{good}\mid X,i]$. For the last average, use $`\mathbb{E}\,\omega^2Y=p\,\mathbb{E}[\omega Y\mid\text{good}]`$. Given a good item, $\mathbb{E}\log_2\omega\ge\log_2p$, $\mathbb{E}\log_2f_X\le\log_2(f/p)$ and $\mathbb{E}\log_2G\le c'/p$. The $0.45$ appears because position numbers are drawn without replacement, which adds at most $N(1-\ln 2)$ nats to $\sum_iI(y_i;X)$. ∎

Part (a) limits the first hope. A scheme can choose which stage bears the link or conflict, but some stage $j$ has $e_j\ge P^2/(4(r+1)^2qV_j)$. This says nothing about items if some ticket is linked for certain, and rightly so: copies that all post at one known cell see each other, and can keep every later stage apart. The form of (b) with waits is weak if tickets read positions. At $\varphi_1=1/N$ it is then [vacuous](../../code/wallets/memoryless-wallet-copies/figures.py) below about $`N=1{,}100\,t_1f`$, even with $c=0$.

Part (c) is tight at $c=0$, up to a constant factor. Let the key be a secret point of a finite affine plane, and an item a random line through it, filed at each of its $\ell$ points. The reader fetches one place. Two lines that cross look the same whoever drew them. A test learns something only when the directions agree, which has probability about $1/\ell$.

## 5. Protocols that meet the bounds

In the protocols, $z_i$ is a digest that binds $`z_{i-1}`$ and the table of slot $i$, so the answer to a probe depends only on $z_i$ and the address. Whether a read aborts does not depend on the key. The function $F$ binds all parameters, $x_1$ commits to the payment, and the item is valid only in the slot after a $z_r$ of its own chain. Names depend on $z$ and so are dated. All costs below are for one start slot; more start slots multiply the costs, though not the lower bounds.

The first protocol plays one round of rock, paper, scissors per wait, with $2t_i+1$ moves in round $i$.

**Theorem 4 (a tournament for two copies).** A run draws digits $(j_0;j_r,\ldots,j_1)$ uniformly, with $`j_0<q`$ and $j_i$ modulo $2t_i+1$. At stage $i$ it posts $`F(z_{i-1},i,j_0,j_r,\ldots,j_i)`$, stops unless that name is present under $z_i$, and probes the names with $j_i$ replaced by $j_i+1,\ldots,j_i+t_i$. Its item has the name $F(z_r,j_0)$. Names are long, and we neglect chance collisions among them.

(a) Let a run that finds one of the probed names yield, posting random names from then on. Then runs with distinct draws never post equal names, for any number of copies, and despite drops, forks and false tables.

(b) For two copies and $q\ge 2$, let such a run instead post random tickets, and name its item with $j_0+1$ modulo $q$. Then nobody yields, and the two copies show equal names with probability $1/(qW)$. With the independent strings $z_i$ of Section 4, this is equality in Theorem 2, up to the negligible $\varphi$.

*Proof.* Suppose that two distinct draws give equal names at stage $i+1$. The runs then agree on $z_i$, and so on all earlier tables. They also agree on $j_0$ and the digits above $i$. At the stage of the highest digit where they differ, both tickets were present, and exactly one run probed the other's. That run would have yielded, which proves (a). In (b) it moves to a name that the other does not use, so only equal draws are linked. The binding of $z_i$ to the earlier tables serves (a), where tables may be false or forked. Two copies on one chain read the same tables without it, so the argument for (b) also holds with independent strings. ∎

A third copy breaks (b), since it may already hold $j_0+1$. And (a) only trades links for yields: for two copies, the probabilities of a repeated name and of a yield sum to $1/q$.

### The ranked tree

For many copies, we give each a distinct *rank* instead of choosing a winner. With one wait, the copies scatter their tickets over $q$ buckets. Each reads its own bucket, counts the siblings ahead of it, and names its item by the bucket and that rank. The reader must know how many ranks to try, so it reads one secret bucket, determined by the key, as a sample. With $q$ near $\sqrt{N}$, both the rows in a bucket and the buckets to try number about $\sqrt{N}$.

With more waits, the buckets are merged level by level. Level 1 has $`\Gamma=q\prod_{i=2}^rd_i`$ nodes, each node of level $i$ has $d_i$ children, and level $r$ has $q$ nodes. Let $\kappa\ge 2$ be a security parameter. Names, write-once values and digests have $2\kappa$ bits, and a post is valid only with a proof that its names are values of $F$ under its own key.

*Stage 1* gives a run a node of level 1, and a rank among its siblings there. The ticket shows a write-once value $v$ together with $F(z_0,v)$, so siblings can recognize it and nobody can replay it. There are two ways to proceed, named for the term of Theorem 1(c) that they meet.

- **(N)** The value $v$ is fresh, and the node is a public hash of $v$ and the slot's list of posts. The table lists it under $v$. The run probes $v$, and reads the node's rows, padded to $2N/\Gamma+\kappa$, or all of them if there are more. Its rank is the number of siblings' rows before its own.
- **(g)** The run draws its node and one of $\lceil 1/(g\Gamma)\rceil$ digits. The name of that pair serves as $v$, so equal draws conflict. The run probes every digit of its node, and its rank is the number of lower digits present.

*At stage $i\ge 2$*, a secret permutation keyed by $`z_{i-1}`$ maps each node of level $i-1$ to a node of level $i$ and a digit below $d_i$. The run posts $`F(z_{i-1},i,\text{node},\text{digit},\text{ranks so far})`$, and probes all $d_i$ digits. Its next rank is the number of lower digits present with the same ranks so far. At every stage a run stops unless its own post is present. A table entry shows a digest of its post, so in (g) a sibling's post under the same name does not count. The item's name binds $z_r$, the node and all the ranks.

*The reader* sets a cap on the ranks of each level in turn. It reads one secret node of that level, under every list of ranks below the earlier caps, and in (N) pads its read of rows at level 1 as a run does. If the largest count of siblings is $Y$, the cap is $4Y+\kappa$. It then tests all item names whose ranks are below the caps.

At $r=0$ the two ways reduce to reading every post, and to drawing a write-once name.

**Theorem 5 (ranked tree).** Fix $r\ge 1$. Let the tables be true and the holders of $k$ honest. Let the copies spend distinct notes, and let $\mathcal{A}$ choose its drops before it sees any trace of the reader. Model public hashes as random oracles that $\mathcal{A}$ queries $T$ times, and take $P$, $\mu$ and $\nu$ over such $\mathcal{A}$. Use (N) if $N\le 1/g$ and (g) otherwise, put $R=\min(N,1/g)^{1/(r+1)}$, and take $q=d_i=\lceil R\rceil$.

Then nobody yields and (U) holds. Conflicts come only at stage 1. In (N) two siblings draw the same $v$ with probability $g_1=4^{-\kappa}$, and in (g) we have $g_1\le g$. Give the lone writer a budget of $2rR+\kappa+1$ probes or rows in all, and the idle reader one of $6R\kappa^r$. Each of these costs $O(\kappa\log N)$ bits, so $S_i=O((rR+\kappa)\kappa\log N)$ and $S=O(R\kappa^{r+1}\log N)$. With these budgets, $\eta$, $\nu$, $\mu$ and $1-P$ are at most $`(T+1)\,\mathrm{poly}(N)\,1.92^{-\kappa}`$.

*Proof.* *Names.* Two siblings at one node, with equal ranks and equal $z$, read the same answers and are both present, so their next ranks differ. Hence siblings with the same list of ranks sit at different nodes, and no mined name repeats, on any tables. So every mined name is a fresh value of $F$, for siblings as for strangers, and a run goes on exactly when its post is mined. The two views of (U) therefore agree unless two different inputs give equal $2\kappa$-bit values among the posts and probes of these slots. The same event covers a probe that finds another key's post. It has probability $`\mathrm{poly}(N)\,\kappa^r4^{-\kappa}`$, which is within the bound for fixed $r$. In (N), two fresh values of $2\kappa$ bits agree with probability $4^{-\kappa}$. In (g), two draws agree with probability $1/(\Gamma\lceil 1/(g\Gamma)\rceil)\le g$.

*Misses.* Fix a level and a list of ranks. Up to its drops, the view of $\mathcal{A}$ is independent of that level's map and of the reader's node. In (N), at level 1, this holds for each list of posts before its first query, and at most $T+1$ lists are queried or mined. So the mined siblings with that list of ranks fall on the nodes uniformly: independently at level 1 of (N), and otherwise at distinct pairs of node and digit. The loads $X$ and $Y$ of two nodes then have $`\mathbb{E}\,1.92^{X-4Y}\le 1`$, because $`1.92+1.92^{-4}<2`$; Hoeffding's comparison (1963) covers the case without replacement. So $\Pr[X\ge 4Y+\kappa]\le 1.92^{-\kappa}$. A payment is missed only if, at the first level where its rank reaches the cap, its node has such a load $X$ against the load $Y$ of the reader's node under the same list. Sum over the $r$ levels, the at most $N$ lists of ranks that occur at a level, the at most $\Gamma\le 2^rN$ nodes and the lists of posts.

*Costs.* Since $\Gamma\ge R^r$, we have $2N/\Gamma\le 2R$ in (N) and $\lceil 1/(g\Gamma)\rceil\le\lceil R\rceil\le 2R$ in (g). In (N), the number $Z$ of rows in a node has $`\mathbb{E}\,2^Z\le e^{N/\Gamma}\le 4^{N/\Gamma}`$, so it exceeds $2N/\Gamma+\kappa$ with probability at most $2^{-\kappa}$, for each node and list of posts. Outside that event, the writer makes at most $2R+\kappa+1$ probes or row reads after its first wait, and $d_i\le 2R$ after wait $i$, which is at most $2rR+\kappa+1$ in all. An idle reader finds no sibling, so every cap is $\kappa$. It reads at most $2R+\kappa$ rows or probes at level 1 and $d_i\kappa^{i-1}$ at level $i\ge 2$, and tests $q\kappa^r$ item names. The total is at most

```math
2R+\kappa+\lceil R\rceil(\kappa+\cdots+\kappa^r)\le 2R+\kappa+4R\kappa^r\le 6R\kappa^r.
```

Keep each table sorted under a Merkle tree whose root $z_i$ binds. A probe sends a name and receives its two neighbors with their paths, and a row comes with its path, which is $O(\kappa\log N)$ bits. A ticket and the digests $z_i$ add $O(\kappa)$ bits per stage. ∎

Theorem 1 still holds in this model, with the oracle placed in $\mathcal{R}$. So its exponent is the right one for equal reader and writer costs, when $Q\ge\min(N,1/g)$. Yields do buy a cheap reader: if only rank 0 goes on and the others post dummies, then $q=1$ serves a reader with a single probe.

The tree has weaknesses outside the theorem. The reader's cost grows with the number of mined tickets of $k$, which servers can therefore see. A node can also be crowded past the cap, and a payment missed, by a malicious holder of $k$ or by an adversary who has seen the reader's trace on a fork. A writer that reads the reader's samples, and yields at the cap, is never missed.

## 6. What a schedule takes away

Whoever chooses the requests and the drops can take back much of what a scheme seems to gain. Read Theorem 2 at $P=1$ and without $\pi+\varphi$, as $\lambda+g\ge 1/(qW)$. (This reading does not apply to a full scan, where $q=N$ and $\varphi$ absorbs the bound.)

1. *Spreading over notes.* If each request spends a random one of $n$ notes, and shows no other write-once value, conflicts supply at most $g=1/n$. The rest of the bound falls on $\lambda$.
2. *Spreading over channels.* If each request names a random one of $M$ independent channels, two share a channel with probability $1/M$, and otherwise look like strangers. Let $q$ be the fan-in for all $M$ channels together, and $\lambda$ the advantage for two siblings on one channel. Then $\lambda/M+g\ge 1/(qW)$, where $g$ counts conflicts over all pairs of requests. Without conflicts, $q\ge M/(\lambda W)$.
3. *Dropping a stage.* If runs go on when ticket $i$ is dropped, and succeed with probability $P'$, then $\mathcal{A}$ can force $t_i=0$. So $\lambda+g\ge(P')^2(1+2t_i)/(qW)$.
4. *Stopping early.* If value moves at stage $j$, then $\mathcal{A}$ can stop the run there, and the product $W$ runs only over $`i<j`$.

## 7. Conflicts through shared inputs

A wallet can also turn links into conflicts with no new ledger rule, by making sure that two sends with the same name spend a common note. For example, it can keep its counters in $J$ notes, and hash each payee to one of them. No name then repeats on chain, even at $q=1$. But while one send is pending, it holds up all sends to its payee and to a fraction $1/J$ of the others, and that delay is itself a leak. This section asks how much of that is forced.

Take $r=0$, $P=1$ and the conditions of Section 4. Conflicts come only from spending the same note, and a send has at most $\alpha$ inputs. The wallet has $M$ payees, and the names listed for a channel depend only on its key, $z$ and its own mined payments. Inputs are *blind* if, given $k$ and the cache, their distribution does not depend on the payee.

A send is *held* if it is released but not mined. It *blocks* another send if that one must wait, conflicts with it, changes shape or is valid only beside it. In two games, $\mathcal{A}$ guesses a secret bit by seeing whether a send is blocked. It asks for that send in the slot of the held one, so both see the same $z$, and a send that waits for a new $z$ counts as blocked. In the *payee game*, the bit picks which of two named payees a held send pays, and $\mathcal{A}$ asks the wallet, with its cache intact, to pay the first. In the *payer game*, the bit picks which of two wallets made the held send, and $\mathcal{A}$ asks the first to pay.

**Theorem 6 (blocking).** (a) Let inputs be blind, let $M>d_0$, and let up to $d_0$ held sends to distinct payees never block a send to a further payee. Then $\mathcal{A}$ can give two copies caches under which $\lambda\ge 1/q-\alpha/(d_0+1)-\pi-\varphi$.

(b) Let $q=1$, and let no name ever be mined twice. Then a held send always blocks its own payee, and never blocks another payer. Let $\xi$ be the mean rate, over pairs of payees, at which it blocks a different payee. The payee game is won with advantage at least $1-\xi$. The payer game is won with advantage 1 if $\mathcal{A}$ can name the held payee, and with at least $\xi$ if that payee is uniform. If each name is tied to one of $n$ notes, which every send under it spends, then $\xi\ge 1/n-1/M$.

*Proof.* (a) For each run separately, let a copy make a chain of $d_0+1$ sends, all held, of which the last goes to the channel and the others to distinct other payees. Since held sends never block, their input sets $`S_0,\ldots,S_{d_0}`$ are disjoint. Give the run the cache left by the first $j$ sends of its chain, with $j$ uniform in $0,\ldots,d_0$. The two runs are then independent given $k$, and by blindness a run's inputs are distributed as $S_j$. The other's inputs meet at most $\alpha$ of the sets, so $g\le\alpha/(d_0+1)$ in Theorem 2.

(b) A second send to the held payee sees the same $z$. If it could be mined without the held one, it must use the same name, and so must conflict with it. The advantages follow. Payees whose names are tied to the same note block each other, and Cauchy–Schwarz counts those pairs. ∎

An observer of the mempool sees dropped sends too. Against that observer, any two *released* sends with the same name should conflict. But once a dropped send's inputs are spent elsewhere, no new send can conflict with it, and its name is used up. So payments to other payees eat through a channel's list.

**Theorem 7 (lists run out).** Let any two released sends with the same name conflict. Suppose that over any $\Sigma$ mined sends of the payer, at most $q$ names are listed for a channel since its last payment, counting all dates.

(a) With two or more payees, blind inputs need $q\ge\Sigma$.

(b) With at most $n$ unspent notes and $\Sigma\le M/2$, we have $\alpha qn\ge\Sigma(1/2-n/M)$.

(c) With at most $`n<M`$ unspent notes, $\Sigma\le M3^{\alpha q}$ and $\Sigma\le\binom{\alpha q+n-1}{n}$. So a bounded list of undated names lasts forever only if the wallet has a note for each payee.

*Proof.* (a) Before each send to another payee, let a copy release a send to the channel on the same inputs. These $\Sigma$ sends do not conflict, so their names differ.

(b) At each step, let copies release a send on every channel not yet paid. Each of these shares an unspent note, its *lock*, with the first send released under its name. Give a channel the potential $\Phi\le\alpha q$, which counts the unspent inputs of those first sends, with $\alpha$ for each unused name. Mine a send on the commonest lock. Then $\Phi$ falls for at least $M/(2n)-1$ unpaid channels, and the potentials start with a total of $\alpha qM$.

(c) Release on every channel. Two channels share a lock, and we mine the one with the larger $\Phi$. The sum of $3^{-\Phi}$ over the channels is at most $M$, and gains at least $3^{-\alpha q}$ at each step. For the second bound, use only $n+1$ channels. Their $n$ least potentials lie in $1,\ldots,\alpha q$, and as a sorted list they fall lexicographically at each step. ∎

## 8. Numbers

We compute these figures with [figures.py](../../code/wallets/memoryless-wallet-copies/figures.py).

**With no waits.** At 100 payments per second, allow a wallet 30 MB of reads per day, the yardstick used for [the fee-note channel](fee-note-channel.md). We assume 1.7 MB for headers, 4.3 MB for a sending session and 2 MB for fetched rows, which leaves 22 MB for common bits. We also assume that a fifth of all payments are first payments to a payee, and that a wallet has 30 independent channels. One bit per payment then costs 0.216 MB per day on first payments, and 0.864 MB on later ones.

Apply Theorem 3(b) to each kind, with no conflicts and $`\rho<0.01`$. For an advantage of at most $\lambda$, a first payment needs $\log_2(0.72/(\lambda f))$ bits. A later payment needs $\log_2(0.72\cdot 30/(\lambda f))$, where $\lambda$ is the advantage within a channel and $f$ counts the places listed for all 30 channels together, as in Section 6. That is over 28 bits at $\lambda=2^{-24}$ and $f=1$.

The budget therefore forces $\lambda\ge 2^{-17}/f$, either within a channel or among first payments, for a test with unlimited computation. Spending it all on later payments brings their bound only to about $2^{-21}/f$. The exponent depends steeply on the load: at 10 payments per second, the same budget gives about $2^{-200}/f$, which is no constraint at all.

Here $f$ counts the places listed for one index. Our model charges nothing for the privacy of a read, so the 2 MB buy about 1,200 rows of 1,638 bytes, or more if rows are shorter. With an index for each of the day's 1,152 blocks, that is $f\approx 1$. With one index for the whole day, $2^{-17}/f$ is only $2^{-27}$, which does not rule out $2^{-24}$. But a private read of such a row takes 59–109 kB in [the fee-note channel](fee-note-channel.md). At that price $f$ is at most 34, and the bound is about $2^{-22}$ or more.

**With waits.** To reach $\lambda=2^{-24}$ for two copies, the tournament needs 15 tickets at $q=2$ and $t_i=1$ (19 minutes of waiting, at 75 s a slot), or one ticket at $q=2t_1=4{,}096$. At $r=1$, the idle reader of the ranked tree (N) reads $2N/q+\kappa$ rows and tests $q\kappa$ names. The proof of Theorem 5 uses the choice of $q$ only to count costs. With $N=7{,}500$, $\kappa=128$ and the best choice for the reader, $q=11$, that is about 2,900 lookups per key and slot, against 7,500 for reading everything. The proof's bound on misses is then $q(T+1)\,1.92^{-\kappa}\approx(T+1)\,2^{-117}$, or $2^{-53}$ at $T=2^{64}$.

In bytes, with the Merkle paths of that proof, the tree loses. A probe with one path of 13 digests takes over 0.5 kB, so the 1,408 probes of item names alone take over 0.7 MB, and no choice of $q$ brings the reads below 0.51 MB. All 7,500 rows of 64 bytes take 0.48 MB, and they serve every key of the wallet.

The root bound says little at such sizes. At $r=0$, with $P=1$ and no errors, it forces only $S+1\ge N/32$, or about 230 bits. At $r=1$ it is vacuous. There it has $D=578$ at $P=1$, so with reads of just 256 bits the left side of Theorem 1(c) is already above $2\cdot 10^{10}$. The term $Q$ may be small too: copies that each spend one of $n$ notes have $Q\le n$, although anyone can raise $n$ by sending the wallet gifts.

[Two more scripts](../../code/wallets/memoryless-wallet-copies/README.md) test Theorems 2, 3(a) and 4 at toy size, and run the ranked tree to look for repeated names and misses. An exhaustive search there shows that the binomial bound of Theorem 7(c) is exact at $M=3$, $n=2$, $\alpha=1$ and $q\le 7$.

## 9. Related work and open questions

The closest ideas come from shared-memory computing. The trade-off between time and write contention of [Anderson and Yang](https://doi.org/10.1006/inco.1996.0006) (Information and Computation, 1996) has the shape of Theorem 2, and our protocols are relatives of tournament locks, renaming and leader election. On ledgers, [Burdges et al.](https://eprint.iacr.org/2023/031) rank anonymous tickets in public to elect leaders, and [Kaptchuk, Miers and Green](https://eprint.iacr.org/2017/201) use a ledger to give state to stateless devices. [Goldberg et al.](https://eprint.iacr.org/2026/474) file private payments in write-once cells, and [Cachin, Lehnherr, Villacis and Wicht](https://eprint.iacr.org/2026/1503) study how much synchronization untraceable transfers need.

The cost of unlinkable tags is studied by [Damgård and Østergaard](https://eprint.iacr.org/2006/234) for RFID, and by [Auerbach et al.](https://eprint.iacr.org/2026/1926) for anonymous KEMs. Both bound the work of finding which key made a tag. Auerbach et al. note that their bound can be circumvented if receivers keep evolving state or senders synchronize, and they leave both settings for future work. Our waits are one form of such synchronization, though we count reads rather than trials of keys. [Bost and Fouque](https://eprint.iacr.org/2019/693) and [Patel, Persiano and Yeo](https://eprint.iacr.org/2019/1132) bound the costs of updates and searches in searchable encryption, and [Chan, Chung and Shi](https://eprint.iacr.org/2017/861) bound the depth of oblivious parallel memory. For servers that hold a key, [Fisch, Liu, Tromer and Wang](https://eprint.iacr.org/2026/910) show that strongly unlinkable oblivious message retrieval is at least as hard as private information retrieval.

Several questions remain open.

- Is the root bound tight when $Q$ is its smallest term? Random points on the graph of a secret polynomial look independent until their number exceeds its degree, and [Eldridge et al.](https://eprint.iacr.org/2023/1332) use them as unlinkable tags. Can a keyless index let the key's holder find such tags without a scan? A stateless wallet would still have no way to count its copies and stay below the degree.
- Do fewer tickets suffice if their timings are drawn at random over many slots?
- What is the true cost with many start slots, or with unequal reader and writer costs outside Theorem 1(b) and at $r\ge 2$?
- Do the bounds with waits hold when $F$ is built from a public random oracle, or when reads are quantum?

## Appendix: naming schemes against the bounds

The table shows what some naming schemes pay in our model. It does not say that they are safe, since the model leaves out stranded payments, malicious holders of an address and parties that lie. Theorem 1 constrains none of the rows with a wait.

| Scheme | $r$ | What it pays | Bound |
| --- | --- | --- | --- |
| Counted tags of [the recursive design's channel wallet](../systems/recursive-design-specification.md) | 0 | $\lambda=1$ within a channel, for copies that spend distinct notes | Theorem 2 |
| [A downloaded list of short labels](forgetful-wallet-payments.md) | 0 | Common bits, traded against $\lambda$ | Theorem 3(b) |
| [The invoice nullifier](../systems/cell-design.md#finding-payments), a write-once name chosen by the payee | 0 | $g\ge 1/16$, with 16 seeds per window | Theorem 2 |
| Names tied to shared inputs (Section 7) | 0 | $g=1/q$, and blocked sends | Theorems 2 and 6; 7 for bounded lists |
| A scan of KEM ciphertexts or detection clues | 0 | $N$ rows | Two bits per row with ideal encryption (conjectured, Section 3) |
| [Posted doors](../delivery/delivery-and-authority.md), one-payer addresses derived from a post by the payee | 1 | $g_1$, $\lambda_1$ or $N$ reads | Theorem 2 |
| Tickets at a known cell | 1 | $\lambda_1=1$ | Theorem 3(a) is vacuous |
| Names posted after value has moved | 1 | The bits to find a run that is stopped early | Section 6, item 4 |
| Oblivious message retrieval, identity-based encryption, [a committee that shares a key](../delivery/delivery-and-authority.md) | – | Work or trust | Outside the model |
