# Hidden queries: extracting from lattice folds without rewinding

In [Tachyon](../../01-tachyon.md), anyone can merge two proofs into one, and merged proofs can be merged again. Lattices have a natural way to do this, called *folding*: take a random linear combination of the committed witnesses. The hard part is the security proof. The usual one recovers witnesses by rewinding the prover, at a cost that multiplies with every level of merging ([Chapter 7](../../07-recursion.md)), and rewinding a quantum prover is harder still. Can we read the witnesses without rewinding at all?

Here we build a merge for which we can. Its security proof hides questions inside the random oracle's answers, and so cross-examines a prover who cannot tell that it is being questioned. Under LWE, this extracts the witness at every leaf of the tree of merges *straight-line*, that is, in one run of a quantum attacker. The modulus does not have to grow with the depth. The price is tens of megabytes of messages per merge, all of which the verifier must read.

## The idea

**A random vector can hide a question.** A prover commits to a short integer vector $W$ as $u=AW\bmod q$. The oracle supplies a uniform vector $\pi$, which we call a *row*, and the prover sends $v=\langle\pi,W\rangle$. The verifier merely adds this to a list of linear claims, which is folded along with the commitments and checked at the very end.

In the security proof we replace $\pi$ by $s^{\top}A+e+\phi$, with a secret $s$, small noise $e$ and any vector $\phi$ we like. Under LWE the prover cannot tell. But we know $s$, and can compute

```math
v-\langle s,u\rangle=\langle\phi,W\rangle+\langle e,W\rangle.
```

The last term is small, so we have learned $\langle\phi,W\rangle$ up to noise. If $W$ is binary, and $\phi$ is about $q/2$ in one place and 0 elsewhere, we have read one bit of $W$.

**Questions can corner a liar.** A cheating prover need not have any $W$, and answers as it pleases. Say that $W$ should have four entries, or *cells*, and that the answers so far put $W_1+W_2+W_3+W_4$ near $q/4$, which no short vector allows. We ask for $W_1+W_2$ and for $W_3+W_4$. Either these answers contradict the earlier ones, or one of them, say the first, has size at least about $q/8$. We then ask for $W_1$ and $W_2$. Again the prover contradicts itself, or one of the two has size at least about $q/16$. Even in a long vector, few questions lead us to a single huge cell.

Now the verifier, who knows nothing of this, tests shortness. It picks many random pairs $`\psi_1,\psi_2\in\{0,\pm 1\}`$, and checks that the prover's values for $\psi_1W_1+\psi_2W_2$ and $\psi_1W_3+\psi_2W_4$ are small. We already hold answers for $W_1$ and $W_2$, and one is huge, so it is very likely that some pair makes their combination huge too. To pass the test, the prover has to contradict itself after all.

**A contradiction is a new lie, with fresh noise.** Whichever way it goes, we end with a few rows whose questions cancel while their answers do not. Combined, these rows equal $s^{\top}A+E$, where we know $s$, and $E$ is a sum of a few noise vectors. So the prover has claimed a value for $\langle E,W\rangle$ that no short vector allows. That is where we began, with $E$ in place of $(1,1,1,1)$. The false claim very likely survives the fold, and at the next merge we scale it up past $q/4$ and question the prover again. Nothing accumulates, because each new $E$ is made only of fresh noise. At the root the verifier checks an actual witness, and the lie is exposed.

The first lie comes from a leaf. We read the leaf's witness through hidden questions, and if it is wrong, further questions force a contradiction (Section 5).

**The questions can all be fixed in advance.** Each input to the oracle spells out the whole transcript so far, so the next question is a function of that input and our secrets. We can therefore program the oracle everywhere before the attacker starts, and never look at a query. This is why the proof works when queries are in superposition.

## What it gives, and what it costs

Theorem 1 (Section 6) compares the real game with the *planted* game, in which rows hide questions. Take any efficiently testable event that implies acceptance. Up to an explicit error, its real probability is at most the probability that it happens in the planted game with every extracted witness valid. The theorem covers quantum attackers with quantum access to a programmable random oracle, and assumes decision LWE or Module-LWE. No circuit ever computes the oracle.

Theorem 2 (Section 7) suggests why, once a lie has been located, our questions must alternate with the verifier's challenges. In a noise-free game over a field, suppose that there are $\mu$ challenges, $k_i$ new hidden questions before challenge $i$, and $L$ public linear checks at the end. Catching every lie about $m$ cells, with error $\varepsilon$ per challenge, then needs $L\prod_i(k_i+1)\ge(1-\varepsilon)^{\mu}m$. So for small $\mu\varepsilon$, questions that all precede the first challenge must number at least about $m/L$, whereas counts separated by a challenge multiply. Whether the bound carries over to lattices is open.

Section 9 computes the cost of merging two proofs whose witnesses have $t=150$ columns each. It chooses the LWE dimension for a BKZ block size of 624 by the core-SVP estimate, the same as ML-DSA-65.

| Cells in a witness | $2^{20}$ | $2^{24}$ |
|-|-|-|
| Modulus | 83 bits | 103 bits |
| One commitment, of 300 sent per merge | 50 kB | 78 kB |
| All messages of a merge, which must be kept | 27 MB | 43 MB |
| One witness | 1.4 MB | 23 MB |
| Prover's multiply-adds | $2^{34}$ | $2^{38.3}$ |
| Fiat–Shamir rounds | 17 | 16 |

A merge removes one witness and adds its own messages, so it beats listing both witnesses only from about $2^{25.5}$ cells. With the leaf that we give, sending the leaves' inputs in the clear beats merging at every size in our tables. By the accounting of Section 9, the reduction to LWE loses from 71 bits (one merge, at the smaller size) to 103 bits (a chain of $2^{11}$, at the larger), against a quantum core-SVP cost of $2^{165}$ at block size 624. The error of Theorem 1 then reaches 1 at about $2^{74}$ queries in the first case and $2^{62}$ in the second. A hash inside a leaf's relation must withstand the reduction's time, and 256-bit digests do so for about $2^{39}$ queries at best (Section 6).

The technique has limits at any size. Verifiers and mergers go through all earlier messages, which Tachyon's do not, so this is not proof-carrying data. Only efficient events pass between the two games, so we get soundness for statements that are fixed in advance or whose falsity can be decided efficiently. Nor is there any privacy: folded witnesses are passed on in the clear, and our leaf does not hide its input. Whether a witness for one merge's output yields witnesses for its inputs, as in a reduction of knowledge, is left open.

Theorem 1 is argued on paper. [Lean files](../../lean/recursion/hidden-queries-lattice-folds) prove Theorem 2 and Lemma 2, and check parts of Lemmas 3 and 4, as we say after each proof. [The code](../../code/recursion/hidden-queries-lattice-folds) computes the figures.

## Related work

The fold follows Lova, by [Fenzi, Knabenhans, Nguyen and Pham](https://eprint.iacr.org/2024/1964), which splits a witness of many columns into digits and recombines them by a ternary matrix. Testing shortness block by block follows the structured projections of [Klooß, Lai, Nguyen and Osadnik](https://eprint.iacr.org/2025/1220). Programming every input in the same way, so that quantum queries need no record, goes back to the history-free reductions of [Boneh et al.](https://eprint.iacr.org/2010/428), and [Katsumata, Yamada and Yamakawa](https://eprint.iacr.org/2018/451) use it for lattice encryption. [Kiltz, Lyubashevsky and Schaffner](https://eprint.iacr.org/2017/916) likewise handle quantum attackers by switching to a mode in which cheating is a search problem. [Katsumata](https://eprint.iacr.org/2021/927) extracts straight-line from lattice proofs against quantum queries. There the oracle supplies the key of a linear commitment in the style of Regev's encryption, the extractor swaps it for a key with a trapdoor, and the prover commits to its whole witness. Here a row reads one linear function, chosen from the transcript. [Arte and Bellare](https://eprint.iacr.org/2020/629) study which properties survive a switch of modes, and show that a natural form of soundness does not.

Batch arguments hide a test in a hash key (see [Choudhuri et al.](https://eprint.iacr.org/2022/1486)). [Brakerski, Farber Brodsky, Paneth and Solomon](https://eprint.iacr.org/2026/678) build on them to merge proofs along any graph under LWE, for statements that a trapdoor decides. Theirs is the closest work, and Section 9 compares it with ours.

## 1. The model

**Norms.** The modulus is any integer $q\ge 2$. The *size* $|x|$ of $`x\in\mathbb{Z}_q`$ is the absolute value of its centered representative, and the size of a vector or matrix is that of its largest entry. For an integer vector $a$, $\Vert a\Vert$ is the $\ell_1$ norm over $\mathbb{Z}$. Sizes satisfy $|x+y|\le|x|+|y|$, $|-x|=|x|$ and $`|\langle a,z\rangle|\le\Vert a\Vert\,|z|`$. They scale exactly until they wrap around: $|\kappa_0x|=\kappa_0|x|$ for an integer $\kappa_0\ge 0$ with $\kappa_0|x|\le q/2$.

**The assumption.** The public matrix $A$ comes from a distribution $\mathcal{A}$ on $`\mathbb{Z}_q^{n\times m}`$. The noise distribution $\chi$ on $\mathbb{Z}$ is efficiently sampled and subgaussian: $\mathbb{E}\exp(uz)\le\exp(\sigma_e^2u^2/2)$ for $z\gets\chi$ and all real $u$. We write $`\mathrm{Adv}_{\mathrm{LWE}}(T)`$ for the best advantage of a quantum algorithm of time $T$ in distinguishing $(A,s^{\top}A+e)$ from $(A,u)$, with $s$ uniform in $`\mathbb{Z}_q^n`$, $e\gets\chi^m$ and $u$ uniform in $`\mathbb{Z}_q^m`$.

For uniform $A$ this is LWE. If $A$ is the coefficient matrix of a uniform matrix over $`\mathbb{Z}_q[X]/(X^d+1)`$, it is Module-LWE of rank $n/d$ with $m/d$ samples. We use no other property of $A$, though the leaf of Section 5 needs the assumption at a composite modulus. The matrix is a common random string, or the oracle's answer at one fixed seed in a separate domain, which a reduction programs without loss. Our tables take a uniform secret and the centered discrete Gaussian with $\sigma_e=8/\sqrt{2\pi}\approx 3.2$, as [Albrecht et al.](https://eprint.iacr.org/2019/939) do in the homomorphic encryption standard. This noise is subgaussian by Lemma 2.8 of [Micciancio and Peikert](https://eprint.iacr.org/2011/501).

**Columns and instances.** A *column* is a vector $W\in\mathbb{Z}^m$ of $m$ cells. Its *commitment* is $AW\bmod q$, and its *value* on a row $`\pi\in\mathbb{Z}_q^m`$ is $\langle\pi,W\rangle\bmod q$.

An *instance* $(M,U,V)$ claims that $t$ short columns have the commitments $`U\in\mathbb{Z}_q^{n\times t}`$, and have the values $`V\in\mathbb{Z}_q^{\bar{m}\times t}`$ on the rows of $`M\in\mathbb{Z}_q^{\bar{m}\times m}`$. Here $\bar{m}\ge m$ is a parameter, and unused rows of $M$ and $V$ are zero. A matrix $Z\in\mathbb{Z}^{m\times t}$ is a *$`\beta'`$-witness* if

```math
|Z|\le\beta',\qquad AZ=U,\qquad MZ=V\pmod q.
```

Its columns $Z_1,\ldots,Z_t$ are the *lanes*, and each will be an independent chance for a lie to survive. An instance is passed on with a public witness, and the pair is *valid* if that is a $\beta$-witness, for the bound $\beta$ of Section 2.

**Oracles.** There are two independent random oracles with quantum access, which can be two domains of one. $G_r(y)$ is a list of $k(y)\le k$ uniform rows, and we call each use of it in the protocol a *draw*. $G_c(y)$ is a *challenge*, whose distribution is fixed by the round that $y$ names. The challenges of a merge have entries from $\mathcal{B}$, the difference of two fair bits, which is 0 with probability one half and $\pm 1$ with probability one quarter each. No relation contains an oracle.

Reductions and the extractor have quantum-addressable memory for their classical matrices. They also have quantum access to a private random function, independent of everything else, which Section 6 replaces by a pseudorandom function.

**Nodes and histories.** A *node* is either a leaf, at level 0, with a statement $x$, or a merge of $f$ children, one level above its highest child. Each node outputs an instance. Children may repeat, and any directed acyclic graph is allowed. A node's *history* is the tuple of its level, a nonce, its statement or the ordered list of its children's histories, and all its messages and challenges. We encode it by storing each distinct node once, in order of first visit. The encoding is injective, and its length is linear in the number of distinct nodes.

**Points.** An input to the oracles, or *point*, must hold everything that the next question depends on. It consists of the parameters, the seed of $A$, the domain, the index of the draw or challenge, and the node's history so far, with its children's complete histories. Rows are not spelled out, since they can be recomputed.

The parameters are all those of Section 2, including whether that section's short encoding of messages is used, and with which bound on rows. They also hold a finite list of leaf protocols, fixed before $A$ and the oracles. Each protocol is described in full, with its relation, its circuit and how that depends on $x$, and all the parameters and layout of Section 5. A leaf's statement begins with its index in this list, so a point names the relation of every leaf in it.

A point is *well formed* if it holds the fixed parameters and seed, its history is encoded as above, all its lengths and levels are as specified, and every challenge it lists lies in the support of its distribution. Those challenges are only claimed, and need not agree with $G_c$. From a well-formed point we can parse every earlier point of its node and every point of every node below, and these are well formed too.

The *type* of a well-formed row point is the pair (level, index of the draw), ordered lexicographically. Every row point parsed from a row point $y$ has a strictly smaller type than $y$. This will let us plant the questions one type at a time.

**The verifier** takes a history and a witness for its root. It checks that the history is well formed and that every listed challenge equals $G_c$ at its point. It computes all rows by $G_r$, runs every node's checks, computes every node's instance, and checks that the root's is valid with the given witness.

As an option, a *final proof* can replace the root's witness. It has the explicit statement $(A,M,U,V)$ and its own oracle domain. Its error $`\kappa_{\mathrm{seal}}(T)`$ bounds the probability that an adaptive prover of time $T$, given $A\gets\mathcal{A}$ and the private function, makes it accept when no $\tilde{\beta}$-witness exists, for the looser bound $\tilde{\beta}\ge\beta$ of Section 2. The equations must hold exactly: a proof of only $AZ'=2U$ and $MZ'=2V$ for a short $Z'$ does not qualify. Theorem 1 takes the final proof as given and carries its error as a term; our tables send the root's witness.

**The game.** An adversary gets $A$ and unrestricted access to the oracles. It contains all the honest parties, with their witnesses. It outputs one or more histories, each with a root witness or final proof, and any other data. $\mathsf{Win}$ is an efficient event, whose test may query the oracles. It must imply that every output history is accepted, has level at most $D$ and has at most $n_H$ distinct nodes. The query count $Q$ and the time $T$ cover the adversary, the honest parties, the verifier and the test of $\mathsf{Win}$.

## 2. The merge

A merge must output an instance of the same shape as its inputs, so two things must not grow. Folding lengthens the witness, so the prover first splits every lane into small digits. The list of linear claims would lengthen too, so the verifier keeps only a random projection of each child's list. The same projection, applied to the cells, is the test of shortness. Between these steps the merge draws rows that the verifier has no use for. They are the slots for hidden questions, first on the way *down* to a single lie, and then on the way *up* through the projection.

**Parameters.** There are $f\ge 1$ children with $t\ge 1$ lanes each, and a lane splits into $k_d\ge 1$ digit columns in base $b\ge 2$. Each step down splits a set into $a\ge 2$ parts. Each of the $\mu\ge 1$ steps up replaces every block of $w\ge 1$ rows by $t$ random combinations, which leaves $n_i$ rows after step $i$. All of these are integers. The number of digit columns, the sum of the digits' weights and the number of steps down are

```math
r=ftk_d,\qquad\hat{b}=\sum_{i<k_d}b^i,\qquad\mu_d=\lceil\log_a\bar{m}\rceil.
```

The projection has $L$ rows and the output has $\nu$, where

```math
n_0=\bar{m},\qquad n_i=t\lceil n_{i-1}/w\rceil,\qquad L=n_{\mu},\qquad\nu=1+a\mu_d+w\mu+(f+1)L.
```

We allow each random sum $\tau$ standard deviations, for a real $\tau$ with $\tau\sqrt{w/2}\ge 1$. The bounds on the folded witness and on the projected cells are then

```math
\beta=\tau\frac{b}{2}\sqrt{r/2},\qquad Y=\frac{b}{2}(\tau\sqrt{w/2})^{\mu}.
```

**Protocol.** The children are the instances $(M^{(c)},U^{(c)},V^{(c)})$ with witnesses $Z^{(c)}$, for $c=1,\ldots,f$. Let $`M^{(0)}\in\{0,1\}^{\bar{m}\times m}`$ be the identity padded with zero rows, so that its rows pick out the cells. The prover writes $`Z_j^{(c)}=\sum_{i<k_d}b^iW_{c,j,i}`$, which gives a matrix $W$ of $r$ columns with $|W|\le b/2$. After each draw it sends the value of every new row on every column.

1. *First row.* Draw one row. With its values, the prover sends the commitments $`u_{c,j,i}`$ of all columns. The verifier checks that $`\sum_ib^iu_{c,j,i}=U_j^{(c)}`$.
2. *Down.* Make $\mu_d$ draws of $a$ rows each.
3. *Up.* For $i=1,\ldots,\mu$, draw $w$ rows, and after their values take a challenge $\Psi_i\gets\mathcal{B}^{t\times w}$. The challenges define the projection. Put $`\Pi_0=I_{\bar{m}}`$. Pad $`\Pi_{i-1}`$ with zero rows to a multiple of $w$, cut it into blocks of $w$ rows, and let $\Pi_i$ stack $\Psi_i$ times each block. Put $`\Pi=\Pi_{\mu}`$.
4. *Kept rows.* The *kept rows* are those of $\Pi M^{(c)}$, for $c=0,\ldots,f$, and the prover sends their values $`Y^{(c)}\in\mathbb{Z}_q^{L\times r}`$. The verifier checks shortness, $|Y^{(0)}|\le Y$. It also checks the projected claims, $`\sum_ib^iY_{c,j,i}^{(c)}=\Pi V_j^{(c)}`$ for each $c\ge 1$ and lane $j$, where the subscript names a column.
5. *Fold.* Take a challenge $C\gets\mathcal{B}^{r\times t}$. The output matrix $`M^{*}`$ lists the drawn rows and then the kept rows, $\nu$ in all. $`U^{*}`$ and $`V^{*}`$ are the matrices of commitments and of values, times $C$. The witness is $`Z^{*}=WC`$.

A draw that follows a challenge needs no message in between, so there are $R=\mu_d+\mu+3$ rounds, with $R-2$ draws and $\mu+1$ challenges. The prover outputs only if $|Y^{(0)}|\le Y$ and $`|Z^{*}|\le\beta`$, and otherwise tries another nonce. A merge is a function of its inputs and the nonce, and uses no secret, so anyone can make one.

**Conditions.** The security proof needs a few more constants. Take integers $\kappa\ge 1$, a statistical parameter, and $\tilde{m}\ge m\log_2q+2\kappa$. The proof rules out witnesses up to size $\tilde{\beta}$, and its rows have noise of $\ell_1$ norm at most $\eta$, where

```math
\tilde{\beta}=2^{\mu+2}\hat{b}Y,\qquad\eta=\sigma_e\sqrt{2\ln 2\cdot m\tilde{m}(m+\kappa+1)}.
```

A contradiction involves at most $\alpha$ drawn rows. It counts if it exceeds $\Lambda$, which is twice what their noise could explain:

```math
\alpha=\max(a,w)+1,\qquad\Lambda_1=2\eta\tilde{\beta},\qquad\Lambda=\alpha\Lambda_1.
```

We require

```math
\beta\le\lfloor b/2\rfloor\hat{b},\qquad\nu\le\bar{m},\qquad q\ge 2^{\mu+5}\,\hat{b}\,a^{\mu_d}\Lambda.
```

The first two conditions let the output be merged again: its witness splits into digits, and its rows fit. The first also gives $\beta\le\tilde{\beta}$, because $Y\ge b/2$. The third is the *no-wrap condition*. A lie starts at size above $q/4$. Besides a small constant, it may lose a factor $\hat{b}$ to the digits, $a$ at each step down and 2 at each step up, and it must still exceed $\Lambda$ at the end. Leaves add one more condition on $q$ (Section 5). None of the conditions mentions the depth.

**Lemma 1 (completeness).** For any valid children and any rows, the checks pass and the output is valid except with probability at most $`2e^{-\tau^2/2}(mt+r\sum_{i\ge 1}n_i)`$ over the challenges.

*Proof.* The digit set $`\{z:|z|\le\lfloor b/2\rfloor\}`$ holds at least $b$ consecutive integers. By induction on $k_d$, the sums $\sum b^iz_i$ fill the interval of radius $\lfloor b/2\rfloor\hat{b}\ge\beta$, so the digits exist. All the equations are linear identities, and only the sizes remain.

For $c\gets\mathcal{B}$ we have $`\mathbb{E}\,e^{uc}=\cosh^2(u/2)\le e^{u^2/4}`$. By the Chernoff bound, a sum $`\sum_{h\le l}c_hz_h`$ with fixed $|z_h|\le B$ exceeds $\tau B\sqrt{l/2}$ in size with probability at most $2e^{-\tau^2/2}$. Apply this to the $rn_i$ entries of $\Pi_iM^{(0)}W$ given $`\Psi_1,\ldots,\Psi_{i-1}`$, for $i=1,\ldots,\mu$, and to the $mt$ entries of $WC$. ∎

Our tables choose $\tau$ so that this bound is one half.

**The short encoding.** Our tables also omit two kinds of message that the verifier can fill in. First, it can solve the equations of steps 1 and 4 for the commitments $`u_{c,j,0}`$ and the values $`Y_{c,j,0}^{(c)}`$ with $c\ge 1$.

Second, many rows of a child's matrix are unused, and blocks of zero rows project to zero. Let every instance use only its first $\hat{\nu}\le\bar{m}$ rows, and put $`n'_0=\hat{\nu}`$, $`n'_i=t\lceil n'_{i-1}/w\rceil`$ and $`L'=n'_{\mu}`$. For $c\ge 1$, the rows of $\Pi M^{(c)}$ and $\Pi V^{(c)}$ after the first $L'$ are zero, by induction on $i$. We fix their values to 0 and leave them out of $`M^{*}`$, which then has

```math
\nu'=1+a\mu_d+w\mu+L+fL'
```

rows. The condition $\nu\le\bar{m}$ becomes $\nu'\le\hat{\nu}$, and a leaf with $\nu_0$ rows needs $\nu_0\le\hat{\nu}$. The proofs do not change. Honest values are the ones filled in, and where Section 3 uses a dropped row, it uses the zero row with value 0.

## 3. Following a lie through a merge

We now make the cross-examination precise. Everything in this section exists only in the proof, and the prover need not have any vectors in mind. So a column is only an index $c$, for which the prover has sent a commitment $`u_c\in\mathbb{Z}_q^n`$ and a value $`v_{\pi,c}\in\mathbb{Z}_q`$ on each row $\pi$.

### Questions, lies and contradictions

A row $\pi$ *asks* the functional $`\phi\in\mathbb{Z}_q^m`$ if $\pi=s^{\top}A+e+\phi$, for a secret $`s\in\mathbb{Z}_q^n`$ that we know and integer noise with $\Vert e\Vert\le\eta$. Its *reading* on a column $c$ is the prover's answer, $`\xi(c)=v_{\pi,c}-\langle s,u_c\rangle`$.

A pointer is a combination of an instance's rows that equals $s^{\top}A$ plus something small. Formally, a *pointer* for a matrix $M$ is a tuple $(\sigma,s,E,N')$ with $`\sigma\in\mathbb{Z}_q^{\bar{m}}`$, $`s\in\mathbb{Z}_q^n`$ and $E\in\mathbb{Z}^m$, such that

```math
\sigma^{\top}M-s^{\top}A=E\pmod q,\qquad\Vert E\Vert\le N'.
```

Its *phase* on a commitment $u$ with values $v$ is $\langle\sigma,v\rangle-\langle s,u\rangle$. This is what the prover has implicitly claimed for the inner product of $E$ with that column. The rules below, and those of a leaf, assign each history at most one pointer, which we call the pointer of its instance. That instance is *doomed* if a pointer is assigned and its phase on some lane exceeds $N'\tilde{\beta}$ in size.

New pointers come from relations among questions. A *tie* is an identity

```math
\sum_ia_i\phi_i=\theta\pi\pmod q,
```

where rows of this node asked the $\phi_i$, the vector $\mathbf{a}=(a_i)$ is integral, $`\theta\in\mathbb{Z}_q`$, and $\pi$ is a kept row of this node or zero. The $a_i$ multiply noise and will be small. A kept row carries no noise into the tie, so $\theta$ can be anything. The tie's phase on a column $c$ is the amount by which the answers miss the identity, $`\sum_ia_i\xi_i(c)-\theta v_{\pi,c}`$.

We need just one fact about challenges: among $t$ random combinations, one almost always keeps half the size of a given term. The fact is known from proofs of shortness: see Lemma 2.7 of [Lyubashevsky, Nguyen and Plançon](https://eprint.iacr.org/2022/284), who credit it to Baum and Lyubashevsky, and to Lyubashevsky, Nguyen and Seiler.

**Lemma 2 (half survives).** Fix $`v_1,\ldots,v_l\in\mathbb{Z}_q`$ and an index $h_0$, and let $\Psi\gets\mathcal{B}^{t\times l}$. The probability that $`|\sum_h\Psi_{jh}v_h|<|v_{h_0}|/2`$ for all $j\le t$ is at most $2^{-t}$.

*Proof.* Fix all entries of row $j$ except $`c=\Psi_{jh_0}`$, and write the sum as $x_0+cv$ with $`v=v_{h_0}`$. If $`|x_0|<|v|/2`$, then $|x_0\pm v|\ge|v|-|x_0|>|v|/2$, so the sum is small only for $c=0$. Otherwise it is not small for $c=0$. Either way it is small with probability at most one half, and the rows are independent. ∎

[Lean](../../lean/recursion/hidden-queries-lattice-folds/CenteredBinomialGauge.lean) proves this as `cbd_halve_lanes`, for any size function that is subadditive, even and 0 at 0.

**Lemma 3 (pointers).**

(a) A doomed instance has no $\tilde{\beta}$-witness.

(b) A tie with $\Vert\mathbf{a}\Vert\le\alpha'$ gives a pointer for the node's output matrix, with $N'=\alpha'\eta$ and the same phases as the tie.

(c) Suppose that the output's pointer is fixed before $C$, and has phase above $2N'\tilde{\beta}$ in size on some column. Then the output is doomed, unless $C$ lies in a set of probability at most $2^{-t}$.

*Proof.* (a) Given a $\tilde{\beta}$-witness, the phase of lane $j$ is $\sigma^{\top}MZ_j-s^{\top}AZ_j=\langle E,Z_j\rangle$, of size at most $N'\tilde{\beta}$.

(b) Let $\sigma$ be $a_i$ on the asking rows and $-\theta$ on $\pi$, and let $s=\sum a_is_i$. The questions cancel: $`\sigma^{\top}M^{*}-s^{\top}A=\sum a_ie_i+\sum a_i\phi_i-\theta\pi=\sum a_ie_i`$.

(c) The commitment and values of lane $j$ combine those of the columns with the weights $`C_{\cdot j}`$, and so does its phase. Apply Lemma 2. ∎

The same file proves (a) (`phase_small`), the identity in (b) (`link_pointer`) and the count in (c) (`fold_lane_bound`).

In a merge, every tie will have $\Vert\mathbf{a}\Vert\le\alpha$. Call it *broken* if its phase exceeds $\Lambda$ in size on some column. The first broken tie becomes the output's pointer, with $N'=\alpha\eta$. Since $\Lambda=2N'\tilde{\beta}$, Lemma 3(c) applies to it. So our task is to choose questions that force a tie to break whenever a child is doomed.

### The planting rule

If no child is doomed, or once a tie is broken, every row asks 0. Wherever the rule takes a maximum, it takes the first index that attains it. The rule is then defined at every well-formed point, whether or not the verifier's checks pass.

Let $c$ be the first doomed child and $(\sigma,s,E,N')$ its pointer. Let $j$ be its first lane whose phase $x$ has $|x|>N'\tilde{\beta}$. Write $M$, $U_j$ and $V_j$ for this child's matrix and this lane's commitment and values. The prover answers on digit columns, so we recombine a row's readings into one for the lane, $\xi(Z_j)=\sum_ib^i\xi(c,j,i)$.

First we make the lie as large as it can be without wrapping around. Put $\kappa_0=\lfloor q/(2|x|)\rfloor\ge 1$ and $X=\kappa_0|x|=|\kappa_0x|$. Since $\lfloor z\rfloor>z/2$ for $z\ge 1$, we have $X>q/4$.

**The first row** asks $\kappa_0\sigma^{\top}M$, with a secret $s'$. The child's instance already claims an answer, and we let $\Delta=\xi(Z_j)-\kappa_0\langle\sigma,V_j\rangle$ be the difference. The prover now has a choice. It can abandon the child's claims, and so admit that some row of $M$ has a false value. Or it can stand by them, and so admit that some cell is too long.

In either case the first row will ask $\omega^{\top}\bar{M}$, a weighted sum of the $\bar{m}$ rows of a matrix $\bar{M}$. Those rows are our suspects. Each later question is $\varphi^{\top}\bar{M}$ for a specified weight vector $`\varphi\in\mathbb{Z}_q^{\bar{m}}`$, and gets a *score* $\delta$ that measures how incriminating the answer is. Each set $`I\subseteq\{1,\ldots,\bar{m}\}`$ of suspects gets an *offset*, the score that we are willing to excuse. Write $\omega_I$ for $\omega$ set to zero outside $I$.

- *False row*, when $|\Delta|>X/2$. The suspects are the child's rows: $\bar{M}=M$ and $\omega=\kappa_0\sigma$. The score is the departure from the child's claims, $\delta=\xi(Z_j)-\langle\varphi,V_j\rangle$. Every offset is 0. Put $`\Lambda^{*}=\hat{b}\Lambda`$.
- *Long cell*, when $|\Delta|\le X/2$. Since $\sigma^{\top}M=s^{\top}A+E$, the first row also asks $\kappa_0E$, with the secret $s'+\kappa_0s$ and the same noise. We read it that way from now on. The suspects are the cells: $\bar{M}=M^{(0)}$, and $\omega$ is the integer vector $\kappa_0E$, padded to length $\bar{m}$. Let $`c^{*}`$ be the digit column of the lane on which the first row's reading has the largest size. The score is $`\delta=\xi(c^{*})`$. Short cells contribute something too, so the offset of $I$ is $\Vert\omega_I\Vert 2^{\mu}Y$. Put $`\Lambda^{*}=\Lambda`$.

The *excess* of a row that asks $\omega_I^{\top}\bar{M}$ is $|\delta|$ minus the offset of $I$.

**Down.** Start with the set of all suspects, and the first row as the current row. At each draw, split the current set $I$ into at most $a$ nonempty parts of at most $`\lceil\#I/a\rceil`$ suspects, and ask $\omega_J^{\top}\bar{M}$ for each part $J$. Unused rows ask 0 and enter no tie. The tie says that the questions for the parts sum to that of the current row. Continue with the part of largest excess, and its row. After $\mu_d$ draws one suspect $g_0$ is left, and we put $`\theta=\omega_{g_0}`$.

**Up.** The verifier never looks at row $g_0$ of $\bar{M}$, only at the projection $\Pi\bar{M}$. So we must carry the lie through each $\Psi_i$ in turn, and we do it by getting the answers for a whole block before $\Psi_i$ mixes them.

Before draw $i$ of this phase we track an index $`g_{i-1}`$ and a combination of at most $w$ drawn rows, with coefficients in $`\{0,\pm 1\}`$, whose weight vectors combine to $`\theta(\Pi_{i-1})_{g_{i-1}}`$. At first this is just the current row from the way down. Ask $`\theta(\Pi_{i-1})_h\bar{M}`$ for each of the $w$ indices $h$ in the padded block that holds $`g_{i-1}`$. The tie says that the new question for $`g_{i-1}`$ equals the tracked combination. Let $\delta_h$ be the new scores. Once $\Psi_i$ is known, take the $l$ that maximizes $`|\sum_h(\Psi_i)_{lh}\delta_h|`$. The new index $g_i$ is that of row $l$ in this block's image, and the new tracked combination has row $l$ of $\Psi_i$ as its coefficients.

The last tie says that the final tracked combination equals $\theta$ times the kept row $`(\Pi\bar{M})_{g_{\mu}}`$. Here the hidden questions meet a value that the verifier checks.

**Bad challenges.** The prover's only way out is luck. While a child is doomed and no tie is broken, $\Psi_i$ is *bad* if it lies in the event of Lemma 2 for the scores $(\delta_h)$ and $`h_0=g_{i-1}`$. If a tie is broken, $C$ is bad if it lies in the set of Lemma 3(c). No other challenge is bad. Each bad set has probability at most $2^{-t}$. It is a function of the challenge's point, and of the secrets and noises of the rows drawn before it, in this node and below.

### A lie survives the merge

**Lemma 4 (doomed stays doomed).** Assume the conditions of Section 2, and let all rows follow the planting rule. If some child is doomed, the checks of the merge pass and no challenge is bad, then the output is doomed. This holds for arbitrary messages, and whatever the bound $N'$ of the child's pointer.

*Proof.* By Lemma 3 it suffices to show that a tie breaks, so suppose that none does. We show that the excess starts too large to have shrunk to anything that the verifier's checks allow.

*Scores nearly respect the ties.* Take a tie with $\pi=0$. For a long cell, $\sum a_i\delta_i$ is its phase on $`c^{*}`$, of size at most $\Lambda$. For a false row, the identity already holds among the weight vectors, $\sum a_i\varphi_i=0$, so the claimed values cancel. Then $\sum a_i\delta_i$ combines the phases on the lane's digit columns with weights $1,b,\ldots,b^{k_d-1}$, and has size at most $\hat{b}\Lambda$. In both cases $`|\sum a_i\delta_i|\le\Lambda^{*}`$.

*Start.* We claim that the excess of the first row satisfies

```math
\mathrm{ex}_0>2^{\mu+1}a^{\mu_d}\Lambda^{*}.
```

For a false row, $`\mathrm{ex}_0=|\Delta|>q/8\ge 2^{\mu+2}a^{\mu_d}\Lambda^{*}`$ by the no-wrap condition. For a long cell, the check on commitments shows that under the new secret the lane reads

```math
\xi(Z_j)=\Delta+\kappa_0\langle\sigma,V_j\rangle-\kappa_0\langle s,U_j\rangle=\Delta+\kappa_0x.
```

This has size at least $X/2$, so $`|\xi(c^{*})|\ge X/(2\hat{b})`$. The offset is at most $\kappa_0N'2^{\mu}Y=\kappa_0N'\tilde{\beta}/(4\hat{b})$, which is below $X/(4\hat{b})$ because the child is doomed. Hence

```math
\mathrm{ex}_0>\frac{X}{4\hat{b}}>\frac{q}{16\hat{b}}\ge 2^{\mu+1}a^{\mu_d}\Lambda.
```

*Down.* Let $`\mathrm{ex}_i`$ be the excess of the part chosen at draw $i$, out of $a'\le a$ parts. Offsets add over parts, so the tie gives $`\mathrm{ex}_{i-1}\le\Lambda^{*}+a'\,\mathrm{ex}_i`$. We show by induction that

```math
\mathrm{ex}_0+\Lambda^{*}\le a^i(\mathrm{ex}_i+\Lambda^{*}).
```

The claim for $i-1$ and the bound on $`\mathrm{ex}_0`$ give $`\mathrm{ex}_{i-1}>\Lambda^{*}`$, so $`\mathrm{ex}_i>0`$ and we may replace $a'$ by $a$. Then $`\mathrm{ex}_{i-1}+\Lambda^{*}\le 2\Lambda^{*}+a\,\mathrm{ex}_i\le a(\mathrm{ex}_i+\Lambda^{*})`$, as needed. At the bottom we therefore have

```math
\mathrm{ex}_{\mu_d}+\Lambda^{*}>2^{\mu+1}\Lambda^{*}.
```

*Up.* Let $`\mathrm{up}_i`$ be the size of the tracked combination of scores after $\Psi_i$. It starts at $`\mathrm{up}_0=\mathrm{ex}_{\mu_d}+2^{\mu}O`$, where $O=0$ for a false row, and $O=|\theta|Y$ for a long cell, with $|\theta|$ taken over $\mathbb{Z}$. At step $i$ the tie gives $`\mathrm{up}_{i-1}\le\Lambda^{*}+|\delta_{g_{i-1}}|`$, and since $\Psi_i$ is not bad, $`|\delta_{g_{i-1}}|\le 2\,\mathrm{up}_i`$. So $`\mathrm{up}_{i-1}+\Lambda^{*}\le 2(\mathrm{up}_i+\Lambda^{*})`$, and over all steps

```math
\mathrm{ex}_{\mu_d}+2^{\mu}O+\Lambda^{*}\le 2^{\mu}(\mathrm{up}_{\mu}+\Lambda^{*}).
```

*End.* For a false row, recombine the last tie's phases over the lane's digit columns. By the check of step 4, the result is the tracked combination of the readings $\xi(Z_j)$ minus $`\theta(\Pi V_j)_{g_{\mu}}`$. That is the tracked combination of scores, so $`\mathrm{up}_{\mu}\le\Lambda^{*}`$. For a long cell, the last tie and the check $|Y^{(0)}|\le Y$ give $`\mathrm{up}_{\mu}\le\Lambda^{*}+|\theta|Y`$. In both cases $`\mathrm{up}_{\mu}\le\Lambda^{*}+O`$, and so $`\mathrm{ex}_{\mu_d}+\Lambda^{*}\le 2^{\mu+1}\Lambda^{*}`$. This contradicts what we found at the bottom. ∎

[Lean](../../lean/recursion/hidden-queries-lattice-folds/CenteredBinomialGauge.lean) checks this chain of inequalities under the no-wrap condition (`fold_no_break`). It is stated for abstract answers that satisfy the ties. That the planting rule yields such answers is argued on paper, as are Lemmas 5 to 8 and Theorem 1.

The child's $E$ appears only inside questions, where its size adds no noise. That is why the output's pointer has $N'=\alpha\eta$ at every level. The lemma follows one lie that we already know about, and says nothing of an invalid child that is not doomed.

## 4. Planting a question at every point

We want rows that ask the right questions at all points of a type at once. There are exponentially many points, and a quantum query can touch all of them, so we cannot spend one LWE sample vector on each. Instead we take $\tilde{m}$ such vectors, and build each row from its own random subset sum of them, as in [Regev](https://doi.org/10.1145/1060590.1060603)'s encryption scheme. The number of LWE hybrids is then independent of the number of queries.

We first need two standard facts about quantum queries: rare points are hard to find, and oracles that are close at every point are hard to tell apart.

**Lemma 5 (oracle hybrids).** Let an algorithm make $Q$ quantum queries to an oracle whose answers are independent across points, given a side input $z$ that may include other oracles.

(a) Suppose that for every $z$ and $y$, the answer $O(y)$ lies in a set $`\mathrm{Bad}_y(z)`$ with probability at most $\varepsilon$. Then the algorithm outputs a $y$ with $`O(y)\in\mathrm{Bad}_y(z)`$ with probability at most $(2Q+1)^2\varepsilon$.

(b) Suppose that for two such oracles, the distributions of $O_0(y)$ and $O_1(y)$ given $z$ are within statistical distance $\delta(z)$ for every $y$. Then the algorithm distinguishes them with advantage at most $`4Q\sqrt{\mathbb{E}\,\delta(z)}`$.

Part (a) is the generic search bound, which [Kiltz, Lyubashevsky and Schaffner](https://eprint.iacr.org/2017/916) state as $8(Q+1)^2\varepsilon$ and [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904) as $4(Q+2)(Q+1)\varepsilon$. One short argument gives both parts with our constants.

*Proof.* Fix $z$ and make the algorithm unitary. Suppose that oracles $H$ and $O$ agree outside a random set $\Sigma$ that is independent of $H$, with $\Pr[y\in\Sigma]\le\varepsilon$ for every $y$. Let $\psi_i$ be the state before query $i$ in the run with $H$, and let $`P_{\Sigma}`$ project on query inputs in $\Sigma$. Exchanging the oracle one query at a time, from the last to the first, bounds the distance between the two final states by $`\sum_i2\Vert P_{\Sigma}\psi_i\Vert_2`$. Since $\psi_i$ is independent of $\Sigma$, we have $`\mathbb{E}\Vert P_{\Sigma}\psi_i\Vert_2^2\le\varepsilon`$. By Minkowski's inequality, the root mean square distance is at most $2Q\sqrt{\varepsilon}$.

(a) We may take $`\varepsilon<1`$. Sample $H(y)$ like $O(y)$, but conditioned to lie outside $`\mathrm{Bad}_y`$. Put each $y$ in $\Sigma$ independently with probability $`\Pr[O(y)\in\mathrm{Bad}_y]`$, and there sample $O(y)$ conditioned to lie in $`\mathrm{Bad}_y`$. Then $O$ has the right distribution, and success means that the output is in $\Sigma$. With $H$ this has probability at most $\varepsilon$. By Minkowski's inequality again, the square root of the success probability with $O$ is at most $\sqrt{\varepsilon}+2Q\sqrt{\varepsilon}$.

(b) Write the two distributions at $y$ as $(1-\delta_y)P+\delta_yP_i$ for $i=0,1$. Here $\delta_y\le\delta$ is their distance, and $P$ is their normalized pointwise minimum, or any distribution if $\delta_y=1$. Sample $H(y)\gets P$. Each $O_i$ is $H$ resampled from $P_i$ on an independent set that holds $y$ with probability $\delta_y$. The trace distance of pure states is at most their Euclidean distance, so the algorithm tells either $O_i$ from $H$ with advantage at most $2Q\sqrt{\delta}$. Average over $z$ by Jensen's inequality. ∎

**Lemma 6 (one type).** Let $\mathcal{Y}$ be a set of row points. Let the questions $`\phi_i(y)\in\mathbb{Z}_q^m`$, for $i\le k(y)$, be functions of $y$ and of a side input $z$ that contains $A$. Independently of $z$, sample a uniform $`S\in\mathbb{Z}_q^{\tilde{m}\times n}`$, noise $E_0\gets\chi^{\tilde{m}\times m}$, and a uniform *selector* $`\rho_{y,i}\in\{0,1\}^{\tilde{m}}`$ for each row. Put $\rho'=\rho$ if $\Vert\rho^{\top}E_0\Vert\le\eta$, and $\rho'=0$ otherwise. At $y\in\mathcal{Y}$, the planted oracle returns the rows

```math
\rho_{y,i}^{\prime\top}(SA+E_0)+\phi_i(y).
```

Every such row asks $\phi_i(y)$, with secret $S^{\top}\rho'$ and noise $\rho^{\prime\top}E_0$. If $z$ is efficiently sampled from $A$, an algorithm that gets $z$ and makes $Q$ quantum queries distinguishes these rows from uniform ones with advantage at most

```math
\tilde{m}\,\mathrm{Adv}_{\mathrm{LWE}}(T')+6Q\sqrt{k2^{-\kappa}},
```

where $T'$ is the time to run it and simulate its oracles.

*Proof.* We go from uniform rows to planted ones in three steps.

*Subset sums of a uniform matrix are nearly uniform.* Replace each row on $\mathcal{Y}$ by $\rho^{\top}B+\phi_i(y)$, with $B$ uniform in $`\mathbb{Z}_q^{\tilde{m}\times m}`$. The difference of two distinct selectors has an entry $\pm 1$, so its product with $B$ is uniform, for every $q$. The expected collision probability of $\rho^{\top}B$ is therefore at most $2^{-\tilde{m}}+q^{-m}$. By Cauchy–Schwarz and Jensen, its expected distance from uniform is at most $\frac{1}{2}\sqrt{q^m2^{-\tilde{m}}}\le 2^{-\kappa-1}$. A shift by $\phi_i(y)$ keeps this distance, and the rows at one point multiply it by at most $k$. Lemma 5(b), with $B$ added to $z$, bounds the step by $4Q\sqrt{k2^{-\kappa-1}}$.

*The matrix can be made of LWE samples.* Replace the rows of $B$ by those of $SA+E_0$, one at a time. Each of the $\tilde{m}$ changes gives an LWE distinguisher, which samples the other rows and $z$ itself, and takes the selectors from its private function.

*The noise is rarely too large.* Replace $\rho$ by $\rho'$. For a fixed $\rho$ and fixed signs $`\epsilon\in\{\pm 1\}^m`$, the product $\langle\rho^{\top}E_0,\epsilon\rangle$ is a signed sum of at most $m\tilde{m}$ independent samples of $\chi$. It exceeds $\eta$ with probability at most $\exp(-\eta^2/(2\sigma_e^2m\tilde{m}))=2^{-m-\kappa-1}$. The $\ell_1$ norm is the maximum over the $2^m$ sign vectors, so $\rho'\ne\rho$ with probability at most $2^{-\kappa-1}$ over $\rho$ and $E_0$. Lemma 5(b), with $S$ and $E_0$ added to $z$, gives $4Q\sqrt{k2^{-\kappa-1}}$ again.

The first and third steps sum to $`(8/\sqrt{2})\,Q\sqrt{k2^{-\kappa}}`$, and $`8/\sqrt{2}<6`$. ∎

## 5. Leaves

Lemma 4 keeps a lie alive, but something has to start it. That is the job of a leaf. Its hidden questions must read a witness from the prover, and doom the leaf's output if that witness is wrong.

**The leaf interface.** Let $\mathrm{Rel}$ be a relation that contains no oracle. A leaf for it is a public-coin protocol over the same $A$ and $q$, with $R_0$ draws and efficient checks, that outputs an instance with $\nu_0\le\bar{m}$ rows. It comes with four rules, defined on all well-formed inputs, which give

- the questions asked at each row point;
- a bad set at each challenge point, of probability at most $\varepsilon_0$;
- a pointer for the output, or none;
- an extracted string $\mathrm{Ext}$.

The rules may use the secrets and noises of the leaf's earlier rows, and given these, all but the second must be efficient. We require that whenever the rows follow the first rule, the checks pass and no challenge is bad, the output is doomed or $\mathrm{Rel}(x,\mathrm{Ext})$ holds.

If the list in Section 1 has several leaf protocols, each must meet the interface. The index in a point selects the relation and the rules, and $R_0$, $\varepsilon_0$ and $\nu_0$ are maxima over the list. We need that index. At a point shared by two relations, or by two variants of one leaf, we would not know which questions to plant.

The rest of this section builds one leaf, for arithmetic circuits. It shows that the interface can be met, though it neither compresses nor hides its witness.

### The idea

The prover commits to the values on all the wires. We ask for the circuit's inputs, and take the answers as our witness. Suppose that they are wrong, so that when we run the circuit on them, some assertion fails. The prover agrees with our run at the start, and disagrees when it claims that this assertion holds. So we ask for the wires that cross the midpoint, compare them with our run, and continue in a half where agreement turns into disagreement. This binary search ends at one gate that the prover's own answers violate.

The verifier does not know which gate that is. It folds all the gates in pairs, again and again, until one is left. The fold, with its committed cross term, follows Nova, by [Kothapalli, Setty and Tzialla](https://eprint.iacr.org/2021/370). Nova folds two assignments to the same constraints, and we fold two gates on the same trace. Take two gates, $`\mathsf{a}_0\mathsf{b}_0=\mathsf{c}_0`$ and $`\mathsf{a}_1\mathsf{b}_1=\mathsf{c}_1`$. The prover commits to the *cross term* $`\mathsf{h}=\mathsf{a}_0\mathsf{b}_1+\mathsf{a}_1\mathsf{b}_0`$ and gets a challenge $\rho$, and the two gates become

```math
(\mathsf{a}_0+\rho\mathsf{a}_1)(\mathsf{b}_0+\rho\mathsf{b}_1)=\mathsf{c}_0+\rho\mathsf{h}+\rho^2\mathsf{c}_1.
```

We ask for all seven values before $\rho$ is drawn. If the answers violate either gate, they satisfy the folded gate for at most two values of $\rho$. So we can very likely follow the violation to the last gate, which the verifier checks. To pass, the prover must contradict an earlier answer.

This argument multiplies answers together, so it cannot tolerate noise. We therefore compute modulo a prime $p$ that divides $q$, scale every question by $q/p$, and round the readings.

### The protocol

**The relation.** Let $p$ be prime and $q=Kp$. A *trace* is a vector $`z\in\mathbb{F}_p^m`$ of wire values. Its first $n_c$ cells are the *core*, which holds all nondeterministic input, hints included. There are $2^h\le m$ gates, with $h\ge 1$, numbered from 1. Gate $g$ is the equation

```math
(\langle a_g,z\rangle+a'_g)(\langle b_g,z\rangle+b'_g)=\langle c_g,z\rangle.
```

The vectors $a_g,b_g\in\mathbb{Z}^m$ have $\ell_1$ norm at most 2, and use only core cells and cells assigned by earlier gates. The constants $`a'_g,b'_g\in\mathbb{F}_p`$ depend on $x$. In an *assignment*, $c_g$ is the unit vector of a cell $o(g)$ outside the core, which no other gate assigns. In an *assertion*, $c_g=0$. A core thus determines the *true* value of every assigned cell, and $\mathrm{Rel}(x,\mathrm{core})$ means that all assertions hold on the true values.

Such gates can express any arithmetic circuit. A sum takes $b_g=0$ and $`b'_g=1`$, and other values of $`b'_g`$ give field constants. A wide linear form is a chain of sums, and an exact range check is a list of assertions on bits in the core.

The *cut* $`\mathcal{S}_i`$ is the set of cells that are assigned by gates up to $i$ and used by later gates. So $`\mathcal{S}_0=\emptyset`$ and $`\mathcal{S}_i\subseteq\mathcal{S}_{i-1}\cup\{o(i)\}`$. Let every cut have at most $n_s$ cells.

**Challenges.** Our $p$ will be small, so challenges come from an extension $`\mathbb{F}=\mathbb{F}_p[\zeta]`$ of degree $e$, with basis $1,\zeta,\ldots,\zeta^{e-1}$. They are uniform on a set $\mathcal{C}\subseteq\mathbb{F}$. A challenge will multiply noisy rows inside a tie, so its size matters. Write multiplication by $\rho$ as a matrix with centered integer entries, and let $`\Vert\rho\Vert_{*}`$ be the largest $\ell_1$ norm of a row of it. The leaf's ties have norm at most

```math
\alpha_0=2+\max\Big(1,\ \max_{\rho\in\mathcal{C}}\Vert\rho\Vert_{*},\ \max_{\rho\in\mathcal{C}}\Vert\rho^2\Vert_{*}\Big)\le 2+e\lfloor p/2\rfloor,
```

and the leaf's condition on the modulus is

```math
K>2\alpha_0\Lambda_1.
```

**Rows and columns over the extension.** Rows and columns hold integers, so we handle $\mathbb{F}$ by coordinates. An *$`\mathbb{F}`$-row* $\gamma=\sum_u\zeta^u\gamma_u\in\mathbb{F}^m$ stands for the $e$ rows $`\gamma_u\in\mathbb{F}_p^m`$, with entries lifted to $`\{0,\ldots,p-1\}`$. A *group* is a list of columns $c$ with public weights $\omega_c\in\mathbb{F}$, and stands for their weighted sum. Given a number $`v_{u,c}\in\mathbb{F}_p`$ for each row $\gamma_u$ and column $c$, the *group value* of $\gamma$ is $`\sum_c\omega_c\sum_u\zeta^uv_{u,c}`$.

Columns must also be short. We store a vector of $`\mathbb{F}_p^m`$ with weight $\omega$ as $k_p$ digit columns of size at most $b/2$, with weights $\omega b^i$. Here $b$ is the merge's base, and $k_p$ satisfies $\lfloor b/2\rfloor(b^{k_p}-1)/(b-1)\ge\lfloor p/2\rfloor$.

**Folding the gates.** There are stages $j=0,\ldots,h$. Stage $j$ has $l_j=2^{h-j}$ gates, at *positions* $g=0,\ldots,l_j-1$, and stage 0 is the circuit. Group 0 stores $z$ with weight 1, and group $j\ge 1$ stores the cross terms of the fold that makes stage $j$.

A gate of stage $j$ has $\mathbb{F}$-rows $a_g^j,b_g^j$ and constants $a_g^{\prime j},b_g^{\prime j}$, which define its two factors $`\mathsf{a}_g^j=\langle a_g^j,z\rangle+a_g^{\prime j}`$ and $`\mathsf{b}_g^j=\langle b_g^j,z\rangle+b_g^{\prime j}`$. Its right side involves the trace and all cross terms so far, so it has an $\mathbb{F}$-row $c_g^{j,i}$ for each group $i\le j$. The gate says that $`\mathsf{a}_g^j\mathsf{b}_g^j`$ is the sum, over $i$, of the value of $c_g^{j,i}$ on group $i$.

Position $g$ of stage $j$ folds positions $g$ and $g'=g+l_j$ of the stage before. Its cross term is

```math
H_g^j=\mathsf{a}_g^{j-1}\mathsf{b}_{g'}^{j-1}+\mathsf{a}_{g'}^{j-1}\mathsf{b}_g^{j-1}.
```

Let $\lambda_g^j$ be the $\mathbb{F}$-row that picks $H_g^j$ out of group $j$. With the challenge $\rho_j$, put

```math
a_g^j=a_g^{j-1}+\rho_ja_{g'}^{j-1},\qquad c_g^{j,i}=c_g^{j-1,i}+\rho_j^2c_{g'}^{j-1,i}\quad(i<j),\qquad c_g^{j,j}=\rho_j\lambda_g^j,
```

and fold $b$, $a'$ and $b'$ like $a$.

It remains to lay out group $j$. Before the first challenge everything lies over $`\mathbb{F}_p`$, so each cross term or $\mathbb{F}$-row that enters fold $j$ has $e_j$ coordinates, where $e_1=1$ and $e_j=e$ for $j\ge 2$. There are only $l_j$ cross terms, so one vector has room for $s_j=\min(2^j,e_j)$ coordinates of each. Coordinate $us_j+u'$ of $H_g^j$, with $`u'<s_j`$, goes in cell $u'l_j+g$ of vector $u$, and that vector has weight $\zeta^{us_j}$. The row $\lambda_g^j$ has $\zeta^{u'}$ in cell $u'l_j+g$, so its group value is $H_g^j$.

**Messages.** The prover sends the values of every new row on all columns so far, and of every new column on all rows so far.

1. *Core.* Draw $n_c$ rows. With their values, the prover sends the commitments of group 0.
2. *Search.* Make $h$ draws of $n_s$ rows each.
3. *Gates.* For $j=1,\ldots,h$, draw $e_j(5+2j)$ rows. The prover sends the commitments of group $j$ and the values, and then gets the challenge $\rho_j$.
4. *Kept rows.* The prover sends the values of the last gate's $\mathbb{F}$-rows, $a_0^h,b_0^h,c_0^{h,0},\ldots,c_0^{h,h}$. The verifier reduces them modulo $p$. It forms the group values $\mathsf{A},\mathsf{B}$ of the first two on group 0, and $`\mathsf{C}_i`$ of $c_0^{h,i}$ on group $i$, and checks that $`(\mathsf{A}+a_0^{\prime h})(\mathsf{B}+b_0^{\prime h})=\sum_i\mathsf{C}_i`$.
5. *Fold.* A challenge $C\gets\mathcal{B}^{r_0\times t}$ folds the $r_0$ columns as in the merge. The output matrix $`M^{*}`$ lists the drawn rows and then the coordinates of the kept rows.

So there are $R_0=1+2h$ draws, and the numbers of columns and rows are

```math
r_0=k_p\Big(1+\sum_{j=1}^h\lceil e_j/s_j\rceil\Big),\qquad\nu_0=n_c+hn_s+\sum_{j=1}^he_j(5+2j)+e(h+3).
```

We require $r_0\le r$ and $\nu_0\le\bar{m}$.

### Exact answers

If a row asks a multiple of $K$, an honest reading is close to a multiple of $K$, and rounding removes the noise. A prover whose reading is not close has already contradicted itself, since $p$ times the question is zero.

**Lemma 7 (exact answers).** Let $K>2\alpha_0\Lambda_1$, and let a row ask $K\phi$ with $`\phi\in\mathbb{F}_p^m`$. Call the row *caught* if its reading on some column is farther than $\Lambda_1$ from every multiple of $K$.

(a) A caught row gives a pointer with $N'=p\eta$, whose phase on that column exceeds $2N'\tilde{\beta}$ in size.

(b) If the row is not caught, then on each column $\xi(c)=Kv(c)+\epsilon(c)$ with $|\epsilon(c)|\le\Lambda_1$, for a unique *exact answer* $`v(c)\in\mathbb{F}_p`$.

(c) Let rows that are not caught ask $K\phi_i$. Suppose that $\sum a_i\phi_i=\pi$ modulo $p$, where $\Vert\mathbf{a}\Vert\le\alpha_0$ and $\pi$ is a kept row or zero. This is a tie with $\theta=K$ and $N'=\alpha_0\eta$. If $`\sum a_iv_i(c)\ne v_{\pi,c}`$ modulo $p$, its phase on $c$ exceeds $2N'\tilde{\beta}$ in size.

*Proof.* (a) Since $pK\phi=0$, multiplying the row by $p$ gives a tie with $\Vert\mathbf{a}\Vert=p$ and $\pi=0$. The distance from $p\xi$ to $q\mathbb{Z}$ is $p$ times that from $\xi$ to $K\mathbb{Z}$, so it exceeds $p\Lambda_1=2p\eta\tilde{\beta}$.

(b) The answer is unique because $`2\Lambda_1<K`$.

(c) Multiplying a congruence modulo $p$ by $K$ gives one modulo $q$. The phase is $K\delta+\sum a_i\epsilon_i$ with $\delta\ne 0$ modulo $p$, so its size is at least $K-\alpha_0\Lambda_1>\alpha_0\Lambda_1=2\alpha_0\eta\tilde{\beta}$. ∎

### The leaf's planting rule

In the rest of this section, "answer" means exact answer. To *ask* an $\mathbb{F}$-row $\gamma$ is to ask $K\gamma_u$ for each coordinate, and its answer on a group is the group value of their answers. Unused rows ask 0.

After each message we test all drawn rows on all columns for a catch, and then test the ties named below. Here a tie is broken if its phase exceeds $\alpha_0\Lambda_1$ in size on some column. The first catch or broken tie becomes the pointer, and later rows ask 0.

**Core.** The first draw asks the unit vectors of the core's cells. $\mathrm{Ext}$ is their answer on group 0, or is arbitrary if the first message already has a catch. If $\mathrm{Rel}(x,\mathrm{Ext})$ holds, all later rows ask 0 and no $\rho_j$ is bad. Otherwise let $`g^{*}`$ be the first assertion that fails on the true values for this core.

**Search.** Put $\mathrm{lo}=0$ and $`\mathrm{hi}=g^{*}`$. While $\mathrm{hi}-\mathrm{lo}>1$, use a draw to ask the cells of $`\mathcal{S}_i`$ for the midpoint $i$. Set $\mathrm{lo}=i$ if all the answers are true, and $\mathrm{hi}=i$ otherwise. This ends at a gate $g=\mathrm{hi}=\mathrm{lo}+1$. If $`g<g^{*}`$, we have asked each cell of $`\mathcal{S}_g\cap\mathcal{S}_{g-1}`$ in both cuts, and its two rows form a tie.

From here on we track one position, starting with that of gate $g$. We also *carry* its rows, which means that we hold each as a combination of questions already asked. We carry $a_g$ and $b_g$ by the questions for the core and for $`\mathcal{S}_{g-1}`$. We carry $c_g$ by the question for $o(g)$ in $`\mathcal{S}_g`$, or by the empty combination if there is none.

**Gates.** Draw $j$ takes the pair of positions $g$ and $g'=g+l_j$ that contains the tracked one. It asks $a^{j-1}$, $b^{j-1}$ and every $c^{j-1,i}$ at both positions, and $\lambda_g^j$, which makes $5+2j$ $\mathbb{F}$-rows. Each coordinate of each row at the tracked position is tied to its carried combination.

Let $`\mathsf{a}_0,\mathsf{b}_0`$ at $g$ and $`\mathsf{a}_1,\mathsf{b}_1`$ at $g'$ be the answers on group 0, plus the gates' constants. Let $`\mathsf{c}_0`$ and $`\mathsf{c}_1`$ be the sums, over $`i<j`$, of the answers for $c^{j-1,i}$ on group $i$. Let $\mathsf{h}$ be the answer for $\lambda_g^j$ on group $j$. These would miss the folded gate by

```math
\delta(\rho)=(\mathsf{a}_0+\rho\mathsf{a}_1)(\mathsf{b}_0+\rho\mathsf{b}_1)-\mathsf{c}_0-\rho\mathsf{h}-\rho^2\mathsf{c}_1.
```

The challenge $\rho_j$ is bad if there is no pointer yet, $\delta$ is a nonzero polynomial and $\delta(\rho_j)=0$. The new tracked position is $g$, and we carry its rows by the folding formulas, coordinate by coordinate.

**End.** Each coordinate of a kept row is tied to its carried combination. If there is a pointer, $C$ is bad as in Lemma 3(c).

**Lemma 8 (the leaf).** Let $K>2\alpha_0\Lambda_1$, $r_0\le r$ and $\nu_0\le\bar{m}$. Then this leaf meets the interface with $`\varepsilon_0=\max(2/\#\mathcal{C},2^{-t})`$. For an honest prover with a core in the relation, the checks pass and the output is valid except with probability at most $2mt\exp(-\tau^2/2)$.

*Proof.* Every named tie has norm at most $\alpha_0$. The norm is 2 for a repeated cell, at most 3 at stage 0, and at most $`2+\Vert\rho\Vert_{*}`$ or $`2+\Vert\rho^2\Vert_{*}`$ later.

Suppose that the checks pass, no challenge is bad and $\mathrm{Rel}(x,\mathrm{Ext})$ fails, but that no row is caught and no tie breaks. By Lemma 7(c), the answers satisfy every tie exactly, on every column present when it is tested. That includes the group on which we use the tie. Group values are $\mathbb{F}$-linear in the answers on columns, so tied $\mathbb{F}$-rows have equal answers on that group.

*The search finds a violated gate.* Its interval starts with length at most $2^h$ and halves, rounding up, so $h$ draws suffice. The inputs of gate $g$ lie in the core and in $`\mathcal{S}_{g-1}`$, where all answers are true. If $`g=g^{*}`$, the answers therefore violate the assertion. If $`g<g^{*}`$, some cell of $`\mathcal{S}_g`$ has an untrue answer. By the ties it is not in $`\mathcal{S}_{g-1}`$, so it is $o(g)$, and the answers violate the assignment.

In both cases the combination that carries $c_g$ does equal $c_g$, and the carried answers violate the tracked gate of stage 0. This step needs only that there is no pointer yet, so every tie that the rule ever tests is a true identity.

*The violation survives each fold.* Suppose that the carried answers violate the tracked gate of stage $j-1$. By the ties, so do the new answers at that position, and hence $`\mathsf{a}_0\mathsf{b}_0\ne\mathsf{c}_0`$ or $`\mathsf{a}_1\mathsf{b}_1\ne\mathsf{c}_1`$. These two differences are the coefficients of $1$ and $\rho^2$ in $\delta$. So $\delta$ is nonzero, and has at most two roots. Since $\rho_j$ is not bad, $\delta(\rho_j)\ne 0$, which says that the carried answers violate the tracked gate of stage $j$.

*The last gate is checked.* At stage $h$, the ties make the carried answers equal to $\mathsf{A}$, $\mathsf{B}$ and the $`\mathsf{C}_i`$, which satisfy the gate. This is a contradiction. So there is a pointer whose phase exceeds $2N'\tilde{\beta}$ in size, and by Lemma 3(c) it dooms the output.

For an honest trace, expanding the product shows by induction that every gate of every stage holds. Values modulo $q$ reduce correctly because $p$ divides $q$. Since $r_0\le r$, the size of the folded witness is bounded as in Lemma 1. ∎

## 6. Extracting every leaf in one run

We can now put the pieces together. We plant questions one type at a time, which the attacker cannot notice. Once they are all planted, a wrong witness dooms its leaf, and the doom passes up to the root unless the attacker has found a bad challenge.

**The planted game.** There are $`n_{\tau}=D(R-2)+R_0`$ types of level at most $D$. For each of them the extractor samples its own $S$ and $E_0$. At well-formed points of that type with at most $n_H$ distinct nodes, it answers $G_r$ as in Lemma 6, with the questions given by the planting rules of Sections 3 and 5. All other points and oracles keep their distributions.

The extractor runs the adversary once, without rewinding it or measuring its queries. It then outputs $\mathrm{Ext}$ for every leaf of every output history. Let $\mathsf{Valid}$ be the event that $\mathrm{Rel}(x,\mathrm{Ext})$ holds at all of these leaves.

**Theorem 1 (straight-line extraction).** Assume the conditions of Section 2, and let every leaf protocol meet the interface. Put $\varepsilon=\max(2^{-t},\varepsilon_0)$. For every adversary and event $\mathsf{Win}$ as in Section 1, with $Q$ queries and time $T$,

```math
\Pr_{\mathrm{real}}[\mathsf{Win}]\le\Pr_{\mathrm{planted}}[\mathsf{Win}\wedge\mathsf{Valid}]+(2Q+1)^2\varepsilon+n_{\tau}\Big(\tilde{m}\,\mathrm{Adv}_{\mathrm{LWE}}(T')+6Q\sqrt{k2^{-\kappa}}\Big)+\kappa_{\mathrm{seal}}(T').
```

The last term is absent without final proofs. In operations modulo $q$, the time is

```math
T'=T+O\big(n_{\tau}\tilde{m}nm+Qn_H(c_1+n_Hc_2)\big).
```

Here $c_1$ is the cost of one node: $\tilde{m}(m+n)$ for each drawn row, plus the verifier's work and the planting rule. The cost $c_2$, which pays for writing out the parsed points, is the length of one node's messages times its number of draws and challenges.

*Proof.* *From the real game to the planted one.* In hybrid $i$, the first $i$ types are planted and the others are uniform. The questions at a point $y$ of type $i$ depend on $y$, on the rows at points parsed from $y$, and on those rows' secrets and noises. The parsed points have smaller types and no more nodes, and we read challenges from $y$, never from $G_c$. So hybrid $i$ is well defined.

To compare hybrids $i-1$ and $i$, let $z$ hold $A$, the secret data of the smaller types and all other oracles. Larger types are still uniform, so no other answer depends on the data of type $i$. Each query of the game thus costs at most one query to the oracle of Lemma 6. To simulate a query, we parse $y$, expand the rows of at most $n_H$ nodes from the bottom up, and uncompute. The test of $\mathsf{Win}$ uses none of our secrets, so Lemma 6 bounds the change in its probability.

*In the planted game.* Now every row at a well-formed point of level at most $D$, with at most $n_H$ nodes, follows the planting rule and has noise of norm at most $\eta$. Let $z$ be everything except $G_c$. It holds $A$, every $S$ and $E_0$, all selectors, the whole of $G_r$ and the final proof's oracle. Then $z$ is independent of $G_c$. Each challenge point $y$ within these limits has a bad set $`\mathrm{Bad}_y(z)`$ of probability at most $\varepsilon$, and we leave the set empty at other points.

Suppose that $\mathsf{Win}$ holds and that $\mathrm{Rel}$ fails at some leaf. If no challenge listed in that history is bad, the interface dooms the leaf's output. Each merge on a path to the root then has a doomed child, so Lemma 4 dooms the root. By Lemma 3(a) the root has no $\tilde{\beta}$-witness. Without a final proof, this contradicts acceptance. With final proofs, we use the secrets to find the first doomed root, and so forge a final proof in time $T'$.

Otherwise some listed challenge is bad. We compute the first such point $y$ from the output and $z$, without a query. Since the history is accepted, the listed challenge equals $G_c(y)$. Lemma 5(a) bounds the probability of this case by $(2Q+1)^2\varepsilon$. ∎

We can replace the private random function by a quantum-secure pseudorandom function. We do so on both sides of each type's LWE step, in the forger and in the extractor. All these events are efficient, so this adds $`(2n_{\tau}+2)\mathrm{Adv}_{\mathrm{QPRF}}(T')`$ to the bound. Section 9 leaves this term out, so we price it here. In the six cases of that section's table of losses, our bound reaches 1 where $T'$ is $2^{120}$ to $2^{134}$. A search for an $\ell$-bit key succeeds with probability of order $(T')^22^{-\ell}$. Priced this way, the term passes 1 there in five of the cases for a 256-bit key, and stays below $2^{-100}$ in all six for 384 bits. Only the reduction holds the key, so its length costs the protocol nothing.

A $2Q'$-wise independent function, for $Q'$ calls, needs no assumption, by a theorem of [Zhandry](https://eprint.iacr.org/2012/076). But each call then takes time linear in $Q'$, so $T'$ grows as $Q^2$. For one merge at $2^{20}$ cells, we estimate that the LWE term would then reach 1 by $2^{56}$ queries in place of $2^{94}$.

Little here is special to our merge. The proof works for any node protocol that keeps a lie alive, provided that its points have types, its questions are computed efficiently from smaller types, and its bad sets are fixed by the point and our secrets.

### What follows from it

**Reductions.** In an application, $\mathsf{Win}\wedge\mathsf{Valid}$ should yield something impossible or hard, such as a witness that contradicts the ledger, a hash collision or a forged signature. The algorithm that finds it simulates the planted game, so the hash or signature must withstand time $T'$, and not just $T$. In the six cases of the table of losses in Section 9, each query costs that algorithm from $2^{46}$ to $2^{65}$ additions. Count an addition as one step, and price a collision of $\ell$-bit digests at $2^{\ell/3}$ quantum steps, as in [our profiles](../../conventions.md#profiles-p1-and-p2). Then 256-bit digests cover only about $2^{39}$ queries in the best case and $2^{20}$ in the worst, and 384-bit digests $2^{82}$ and $2^{63}$.

**Soundness.** Let $\mathsf{Win}$ also require a leaf with a false statement. Then $\mathsf{Win}\wedge\mathsf{Valid}$ is empty and the bound is a soundness error, provided that $\mathsf{Win}$ is still efficient. It is efficient for a statement fixed before $A$ and the oracles, and also when falsity can be decided with a trapdoor that is independent of them.

For other adaptively chosen statements, the theorem gives no soundness. For example, a statement could copy a row of $G_r$ and claim that it is an LWE sample for $A$. That claim can be true in the planted game and false in the real one.

**Honest leaves.** The reduction runs honest leaves with their witnesses. For a ledger, this is enough to argue supply integrity, that no value is created. It is also enough for spend authority, that only approved spends pass, if the witnesses hold only signatures that a signing oracle can provide. It does not cover properties that rest on a secret inside an honest witness, such as that nobody else can burn or block a note (a shielded coin). Those would need leaves simulated without their witnesses, which Theorem 1 does not treat.

## 7. How many questions it takes to catch a lie

On the way up, our merge alternates draws with challenges. Could we ask all the questions at once? In a simplified game without noise, the number of questions times the number of final checks would then have to be about the number of cells, or more.

Suppose that a committed vector should be zero, and that the prover has told us that cell $g$ is not. The verifier checks that one random combination of the cells is zero. This traps the prover only if the combination lies in the span of our earlier questions, since otherwise it can answer 0 without contradicting itself. So with four cells and a uniform combination over a large field, we must first ask for all three other cells.

Now group the cells in two pairs. Let one challenge combine the cells within each pair, and a second combine the two results. Before the first challenge we ask for the partner of $g$, and before the second for the result of the other pair. That takes two new questions in place of three. With $2^{\mu}$ cells and $\mu$ challenges, it takes $\mu$ in place of $2^{\mu}-1$. We will show that, for small errors, no strategy does much better.

**The game.** Let $F$ be a field, and $\mathcal{V}$ a space of functionals with basis $e_1,\ldots,e_m$, one for each cell. A *state* consists of the list $\mathrm{h}$ of challenges so far, the subspace $S\subseteq\mathcal{V}$ spanned by our questions, and a linear form $v$ on $S$, the prover's answers. A *start* has no challenges and has $S=Fe_g$ for some cell $g$.

The verifier knows neither $S$ nor $v$. Each challenge has a distribution on a finite set that depends only on $\mathrm{h}$. After $\mu$ challenges, the verifier checks that a subspace $\Pi(\mathrm{h})$ of dimension at most $L$ reads 0.

Fix an error $`0\le\varepsilon<1`$, and budgets $`k_1,\ldots,k_{\mu}`$ for the number of new questions before each challenge. A final state is *alive* if $v=0$ on $S\cap\Pi(\mathrm{h})$. An earlier state is alive if, whatever we ask, the prover can answer so as to survive the next challenge with probability above $\varepsilon$. Formally, a state after $i-1$ challenges is alive if for every $S'\supseteq S$ with $\dim S'\le\dim S+k_i$, some extension $v'$ of $v$ to $S'$ leaves the next state alive with probability above $\varepsilon$. Other states are *dead*. We *catch every lie* if every start with $v(e_g)\ne 0$ is dead.

**Theorem 2 (questions and checks).** In this game:

(a) If $`L\prod_i(k_i+1)<(1-\varepsilon)^{\mu}m`$, then for some cell $g$ the start $S=Fe_g$ is alive, whatever the value of $v(e_g)$.

(b) If $F$ is finite, $`\varepsilon\ge 1/\#F`$ and $m=L\prod_i(k_i+1)$, there are challenges and checks with which we catch every lie.

(c) If $F$ is finite and every start with $v(e_g)=1$ is dead, then $`\mu\varepsilon\ge(\#F)^{-L}(1-L/m)`$.

For (a), we let $m$ provers, one for each cell, play side by side against the same challenges. Each answers 0 on everything that is asked of the provers before it. A check that catches one prover is then linearly independent of the checks that catch earlier ones, so $L$ checks catch at most $L$ provers. Some provers cannot keep this up, and others get lucky, but some value of challenge $i$ leaves at least a fraction $(1-\varepsilon)/(k_i+1)$ of them in play.

*Proof of (a).* A *flag* is a list of states $`(S^j,v^j)_{j\le J}`$ with the same challenges, such that $v^j=0$ on $`S^j\cap T_{j-1}`$, where $T_j=S^1+\cdots+S^j$. A sublist of a flag is a flag. Vectors $`u_j\in T_j\setminus T_{j-1}`$, for distinct $j$, are linearly independent. We show by downward induction that a flag of dead states after $i$ challenges has

```math
(1-\varepsilon)^{\mu-i}J\le L\prod_{l>i}(k_l+1).
```

This proves (a), because if every cell had a dead start, these starts would form a flag of length $m$.

For $i=\mu$, each member has some $u_j\in S^j\cap\Pi$ with $v^j(u_j)\ne 0$. Then $`u_j\notin T_{j-1}`$, so the $u_j$ are independent and $J\le L$.

Now take a dead flag after $i-1$ challenges. For each member there is a space $N_j$ of new questions, of dimension at most $k_i$, such that every extension to $S^j+N_j$ stays alive with probability at most $\varepsilon$. Go through $j=1,\ldots,J$, and let $N$ be the sum of the $N_l$ of the members kept so far. Keep $j$ if $v^j=0$ on $`S^j\cap(T_{j-1}+N)`$. In that case $v^j$ agrees with the zero form on $`T_{j-1}+N`$ wherever both are defined. So the two extend to one form on $\mathcal{V}$, which we restrict to $S^j+N_j$. The kept members, so extended, form a flag, because the earlier ones lie in $`T_{j-1}+N`$.

If $j$ is dropped, there is an $s=s_1+s_2\in S^j$ with $`s_1\in T_{j-1}`$, $s_2\in N$ and $v^j(s)\ne 0$. Then $`s\notin T_{j-1}`$, so $`s_2\in T_j\setminus T_{j-1}`$. The dropped members thus give independent vectors in the final $N$. If $J'$ members are kept, at most $k_iJ'$ are dropped, and so $J'\ge J/(k_i+1)$.

The next challenge has the same distribution for all members, and leaves at least $(1-\varepsilon)J'$ of them dead in expectation. Some value of it does at least as well, and the members that it leaves dead form a flag after $i$ challenges. ∎

*Proof of (b).* We generalize the example. Let $\mathcal{V}$ be a direct sum of $L$ copies of $`F^{k_1+1}\otimes\cdots\otimes F^{k_{\mu}+1}`$. Challenge $\rho_i$ is uniform in $F^{k_i+1}$, and $\Pi$ is spanned by $`\rho_1\otimes\cdots\otimes\rho_{\mu}`$ in each copy. In the copy that holds $`e_g=e_{g_1}\otimes\cdots\otimes e_{g_{\mu}}`$, put

```math
u_i=\rho_1\otimes\cdots\otimes\rho_i\otimes e_{g_{i+1}}\otimes\cdots\otimes e_{g_{\mu}}.
```

We show by downward induction that a state after $i$ challenges is dead if $u_i\in S$ and $v(u_i)\ne 0$. For $i=\mu$ this is the definition. Otherwise, ask for the space obtained by letting factor $i+1$ of $u_i$ range over $`F^{k_{i+1}+1}`$. It contains $u_i$, so it adds at most $`k_{i+1}`$ dimensions. Any extension of $v$ is a nonzero form on it, and so vanishes at $`u_{i+1}`$ with probability $`1/\#F`$. ∎

*Proof of (c).* Choose $g$ uniformly, and a uniform form $W$ on $\mathcal{V}$ with $W(e_g)=1$. Let the prover answer every question by $W$, and let us ask the questions that show each state to be dead. From a dead start, the final state is then alive with probability at most $\mu\varepsilon$. On the other hand, $\Pi$ is independent of $(g,W)$ and holds at most $L$ basis vectors. If $e_g\notin\Pi$, then $W$ vanishes on $\Pi$ with probability at least $`(\#F)^{-L}`$, which leaves the final state alive. ∎

[Lean](../../lean/recursion/hidden-queries-lattice-folds/LocalityLaw.lean) proves all three parts (`locality_law_increments`, `tight_increments`, `small_field`).

So over a finite field with at least $1/\varepsilon$ elements, (a) is tight up to the factor $(1-\varepsilon)^{\mu}$. Over a field with fewer than $1/(\mu\varepsilon)$ elements, (c) can force more than one check, however many questions we ask. Beyond that, tightness for small fields is open.

Part (a) also holds if we choose the $k_i$ questions one by one, after seeing earlier answers. A kept member answers them all by the single form on $\mathcal{V}$ built in the proof, and $N_j$ is the span of the questions that result.

**Consequences.** Suppose that we catch every lie. If all $k'=k_1+1$ questions come before the first challenge, then $k'L\ge(1-\varepsilon)^{\mu}m$. However we spread them, the new questions number at least $\log_2(m/L)-\mu\log_2\frac{1}{1-\varepsilon}$, since $k_i+1\le 2^{k_i}$. [Boneh et al.](https://eprint.iacr.org/2019/188) find a trade of the same shape for fully linear proofs, whose verifier makes only linear queries. Without interaction, they show that a square-root cost is essentially optimal for an inner product, and with logarithmically many rounds they make it logarithmic.

Our way up has $k_i=w-1$ and $L\approx m(t/w)^{\mu}$, which is a factor $t$ per challenge above the bound. In our tables its error $2^{-t}$ is below $1/q$, outside the range of (b), so part of this factor may be unavoidable.

**What the game leaves out.** It describes security proofs that are statistically sound in one planted game, and that end in checks whose distribution is independent of the hidden questions. If the prover sends a new commitment after a challenge, reading it counts as asking new questions, even through rows that were planted at the start. The game says nothing about proofs that rewind, or that program a challenge at a guessed point. It also lacks the approximate ties that noise allows, so whether the bound holds for lattices is open.

Checks that are only *computationally* independent of the questions do escape the bound. Take a claim $\Gamma W=y$ with $\Gamma$ and $y$ short, and a lie in its row $g$. For a random matrix $A'$ and a random vector $B$, let the verifier keep the rows $A'\Gamma$ and $B\Gamma$, whose values it computes from $y$. We plant $B=s^{\prime\top}A'+e'+Ke_g$, with noise $e'$ and the unit vector $e_g$. If a row $\pi$ asks $K\Gamma_g$, then

```math
\pi-B\Gamma+s^{\prime\top}A'\Gamma=s^{\top}A+e-e'\Gamma.
```

This is a pointer, and it took one question and no challenge.

## 8. What depth costs

Our merge pays for fresh rows at every node, and in return none of its conditions involves the depth $D$.

**Proposition 9 (fresh rows at every node).** Fix $\mu\ge 2$, $f$ and $\sigma_e$, and choose $\tau$ so that the bound of Lemma 1 is one half. Take $k_d=2$, $\bar{m}=m$, $\varsigma=\lceil m^{1/\mu}\rceil$ and $a=w=t\varsigma$. Then

```math
L=t,\qquad R\le 2\mu+3,\qquad\nu\le 1+2\mu t\varsigma+(f+1)t.
```

Once $m\ge 1+2\mu t\varsigma+(f+1)t$, the conditions of Section 2 can be met, for all depths at once, with $q$ polynomial in $t$, $m$ and $\kappa$. A merge adds at most $r(n+\nu)\log_2q$ bits of messages to the history, against $mt\log_2(2\beta+1)$ bits for one witness.

*Proof.* We have $n_0\le\varsigma^{\mu}$ and $t\lceil t\varsigma^{\mu-i+1}/(t\varsigma)\rceil=t\varsigma^{\mu-i}$, so $n_i\le t\varsigma^{\mu-i}$ by induction. Since $a^{\mu}\ge m$, we have $\mu_d\le\mu$, and also $`a^{\mu_d}<am`$. An even $b\ge\tau\sqrt{ft}$ gives $\beta\le(b/2)(b+1)$, and $\tau^2=O(\log(tm))$. Every factor in the no-wrap condition is then polynomial in $t$, $m$, $\kappa$ and $\log_2q$. Challenges can be recomputed, so we do not count them as messages. ∎

The number of rows thus grows only as $m^{1/\mu}$, which is why merging large enough witnesses saves bytes.

Depth still enters the reduction and the verifier. The number of hybrids is linear in $D$. The time $T'$ is linear in the number of nodes $n_H>D$ as long as $`n_Hc_2<c_1`$, and is quadratic beyond that. In our tables of losses $c_1/c_2$ is above $2^{17}$, and $n_H$ is at most about $2^{12}$. Suppose, as in Section 9, that the LWE advantage grows linearly with time. Then on a chain, at a fixed dimension $n$, the LWE term of Theorem 1 loses about $2\log_2D$ bits to the depth.

The verifier reads the whole history, and on a chain its hashing is quadratic unless it can cache prefixes. For $2^{11}$ merges at $t=150$, with 17 points each and the leaves' messages included, that is 1.1 PB at $2^{20}$ cells and 1.8 PB at $2^{24}$. A cache works if the encoding lists each node after its children and puts the domain and index last, and if the hash reads its input in order, as a sponge does. That is not the order of Section 1, but any fixed order that can be parsed serves the proof. Theorem 1 takes an ideal oracle, and has no term for such a hash. For a sponge of capacity $c$ on a random permutation, [our indifferentiability bound](../quantum-proofs/sponge-quantum-indifferentiability.md) lasts up to about $2^{c/3}$ quantum calls to the permutation, which is $2^{171}$ for SHAKE256, before constants.

**Without fresh rows.** What do the fresh rows buy? Suppose that all instances shared one matrix $M$ and one pointer, planted once before any message. A merge could then fold the $ft$ lanes by one challenge $C$, with no digits and no messages, but nothing would restore the lie. By Lemma 2 the largest phase keeps half its size at each level, except with probability $2^{-t}$, while the bound on an honest witness grows by $\tau\sqrt{ft/2}$, as in Lemma 1. If the leaves' witnesses have size at most $\beta_0$, these two facts carry a lie to the root when a false leaf starts with a phase above

```math
2^DN'\beta_0(\tau\sqrt{ft/2})^D.
```

A phase is at most $q/2$, so at $t=150$ this argument costs about 7 bits of modulus per level. It also asks for a leaf whose questions are fixed before its messages, which the leaf of Section 5 is not. [Merging without a message](message-free-merges.md) plants its questions in the commitment keys in this way, with one ring challenge per merge. It pays 6 to 8 bits per level at depths up to about 30 and more beyond, and extracts from classical attackers by rewinding each leaf. With fresh rows, the whole modulus has 83 to 109 bits at any depth (Section 9).

## 9. Parameters and costs

[A script](../../code/recursion/hidden-queries-lattice-folds/costs.py) computes the figures in this section and in Sections 6 and 8. It uses the short encoding, with $f=2$, $\bar{m}=m$ and $\kappa=400$. It searches a grid, on which $w$ is a multiple of $t$, for the parameters with the shortest messages. The best always have $k_d=2$, and $\hat{\nu}$ leaves room for our leaf wherever that fits. The sizes of witnesses and of $Y^{(0)}$ are estimates, for uniform digits and entropy coding.

| Lanes $t$ | 150 | 150 | 150 | 150 | 270 | 270 |
|-|-|-|-|-|-|-|
| Cells $mt$ | $2^{20}$ | $2^{22}$ | $2^{24}$ | $2^{26}$ | $2^{20}$ | $2^{24}$ |
| Cells per lane $m$ | 6,990 | 27,962 | 111,848 | 447,392 | 3,883 | 62,137 |
| Parts per step down $a$ | 2 | 2 | 3 | 3 | 2 | 2 |
| Block per step up $w$ | 900 | 600 | 900 | 1,350 | 1,350 | 1,080 |
| Steps up $\mu$ | 1 | 2 | 2 | 2 | 1 | 2 |
| Base $b$ | 98 | 102 | 106 | 110 | 130 | 142 |
| Deviations $\tau$ | 5.6 | 5.9 | 6.1 | 6.3 | 5.6 | 6.1 |
| Output rows $\nu'$ | 3,327 | 3,631 | 5,284 | 8,587 | 3,805 | 7,323 |
| Rounds $R$ | 17 | 20 | 16 | 17 | 16 | 21 |
| LWE dimension $n$ | 4,826 | 5,662 | 6,021 | 6,379 | 4,826 | 5,961 |
| Modulus, bits | 83 | 97 | 103 | 109 | 83 | 102 |
| **Messages per merge, MB** | **27** | **35** | **43** | **57** | **57** | **91** |
| **One witness, MB** | **1.4** | **5.8** | **23** | **94** | **1.6** | **25** |
| Drawn rows, GB | 0.07 | 0.42 | 2.6 | 17 | 0.06 | 1.7 |
| Matrix $M$, GB | 0.24 | 1.2 | 7.6 | 52 | 0.15 | 5.8 |

The dimension $n$, about $58\log_2q$, is the least that reaches BKZ block size 624, as ML-DSA-65 does. We use the primal estimate of [Alkim, Ducas, Pöppelmann and Schwabe](https://eprint.iacr.org/2015/1092), with no limit on samples. Our instances have only $m$ samples, which makes a difference at $2^{20}$ cells. There the estimate rises to 783 for $t=150$, and for $t=270$ it does not apply, because there are fewer samples than unknowns.

Below, a pair of figures refers to $2^{20}$ and $2^{24}$ cells at $t=150$.

**Work.** The prover first rebuilds its children's matrices. With a dense $A$, it then does $m$ multiply-adds for each full-size element that it sends, $2^{34}$ and $2^{38.3}$ in all, and needs at most two attempts on average.

For every merge in the history, the verifier hashes the messages, expands the drawn rows, and projects the children's matrices with about $2^{32}$ and $2^{37}$ additions. A chain of $2^{11}$ merges gives it 56 and 88 GB of messages to read, besides 8 and 17 GB from the leaves, and 0.6 and 19 TB of rows to expand. Checking the root's witness takes $2^{33}$ and $2^{37.5}$ multiply-adds. A prover at the top of that chain goes through the same history to rebuild its children's matrices, unless it is handed them, at up to 0.24 and 7.6 GB each. The prover's count above leaves this out.

A dense $A$ takes 0.35 and 8.7 GB. A module of degree $d$ needs $d$ times less storage and multiplies faster, so our counts bound that case too, up to rounding $n$ and $m$ to multiples of $d$. The drawn and kept rows are dense either way.

**The leaf.** We take a prime $p$ just below $2^{16}$, with $e=10$, $\mathcal{C}=\mathbb{F}$ and $k_p=3$, so that a challenge $\rho_j$ is bad with probability at most about $2^{-159}$. The merge's modulus then suffices for the leaf, whereas a 31-bit prime would need 112 bits at $2^{20}$ cells. We allow a core of $n_c=256$ cells and cuts of $n_s=64$. These are 512 and 128 bytes, too few for a spend with its Merkle path.

| Cells | $2^{20}$ | $2^{24}$ |
|-|-|-|
| Gates | $2^{12}$ | $2^{16}$ |
| $\log_2q$ must exceed | 82.8 | 97.2 |
| Draws $R_0$ | 25 | 33 |
| Columns $r_0$ | 48 | 60 |
| Output rows $\nu_0$ | 3,271 | 4,927 |
| Messages | 4.0 MB | 8.5 MB |
| Rows that the verifier holds | 0.24 GB | 7.1 GB |

**When merging saves bytes.** A merge removes one witness and adds its own messages. Compared with listing both witnesses, it wins from $2^{25.5}$ cells at $t=150$ and from $2^{26.5}$ at $t=270$, on our grid and in half-steps of the exponent. At $2^{20}$ cells the commitments do not even compress: a digit column takes 5.8 kB and its commitment 50 kB. A column's commitment and values there have $n+\nu'>m$ entries, which also leaves no room for random cells that would hide it. At $2^{24}$ cells the column takes 94 kB and its commitment 78 kB.

With the leaf of Section 5, there is no saving at any size in the table. Even at $2^{26}$ cells, its trace of $m$ 16-bit cells takes only 0.9 MB, against 57 MB for a merge. And the trace is fixed by the 512-byte core, for each cell of which the leaf sends at least one value. Listing the cores is smaller and faster, and gives the conclusion of Theorem 1 with no error at all.

### How many queries the theorem covers

**The search term** $(2Q+1)^2\varepsilon$ reaches 1 at $\log_2Q=t/2-1$, provided that $\varepsilon_0\le 2^{-t}$. That is $2^{74}$ queries at $t=150$ and $2^{134}$ at $t=270$. For $t=270$ the leaf needs $e=17$, which fits our parameters at $2^{24}$ cells but not at $2^{20}$.

**The LWE term** needs a model of the advantage. We take $`\mathrm{Adv}_{\mathrm{LWE}}(T')=T'/W_0`$, where $W_0=2^{165}$ is the quantum core-SVP cost at our target block size of 624. We use that target at both sizes, which is conservative at $2^{20}$ cells. The linear relation is an assumption of the calculation, and we use it at advantages below $`1/(n_{\tau}\tilde{m})`$.

Queries are in superposition, so our reduction keeps no cache, and expands all the rows of a history for every query. Each row costs $2\tilde{m}(m+n)$ additions, uncomputing included. A merge draws 927 and 1,834 rows, and a leaf 3,121 and 4,737. We multiply the cost of all the rows in a history by the number $`n_{\tau}\tilde{m}`$ of LWE hybrids, and call $\log_2$ of the product the *loss*. If the attacker pays one step per query, the LWE term reaches 1 when $\log_2Q$ is $\log_2W_0$ minus the loss.

| Loss in bits, leaves included | $2^{20}$ cells | $2^{24}$ cells |
|-|-|-|
| One merge | 71 | 84 |
| A balanced tree of $2^{11}$ leaves | 83 | 96 |
| A chain of depth $2^{11}$ | 91 | 103 |

With this $W_0$, the term reaches 1 at $2^{94}$ queries in the best of these cases and at $2^{62}$ in the worst. More lanes hardly help: at $t=270$ and $2^{24}$ cells, each loss is about two bits lower. For the chain, the reduction also holds $2^{52.8}$ and $2^{58.4}$ bits of quantum-addressable memory. To bring either term down to $2^{-20}$ costs a further 10 bits of queries for the search term, and 20 for the LWE term.

**The whole bound.** The statistical term $6n_{\tau}Q\sqrt{k2^{-\kappa}}$ is below $2^{-177}Q$ in all these cases. So at $t=150$ the error of Theorem 1 reaches 1 at about $2^{74}$ queries in all three cases for $2^{20}$ cells, and at $2^{74}$, $2^{69}$ and $2^{62}$ for $2^{24}$. At $t=270$ and $2^{24}$ cells it does so at $2^{84}$, $2^{71}$ and $2^{64}$, well before the search term. For the LWE term to last until $2^{128}$ queries there, with $W_0=2^{0.265\cdot\mathrm{block}}$, the block size must be 792 for one merge and 867 for the chain. Then $n$ rises from 5,961 to 7,129 and 7,638, and the messages of a merge from 91 MB to 99 and 103 MB.

### Other ways to the same goal

**Hashes.** If all history is kept anyway, one can simply list hash-based proofs. Each has polylogarithmic size, and [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) give straight-line extraction against quantum queries. Hashes can also fold. [Bünz, Chiesa, Fenzi and Wang](https://eprint.iacr.org/2025/753) accumulate to unbounded depth with a straight-line extractor, and [Chiesa, Di, Hu and Zheng](https://eprint.iacr.org/2025/2166) prove straight-line extraction for hash-based reductions of this kind against quantum queries.

**Batch arguments from LWE.** [Brakerski, Farber Brodsky, Paneth and Solomon](https://eprint.iacr.org/2026/678) merge proofs along any graph, for short statements that a trapdoor decides and whose truth is preserved by merging. They need no oracle and no bound on the depth. Their proof is as long as one witness, plus a polynomial for each level, and their loss depends only on the depth. Following [Devadas, Goyal, Kalai and Vaikuntanathan](https://eprint.iacr.org/2022/1236), they compose batch arguments, with the verifier proved inside the relation. A function hidden in the key selects a failing child, and this is the closest relative of our planting rule.

For such statements their soundness theorem is asymptotically stronger than Theorem 1. Unlike theirs, the construction here has no circuit that runs a verifier, and one run extracts all the leaves.

**Lattice folds with a proof of opening.** A fold can also be made straight-line by attaching a straight-line proof that its commitment can be opened. [Deo and Tremblay Thibault](https://eprint.iacr.org/2026/1127) do this with a classical oracle. The second transform of [Rotem and Tessaro](https://eprint.iacr.org/2024/1724) makes multi-round protocols straight-line against quantum queries.

**Rewinding.** Our [rewinding extractor for one lattice fold](../quantum-proofs/quantum-lattice-fold-extraction.md) has proofs of 147 kB, at the same target block size. For one proof it covers $2^{44}$ queries at error one half, with 12 bits of proof of work per round, under the cost model of its Section H. It does a different job: it extracts from a succinct proof, through a single fold.
