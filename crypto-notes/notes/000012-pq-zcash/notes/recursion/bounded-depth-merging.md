# Bounding the depth of recursion limits what strangers can merge

In [Tachyon](../../01-tachyon.md), a *stranger*, who shares no secret or session with any wallet, can take the proofs for two lists of transactions and merge them into one. A stranger can also cut transactions out of a proof, or rerandomize a proof so that it cannot be linked to the one it came from. All of this can be done again and again, because curve commitments fold at any depth.

Our [recursive design](../systems/recursive-design.md) does these jobs with hashes: each new proof shows that its maker has verified the old ones. That makes its security hard to argue. To find the witness for a transaction, an extractor must open a proof, find the proofs inside it, open those, and so on, and we have no proof that this descent ever ends ([Chapter 7](../../07-recursion.md)). The obvious cure is to bound the depth. What could strangers still do?

Less than one might hope, if proofs are also to hide how they were made. We show that when each operation proves that its inputs verify, a bound on depth rules out rerandomizing. It also rules out having both a merge of disjoint lists and the cut that undoes it. We then build a hash-based scheme within these limits. Its extraction ends after 22 passes, and in return it can merge two lists only when their lengths are right.

## 1. The idea

A *stamp* is a proof for a list of transactions at an *anchor*, a digest of the ledger's state. The simplest way to bound depth is to put a counter in each stamp, raise it at each step and refuse to go past a cap. But the counter tells an observer something about how the stamp was made, and we want all stamps for one list and anchor to look alike.

Hiding the counter does not help. Take a stamp and rerandomize it until it reaches the cap. Anyone can now tell it from a fresh stamp, by trying to rerandomize it once more and watching the attempt fail. If stamps for one list and anchor are to look alike, they must all have the same room left. So a transaction's depth is, in effect, a function of the list and the anchor. We call it a *rank*, and an operation that takes the transaction from one stamp into another has to raise it. No sequence of such operations can come back to where it started (Theorem 1 and Corollary 2).

What remains is to choose a rank that allows useful operations. Our *capped construction* reads it from the length of the list. Suppose that each transaction has at most 16 *actions* (an action spends or creates one note). A single transaction has rank 5, a list of 2 to 4 has rank 6, a list of 5 to 8 has rank 7, and in general a list of $s$ transactions has rank

```math
6+\lceil\log_2\lceil s/4\rceil\rceil\qquad\text{for }2\le s\le 1{,}800.
```

A proof may verify only proofs of lower rank, and does not show what their ranks were. So in this range, two disjoint lists merge just when their union has a higher rank than both. Lists of 300 and 260 have rank 13, and merge into a list of 560 at rank 14. Lists of 600 and 400 cannot merge, since a list of 1,000 has rank 14 and so does the list of 600. The top ranks, 17 to 20, are kept for the miner, who can therefore put any part of any one stamp into a block, though not always parts of several (Lemma 5).

Reading a level from the statement is the idea behind the *tiers* of [Chase, Kohlweiss, Lysyanskaya and Meiklejohn](https://eprint.iacr.org/2012/506). [Chakraborty et al.](https://eprint.iacr.org/2025/311) describe recursion on strictly lower levels under one setup, and point out the conflict between a depth counter and privacy. We build on both.

**What it gives.** Two honest makers' outputs for one list and anchor are within statistical distance $2^{-114}$, if the circuits are complete and the provers mask as specified, with true randomness (Theorem 6 has the full hypotheses). This is witness indistinguishability for one release, not zero knowledge. For soundness, we write the rank into every hash call of the verifier, so that each rank uses its own slice of BLAKE3's inputs. When one rank's slice is modeled as a random function, proofs of that rank can be extracted (Theorem 9). With correct circuits, 22 extractions in turn yield every witness or a break, such as a hash collision (Theorem 12). Joining these two results is still a heuristic, and one that comes close to assuming soundness, because higher ranks compute the lower slices with real code. So what the cap settles is that extraction ends. The soundness results are for classical attackers.

**What it costs.** A merge in [our prototype](../../code/recursion/bounded-depth-merging) runs in about 0.6 s on a single core and produces a 95 kB stamp, and the proof for a block is 61 kB. The recursive design, in its 81 kB variant, merges in roughly the same time, with a block proof of 60 kB. The true cost is in lost operations: for disjoint lists of such transactions, about six in ten of the pairs of lengths summing to at most 1,800 cannot merge, and a stamp by itself can no longer be cut down or moved to a newer anchor and then passed on.

## 2. Stamps and moves

A *bundle* is a transaction without its proofs. Its *word* is a 32-byte digest of all that must be proved for it. A *statement* $x=(L,a)$ consists of a nonempty list $L$ of distinct words, ordered by transaction id, and an anchor $a$. A *stamp* for $x$ is a string that the algorithm Check accepts, given the bundles.

We consider one branch of the ledger, and order its anchors by the ledger's length. Witnesses at $a$ may use earlier anchors, together with hash paths that place those anchors under $a$. The ledger is divided into *epochs* of many blocks, and one path reaches any earlier anchor of the same or the previous epoch. We call these anchors *in reach*. Paths can be chained, but a bundle names its epoch and validators refuse it after the next.

Tachyon lets [anyone lift, merge and cut proofs](../../goals.md#r26), and [rerandomizes each proof that is released](../../goals.md#r18), that is, handed to strangers. We model this with three operations.

- In a *first release*, someone who holds the witnesses makes a stamp for one word.
- In a *move*, someone who holds stamps for $x_i=(L_i,a_i)$ either refuses, or releases a stamp for $x=(L,a)$ with $L\subseteq\bigcup L_i$ and $a\ge a_i$ for all $i$. With one input, a move is a *lift* if $a$ grows, a *cut* if $L$ shrinks and a *rerandomization* if $x=x_1$. With more inputs it is a *merge*. The move's *type* $(x;x_1,\ldots,x_k)$ lists its output statement and the statements of the distinct stamps that it proves over.
- A *close* is like a move, but its output is a block's one proof. That is never an input, so a close has no type.

The scheme is *sound* if witnesses for each word of an accepted list, or else a break of the hash, can be computed efficiently from the makers' execution. It would be vacuous to ask only that they exist, since hash collisions always do.

Next we say what it means for stamps to look alike, borrowing the name from Chase and colleagues. A scheme has *derivation privacy with error $\delta$* if, for each statement $x$ that has a stamp, there is a distribution $\mathcal D_x$ on its stamps with the following property. Whatever stamps or witnesses an honest maker starts from, its output at $x$, given that it releases one, is within statistical distance $\delta$ of $\mathcal D_x$, even for someone who holds those inputs.

These distributions also let us say which moves a scheme supports. A type is *legal* if the move releases with probability at least $1-\gamma$ on independent inputs drawn from the $`\mathcal D_{x_i}`$.

Last comes depth. A *run* is either one stamp by itself, or a tree of moves that all released, in which each input is a leaf or the output of another move, at the statement that the type lists for it. Closes are not part of runs. In a run, the *generation* of a word is 0 at a leaf. At a move's output, it is 1 plus the word's least generation among the inputs that list it. A scheme has *$`G`$ generations* if generations stay below $G$ in all runs.

## 3. What bounded depth rules out

We consider schemes in which a move proves that its inputs verify. An extractor that follows a word down to its witness must then be ready to open as many moves as the word's generation. So a scheme whose depth is below $G$ has $G$ generations.

This model leaves out proofs that can be changed without being proved again, proofs that are simply forwarded, public data beyond $(L,a)$, and posts to the ledger. It also leaves out other ways of making extraction end. Chakraborty et al., for example, keep the depth unbounded and end extraction with a new assumption, adversarial one-way functions (their Theorems 4 and 6).

Say that a type *carries* a word $w\in L$ from $x'$ if every input that lists $w$ has the statement $x'$. A lift or a cut carries every word that it keeps, and so does a merge of disjoint lists.

**Theorem 1 (rising ranks).** Let a scheme have derivation privacy with error $\delta$, $G$ generations and at most $k$ inputs per type, where $`\gamma+k\delta<1`$. Then there is a map $\rho$ from pairs $(x,w)$ to $`\{0,\ldots,G-1\}`$ such that

```math
\rho(x,w)>\min_{L_i\ni w}\rho(x_i,w)
```

for every legal type $(x;x_1,\ldots,x_k)$ and every $w\in L$. In particular, $\rho$ rises wherever a legal type carries $w$.

The proof feeds a move the deepest stamps there are. They look like any others, so the move cannot always refuse them.

*Proof.* Let $\rho(x,w)$ be the largest generation of $w$ at a stamp for $x$ in any run. Take a legal type and $w\in L$. For each input with $w\in L_i$ and $\rho(x_i,w)>0$, fix the inputs of a move that attains $\rho(x_i,w)$, and draw that move's output afresh and independently, given that it releases. This stamp gives $w$ the generation $\rho(x_i,w)$. Whatever the fixed inputs are, its distribution is within $\delta$ of $`\mathcal D_{x_i}`$. Draw the other inputs from their $`\mathcal D_{x_i}`$, as leaves.

On these inputs the move releases with probability at least $1-\gamma-k\delta>0$. So there is a run in which $w$ has generation $`1+\min_{L_i\ni w}\rho(x_i,w)`$ at a stamp for $x$. ∎

The only test that the proof applies to a stamp is to run one move on it. So computational privacy is enough, if it holds for all inputs against tests of the size of one move, with the other inputs as advice. Privacy on average over the inputs is not enough. A counter that starts at a secret uniform value below $G$ is still within $1/G$ of uniform after one step, and it allows rerandomization.

**Corollary 2.** Under the hypotheses of Theorem 1, let $s$ words have first releases at all the anchors used, and put $g=\lfloor\log_2 s\rfloor$. A *doubling* merges two disjoint lists of the same length into their union, at one anchor.

- (a) No rerandomization is legal, even from several stamps for $x$. A merge from $(L,a)$ to $(L',a)$ and a move back are not both legal if they carry a word in common.
- (b) If all doublings up to length $s$ are legal, then $G>g$. If adding one word at a time is legal up to length $s$, then $G\ge s$.
- (c) If these doublings are legal at each of the anchors $`a_0<\ldots<a_J`$, and so are cuts to one word that also lift from $a_i$ to $`a_{i+1}`$, then $G\ge(J+1)(g+1)$.
- (d) If these doublings are legal at $a_0$, and can be followed by $J$ legal lifts or cuts in a row, then $G\ge g+1+J$.

*Proof.* The moves in (a) would carry a word around a loop, and $\rho$ cannot rise all the way around. In the other cases, a word that stays to the end is carried $g$, $s-1$, $(J+1)g+J$ and $g+J$ times in a row. ∎

It does not help to give the move back a second input, a stamp for the words that leave. That stamp does not list the words that stay, so they are still carried and (a) still applies.

As bounds on maps, (c) and (d) are tight. At anchor $a_i$, the rank $\lfloor\log_2\vert L\vert\rfloor+i(g+1)$ meets (c), and the rank $\lfloor\log_2\vert L\vert\rfloor+i$ meets (d) for lifts. But they are deep. For $s=500$ transactions that live for $J=42$ blocks, they take 387 and 51 generations, where the construction below has 12.

So a design with no public data beyond $(L,a)$ and no posts to the ledger has to give up one of three things.

- It can give up bounded depth. The recursive design does so, with [circuits that verify their own proofs](self-verifying-proof-format.md).
- It can give up moves that prove, or derivation privacy. [The tower design](../systems/tower-specification.md), which stacks four fixed levels of proof, gives up both: its mempools hand on the wallets' own proofs. A visible rank of the maker's choice keeps moves that prove, and rules out fewer of them than our construction does, but loses derivation privacy.
- It can give up some types of move, as we do here.

Once proofs have ranks, which of them can be merged under a given rank, two at a time? Think of a proof of rank $r$ as taking up $2^r$ units of room. Under rank 9 there is room for two proofs of rank 8, or for one of rank 8 and two of rank 7, but not for two of rank 8 and anything else. This is Kraft's inequality.

**Lemma 3 (Kraft test).** Let a *step* make an object from one or two children of lower rank. Objects of ranks $r_1,\ldots,r_m$, with $m\ge 1$, are the leaves of a tree of new steps (repeats allowed) with top rank $r$ if and only if all $`r_i<r`$ and $\sum 2^{r_i}\le 2^r$. In that case $\max(1,m-1)$ steps suffice.

*Proof.* Give object $i$ the weight $2^{r_i}$. By induction, the leaves of a subtree with top rank $j$ weigh at most $2^j$, so the conditions are necessary.

Conversely, let $m\ge 2$ and $r_1\ge r_2\ge\ldots$. The sum of the weights before term $j$ is a multiple of $2^{r_j}$, and so is $2^{r-1}$. Hence the partial sums cannot pass $2^{r-1}$ without meeting it. Split off the longest proper prefix of weight at most $2^{r-1}$. The rest is either one object, or weighs at most $2^r-2^{r-1}$. A part with one object becomes a child of the top step. In a larger part each rank is below $r-1$, so by induction the part fits under a child of rank $r-1$. ∎

A similar count applies to a wallet that keeps proofs about its notes' history and extends them over time (Proposition A, in the appendix). The construction below keeps none.

## 4. The capped construction

### One recursive step

The proof system is [the self-verifying proof format](self-verifying-proof-format.md), with the masks from [the analysis of what one proof hides](../zero-knowledge/proof-cycle-node-hiding.md), at other parameters. Our theorems use it through the hypotheses (C1), (C2) and (M) of section 5, and (C3), (I) and (L) of section 7.

A *registry* fixes the circuits and names them by *ids*, and its *key* is a digest of them all. Their constraints hold calls of BLAKE3's compression function and field arithmetic. They are proved by a public-coin interactive oracle proof (IOP) over $\mathrm{GF}(2^{192})$ with two Reed–Solomon oracles, compiled with Merkle trees and Fiat–Shamir. All wires are committed before any challenge is drawn. The IOP has three parameter sets, or *shapes*: small, large and final. Proofs of the first two shapes are *masked* to hide their witnesses.

The verifier $\mathsf V$ has to run inside a circuit, so it leaves one expensive job undone: it never reads the constraint matrices. These are laid out in one sparse vector $\mathsf M$ of length $2^{44}$, which holds the bit matrices of the compression function and the matrices of every circuit but the block proof's. In place of reading it, $\mathsf V$ outputs two *claims* of the form $\langle\omega,\mathsf M\rangle=\theta$. A recursive step *folds* all the claims of its children into one. The result is an *accumulator*, a claim $\tilde{\mathsf M}(\mathbf z)=\theta$ about the multilinear extension of $\mathsf M$. Check tests claims directly, outside any circuit.

The result of a step is an *object*, a tuple (id, rank, root, accumulator, proof). Its *header digest* $h$ is a hash of the first four fields and the registry's key, and the proof's public input is $(h,\text{id},\text{rank})$. An object has three claims, its accumulator and the two from $\mathsf V$. It is *valid* if its id is registered, $\mathsf V$ accepts and all three claims are true.

The *root* says what the object proves. It is $`H_{\mathrm{rt}}(y,a)`$, where $a$ is an anchor and $y$ is the top of a tree of hashes of two kinds, *pairs* and *chains*, each with its own domain tag. For a *single stamp*, which lists one word, Check takes $y$ to be that word. For a *list stamp*, which lists two or more, and for every block, it takes the end of the chain $y_0=0$, $`y_i=H_{\mathrm{ch}}(y_{i-1},w_i)`$.

A circuit with $k$ children recomputes $h$ for itself and for each child, under one key. It tests that the children's ids are among those that it admits, and runs $\mathsf V$ on each child, up to the claims. It folds their $3k$ claims into its own accumulator, which is a constant if $k=0$. Finally its *application constraints* relate its root to theirs. A child's anchor is equal to the parent's, or lies under it by a hash path (a lift), or is 0.

The masked circuits also have a *simulation trapdoor*, in the manner of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010): a 32-byte preimage of a 64-byte constant frees the root. Whoever found a preimage could forge proofs. But nobody generates one, since the constant is public (in our code, SHAKE256 of a value that names the network). For an ideal hash a preimage exists at all with probability at most $p=2^{-256}$.

### The fold

Given claims $\langle\omega_i,\mathsf M\rangle=\theta_i$ for $`i<3k\le 12`$, a challenge $\beta$ combines them into one, with weights $\omega=\sum\beta^i\omega_i$ and value $\sum\beta^i\theta_i$. Then 44 rounds of sumcheck, at a point $\mathbf z$, reduce this to a final value, which the constraints equate with $\tilde\omega(\mathbf z)\theta$. The pair $(\mathbf z,\theta)$ is the new accumulator.

The accumulator is published. If $\mathbf z$ were simply the list of challenges, anyone could test a guess at the children by recomputing it. So the prover draws secret *pads* $\pi_j$, uniform in the field, and $\mathbf z_j$ is the $`j`$th challenge plus $\pi_j$.

For soundness, the pads must be fixed before the challenges. The fold's first message therefore holds a hiding commitment $(\Lambda,\lambda,d)$ to them. Here $d$ is a hash of random strings $(\eta,\xi)$, and $\eta+\lambda+\Lambda\xi$ is the digest of the pads. The string $\xi$ has 512 bits, each of $d,\eta,\lambda$ has 256, and $\Lambda$ is a random Hankel matrix (one that is constant along antidiagonals). This is a variant of the [Halevi–Micali](https://doi.org/10.1007/3-540-68697-5_16) commitment, as in Definition 19 of [Unruh](https://eprint.iacr.org/2015/361), who notes that Damgård, Pedersen and Pfitzmann found nearly the same one earlier.

### Five rules

Five rules turn this recursion into one of bounded depth.

- *Strict.* A child's rank is lower than its parent's, by any amount, and is hidden, as its id is. Each id keeps to its own range of ranks, its *band*.
- *Tagged.* In each hash call of $\mathsf V$, BLAKE3's counter input holds a marker, the proof's rank and shape, and the call's role and place. The calls for folds, headers and pads have other roles. No other call that the constraints read has the marker.
- *Canonical.* Check computes a stamp's id and rank from its list. Neither is sent.
- *Top.* A block proof is unmasked. Its one child has a fixed id and the rank just below, a rank that never travels over the network.
- *Bound.* A fold's first message holds each child's $h$ and all the values that fix that child's claims.

By *Canonical*, nobody can post a stamp above its list's rank. By *Strict* and *Tagged*, no circuit reads the challenges of its own proof, though it does compute those of its fold. Putting a tag in the counter is our own way of calling the compression function, different from BLAKE3's keyed hash, and we [assume that such calls act as a random oracle](../systems/hash-modes.md).

### Seven circuits

Four circuits let a wallet prove one bundle, two let strangers build lists, and one makes the block proof.

A bundle of $N\ge 1$ actions is split into $c=\lceil N/4\rceil\le 1{,}024$ *groups* of four, and the count $c$ is public. For each group there are two *items* to prove: a ledger item, about its notes, and an authority item, which says that its spends were approved. The bundle's word is made by hashing all its items in pairs, level by level, with an unpaired last value moving up unchanged.

A ledger item rests on a *history proof*, which shows that notes were not spent in past epochs. It reads *epoch trees*, the sorted Merkle trees of those epochs' published values, which are hashed with TurboSHAKE128. Its verifier's calls have a tag of their own. Hypothesis (L) takes it to be the proof H of [the recursive design's inner proofs](../short-proofs/recursive-inner-proofs.md). An authority item rests on $t$ signatures, where the account's threshold $t\le 16$ is not published.

| Id | Shape | Children | Ranks | Application constraints |
|-|-|-|-|-|
| `pay` | small | none | 0 | Prove a ledger item: open the anchor and check the history proof. |
| `sign` | small | none | 0 | Check up to two signatures, and output an *approval record* (message, account, signers) at anchor 0. |
| `join` | small | 2 small | 1–12 | Lift each child. Output one child's tree, or the pair of both. |
| `finish` | small | 1 small | 1–13 | Lift the child and open its tree. Given $t$ distinct signers for one message and account, from up to 8 approval records and one more signature, insert authority items (13 fit). |
| `gather` | large | 4 `finish` | 6–18 | Lift each child. Chain a choice of their words, in any order. |
| `walk` | large | 2 large | 7–19 | Lift each child. Open the last words of both chains, up to 1,800 in all. Output the unopened prefix of one chain, or of neither, followed by any of the opened words, last opened first. |
| `seal` | final | 1 `walk` of rank 19 | 20 | Keep the child's root. There are no masks or pads. |

The `walk` does the merging and cutting. A hash chain opens from its end, like a stack, so a `walk` merges two sorted lists from the back. Given $(w_1,w_3)$ and $(w_2,w_4)$, it opens $w_4$, $w_3$ and $w_2$, and then appends them in reverse to the unopened prefix $(w_1)$. To cut a word, it opens the word and does not append it.

### The rank of a list

A bundle with many groups takes more levels to prove, so it has to count for more. Give it the *width* $u=\max(1,2^{\lceil\log_2 c\rceil}/4)$. A bundle is *narrow* if $u=1$, which means that it has at most four groups, and otherwise it is *wide*. A list with $s_1$ narrow bundles has the *size*

```math
\mu=\lceil s_1/4\rceil+\sum_{u>1}u,
```

where the sum is over its wide bundles. Check assigns ids and ranks as follows.

- A single stamp is a `finish` of rank $5+\log_2 u$.
- A list of 2 to 1,800 words has rank $6+\min(\lceil\log_2\mu\rceil,10)$, and a longer one, of up to 3,600 words, has rank 16. Its stamp is a `gather` if the rank is 6, and otherwise a `walk`.

Ranks 17 to 19 are left for the miner to work in, below the block proof at 20.

![The band of ranks of each of the seven circuits. Single stamps travel as a finish at ranks 5 to 13, lists of 2 to 4 narrow bundles as a gather at rank 6, other lists as a walk at ranks 7 to 16, and block proofs as a seal at rank 20.](figures/bounded-depth-merging-1.svg)

Stamps use ranks 5 to 16, so the construction has $G=12$ generations. An extractor may have to pass through all 21 ranks and then the history proofs, which makes 22 passes.

### What can be built

We have to check that these ranks leave enough room. In the next two lemmas, provers are complete and all lifts are in reach.

**Lemma 4 (bands).** (a) A bundle of one account has a first release, for all $c$ and $t$. (b) From first releases one can make every block, and the stamp for every list of up to 3,600 words, provided that the block or list has at most 4,095 actions, which is [our working limit for one proof](../../conventions.md).

*Proof.* (a) Eight `sign` objects hold $16\ge t-1$ signatures and join at rank 3, as do eight `pay` objects. So a `join` at rank 4 and a `finish` above it prove a subtree of up to 8 groups. For $c\le 8$ this `finish` is the stamp, and we make it at rank $5+\log_2 u$, which is 5 or 6. For $c>8$ there are at most $u/2$ such subtrees, each with its `finish` at rank 5. They join at rank $4+\log_2 u$, under a `finish` that adds nothing.

(b) The stamp for one word is its first release. Otherwise, or for a block, sort the bundles by falling width and gather them in fours. The $`j`$th `gather` fits at rank $6+\log_2 u_j$, where $u_j$ is the width of its first bundle. At most $\lceil s_1/4\rceil$ of them have $u_j=1$, so $\sum u_j\le\mu$. A wide bundle has $c>2u$ and $N>8u$. So a list with $N'\ge s_1$ actions has

```math
\mu\le\frac{s_1+3}{4}+\frac{N'-s_1}{8}=\frac{s_1+N'+6}{8},
```

and hence $\mu\le 2^{10}$. If $\mu=1$, or the block has only one word, one `gather` is enough. Otherwise each $`u_j<\mu`$, and Lemma 3 applies at the list's rank (a `gather` or `walk` may repeat a child). No `walk` opens more words than the list has, so this settles lists of up to 1,800.

Past 1,800 words, halve the list. Each half has $s_1+N'\le 4{,}096$, so it has $\mu\le 2^9$ and rank at most 15. A `walk` of rank 16 opens only the later half and appends it to the earlier. Past 3,600 words, append the last 1,800 at rank 17. For a block, a last `walk` jumps to rank 19. ∎

**Lemma 5 (moves).** (a) A move whose inputs are all list stamps never yields a single stamp. It yields a list stamp of rank $r$ only if their ranks pass the test of Lemma 3 for $r$. The test is sufficient if they list at most 1,800 words in all, counting dropped and repeated ones. Two disjoint lists of the same rank, from 7 to 13, merge in one proof. Single stamps enter a list through a `gather`, which then counts in the test.

(b) One stamp can be closed on any nonempty sublist. So can a family of list stamps with ranks $r_i$, if $\sum 2^{r_i}\le 2^{19}$ and no list, the output included, has more than 900 words.

*Proof.* (a) Below the `seal`, only a `walk` takes children of the large shape, so Lemma 3 applies. Two lists of rank $6+j$, with $1\le j\le 7$, have sizes $\mu,\mu'\in(2^{j-1},2^j]$. Their union has size at least $\mu+\mu'-1>2^j$, and at most 1,024 words.

(b) Up to 1,800 words, one `walk` of rank 19 makes the cut (after a `gather`, for a single stamp). For a longer list, drop the last 1,800 at rank 17, and cut the remaining prefix at rank 18. At rank 19, open the stamp's last 1,800 words again and append the wanted ones to the cut prefix. For a family, use Lemma 3, with each `walk` keeping only words of the output. ∎

Some cases fall outside what these ranks allow. Two lists, each made of two narrow bundles, cannot be merged. There is no stamp for a bundle without actions, nor for certain narrow bundles that spend from several accounts, for instance four accounts with $t=4$ or two with $t=16$. In this setting, the probability $\gamma$ from section 2 is the chance that a prover aborts. It has no useful bound valid for all hashes, because a hash could return only challenges on which the prover stops. When challenges are uniform, Proposition 7(b) of [the analysis of what one proof hides](../zero-knowledge/proof-cycle-node-hiding.md) bounds five of the six stops of a single attempt in the small shape by roughly $2^{-64}$. The sixth, a refusal by the verifier, adds nothing on a valid table, by the completeness lemma cited there. That count does not cover the large shape, in which `gather` and `walk` are proved.

### Parameters

The IOP is the one in sections 2 to 4 of [the proof format](self-verifying-proof-format.md), as for its "narrow" shapes, with two levels. We use that page's letters in the table below, in (M) and in Lemmas 7 and 8. The wires are laid out in $2^b$ blocks, and a hash call takes one block. Level $l$ is given as $(\kappa_l,d_l,t_l,\mathsf g_l)$: the bits folded, the tree height, the queries and the bits of grinding. Its code has length $n_l=t_l2^{d_l}$. The first oracle encodes $R=52$ rows at dimension $k_0=32k$, and $k,r,\mu,m'$ are the parameters of the last level's test.

| Shape | $b$ | Levels | $k,r,\mu,m'$ | $n_0$ | $k_0$ |
|-|-|-|-|-|-|
| small (masked) | 12 | (6, 13, 48, 21), (5, 13, 16, 16) | 496, 101, 16, 10 | 393,216 | 15,872 |
| large (masked) | 13 | (6, 14, 49, 19), (5, 13, 18, 16) | 1024, 179, 32, 11 | 802,816 | 32,768 |
| final | 12 | (6, 14, 37, 21), (5, 14, 13, 21) | 288, 74, 16, 9 | 606,208 | 9,216 |

The small shape is the one called Pool there, and the final shape has the form of Seal. The five indices of $\mathsf M$ take 15, 13, 8, 5 and 3 bits. The second claim of a `seal` is about its own matrices.

A masked proof fills its first 64 blocks, the *zone*, with random values, and adds one random row, called $G$ in these letters. Entries of $G$ pad the prover's messages. A leaf of the first oracle with symbols $\sigma$ holds $(\xi',\sigma+\Lambda'\xi')$, for a fresh 512-bit salt $\xi'$ and a fresh Hankel matrix $\Lambda'$ that is sent with the Merkle root. The large shape has the same zone, extra row, salts and order of pads as Pool. The pads end at position $212+2b$.

## 5. Derivation privacy

A stamp's id, rank and root are fixed by its statement, so only the accumulator and the proof could show how it was made. The fold's pads take care of the first, and the masks take care of the second.

By an *assignment* we always mean one that satisfies the circuit. We use four hypotheses, of which the second is derived below.

- **(C1)** The circuits are complete. Valid children of admitted ids and lower ranks, with a witness for the application constraints, give an assignment for every choice of pads.
- **(C2)** For any compression function, masked proofs made from two assignments for one id and one public input are within statistical distance $\delta_0$, aborts included.
- Provers use true randomness, drawn afresh in each of up to 8 attempts at a proof. The steps before a maker's last masked step, whose objects are not released, do not abort.
- Makers check their inputs, and grind for the least nonces. They keep unreleased objects secret, since these show $t$, and so a bundle has just one maker. One program makes the object of rank 19 and seals it once.

**Theorem 6 (derivation privacy).** Under these hypotheses, two honest makers' outputs for one stamp or one block are within $\delta_1=8(\delta_0+2^{-128})$ for unbounded observers, aborts included. So the construction has derivation privacy with error $\delta=\delta_1/\pi$, if for each statement at which honest makers can release a stamp, one of them does so with probability at least $\pi$.

*Proof.* We read each word with its bundle, since a word fixes its bundle only up to a collision. The id and rank are then fixed by $L$, and the root by $(L,a)$. We first show that the accumulator's point is nearly uniform. In the last fold, pad $j$ enters the challenges up to the $`j`$th only through the commitment $(\Lambda,\lambda,d)$. Draw $\eta,\xi,\Lambda$ first and solve for $\lambda$. Given $d$, the 768 bits $(\eta,\xi)$ keep 512 bits of average min-entropy, and $\eta+\Lambda\xi$ is a universal hash of them. By the leftover hash lemma, $(\Lambda,\lambda,d)$ is within $2^{-129}$ of being independent of the pads. With an independent commitment, challenge $j$ reads only earlier pads, so $\mathbf z$ is uniform. And $\theta=\tilde{\mathsf M}(\mathbf z)$, because the children are valid.

So we can couple the two makers' points $\mathbf z$ to agree except with probability $2^{-128}$. The two assignments given by (C1) then have the same public input. Apply (C2), and add up over the 8 attempts. A block proof is a function of a fresh `walk` of rank 19, so the same bound holds for it. Finally, conditioning on release at worst divides the distance by the larger of the two makers' probabilities of release. Take for $\mathcal D_x$ the output of a maker that releases with probability at least $\pi$. ∎

Only the first claim of the theorem needs the earlier steps not to abort. For derivation privacy, condition on their success. The last masked step then has valid inputs, which the maker has checked, and fresh randomness, so the first claim holds for it whatever those inputs are. The conditioning can only raise the probability of release, and does not change the output given release.

We obtain (C2) by carrying [the analysis of what one proof hides](../zero-knowledge/proof-cycle-node-hiding.md) over to our sizes. This needs the circuits and the prover to be as that page describes.

**(M)** No matrix of a masked circuit has an entry in a column of the zone. The prover computes and stops as in section 3 of that page, at the sizes of its shape: $2^b$ blocks, $2^{b+2}$ constraints, $b+2$ in place of 14 in round N0, $b+8$ rounds in N2, and $t_0$ opened columns. All provers use least nonces, one algorithm for the tail of the proof and one cap on searches. A leaf hash of the first oracle has 256 bits, and reads at most the stored column, its index, the registry, the shape and the rank. In particular it reads neither $\Lambda'$ nor the transcript.

**Lemma 7 (masks).** Assume (M), that the zone, the row $G$, the matrix $\Lambda'$ and the salts are drawn uniformly, and that $7\le b\le 21$, $t_0\le 64$ and $k_0\ge 260$. Then (C2) holds with $\delta_0=\sqrt{2n_0p}$. This is below $2^{-118.2}$ for the small shape and $2^{-117.6}$ for the large one.

*Proof.* In this proof all numbered results, and any letters not defined above, are those of [the same page](../zero-knowledge/proof-cycle-node-hiding.md), which writes $T$ for our $\Lambda'$ and $\delta$ for our $p$. We first check the places where sizes enter. Lemmas 1 to 3 and 4(b) have none. Lemma 5 follows the verifier's running value round by round, for any bit matrices and any number of rounds in N2. There are $63+2(b+8)+37=116+2b$ padded elements, at distinct positions from 97 to $`212+2b<256`$. So the weights $\mathsf G$ are supported there, and on the zone the weights $\mathsf W$ are still supported on positions 64 to 96. The public input lies at positions 256 to 259.

In Theorem 6, the five sets of values are masked by $f_1$, positions 64 to 95, position 96, the pad positions, and the positions below $t_0\le 64$. The last four are disjoint parts of the zone. The tests T3 and T4 are unchanged, and $`(X_j(\omega(t_i)))_{i,j<t_0}`$ is invertible, since the opened points $\omega(t_i)$ are distinct and $\deg X_j=j$. The tail reads only $f_1$, $\mathsf W_1$ and challenges, and the counts in T5 enter no proof. So Theorem 6 and Proposition 7(a) hold at our sizes. Against any *strategy*, that is, any rule for choosing challenges from the messages so far, the trace, the stops and the nonce counts have the same distribution for all assignments with the given public input.

It remains to show that the leaves' digests reveal almost nothing. Fix an assignment. Drawing a salt is the same as drawing the leaf's digest, and then drawing the salt uniformly among those that give it. Let an *ideal* proof draw each digest from the mean distribution of Lemma 3 instead, and the salt by the same rule (uniformly if none fits). Each column is uniform and independent of $\Lambda'$, because position 0 of every row, $G$ included, is a mask and $X_0=1$. Given $\Lambda'$ and the masks, the digests are independent. So the real proof is within relative entropy $n_0p$ of the ideal one.

In the ideal proof, $\Lambda'$ and the digests are independent of the masks, and an opened salt reads only them, its column and new randomness. Tags read only the marker, shape, role, place and public rank, and the transcript starts from the key and the public input. So all the hashing amounts to a strategy, and the ideal proof has the same distribution for both assignments. Pinsker's inequality gives a distance of $\sqrt{n_0p/2}$ on each side. ∎

With $\delta_0=2^{-117.6}$, Theorem 6 gives $`\delta_1<2^{-114}`$. We have no lower bound on $\pi$ that holds for every hash (section 4). If $\pi\ge 1/2$, the theorem gives $`\delta<2^{-113}`$.

These bounds are for one release. For $m$ releases, on statements and valid inputs that are chosen adaptively, changing one at a time gives $m\delta_1$, which is below $2^{-74}$ at $m=2^{40}$. Under the hypotheses of Lemma 7 we can add relative entropies instead, $n_0p$ for the digests and $p$ for the point in each of $8m$ attempts, as in Lemma 8 and Theorem 9 of [the analysis of what one proof hides](../zero-knowledge/proof-cycle-node-hiding.md). That gives $\sqrt{16m(n_0+1)p}$, which [is below](../../code/recursion/bounded-depth-merging/bounds.py) $2^{-116}\sqrt m$, or $2^{-96}$ at $m=2^{40}$.

The guarantee is witness indistinguishability, among the inputs that fit under the rank. It hides the children, their ranks, and any cuts and lifts. It compares makers at one statement only. Short of a collision, a word fixes its bundle's notes, its accounts' keys and, with each key, the threshold $t$. A stamp's id, rank and length do not depend on $t$. But Theorem 6 does not exclude that a stamp shows $t$, or the notes spent, as a function of the statement that is hard to compute. Excluding that takes zero knowledge, which would also need the simulation trapdoor, a pseudorandom function and a heuristic about the trapdoor's constant.

All this is for the construction as specified. Our prototype expands its randomness from a seed, with which privacy is computational and assumes that BLAKE2b is a pseudorandom function. It makes up to 8 attempts, takes least nonces and seals in the program that made the object of rank 19. It tests a step's inputs through the step itself and the Check of its output, and keeping unreleased objects secret is up to whoever runs it. For its circuits (C1) and (M) remain hypotheses. [A test](../../code/recursion/bounded-depth-merging/build/complete.out) finds that no constraint reads the zone, which is the first sentence of (M), and that 500 random steps, over children of random ids, ranks and anchors, all give valid proofs.

Circumstances can still say something about a stamp. New bytes for a statement that no public stamps yield show that their maker holds objects of lower rank. Timing shows the route taken, and an old anchor shows a stamp's age. A maker can mark its own output on purpose. To keep other choices from showing, validators must test a list's order, and policy must fix its anchor. A rank that was read from a freely chosen anchor would show too.

## 6. What is lost, and mempools

Our rank never falls as the list grows, and it ignores the anchor. That is more than Corollary 2 forces, and these are the moves that it costs someone who has only the stamps in question. The [counts](../../code/recursion/bounded-depth-merging/merge_counts.py) are for disjoint lists of narrow bundles.

- *Merges that do not raise the rank.* These are 59% of the unordered pairs of lengths, each at least 2, with a sum of up to 1,800. For sums of up to 500 they are 64%.
- *Most merges that add a carrier.* If a stamp could travel only attached to a transaction, a merger would add a *carrier*, a new bundle of its own that joins the list and whose single stamp is never published. Our list stamps need none and travel alone. With a carrier, the two shares would rise to 78% and 82%. Two lists of the same rank fill the next rank exactly, so of the 43,942 such pairs of lengths at ranks 7 to 13, only seven can take a carrier.
- *Adding one word.* This takes two proofs, and of the lengths from 2 to 1,799 it works at only nine, the powers of two from 4 to 1,024.
- *Merges that open more than 1,800 words* with no rank to spare.
- *Released cuts, lifts and rerandomizations.* With them go a fee bump over a public stamp, and recovering a single stamp for a carrier.

To get the same effect, one needs stamps of lower rank that were kept, or the close, or the first releases. Rebuilding from first releases, as in Lemma 4(b), takes about 0.32 s per payment in blocks of 75 (section 8). Unlike the recursive design, the capped construction has no circuits that merge 64 proofs at once, and no history proofs that a wallet can keep and extend.

**Eleven examples.** The appendix lists eleven scenarios, in each of which a working stamp $W$ is built by merges and then a block takes some of its members. We [compute](../../code/recursion/bounded-depth-merging/merge_cases.py) how many of them work, using only the stamps named in the scenario, when its parts all have the same number of bundles, from 1 to 40. The last three tests take a stamp $W$ as given, however it was made.

| Test | Scenarios that pass, of 11 |
|-|-|
| Every merge that builds $W$ releases | 1 to 6 |
| A stamp for the remaining members can be made from $W$ alone | 0 |
| It can be made from $W$ and the inputs that were kept | 2 to 4, and 3 or 4 more by resending an old stamp |
| The remaining members can be closed from $W$ alone | 11 |

The counts depend on the sizes. If the part called A has up to 1,000 bundles and the others have one each, the first and third counts range from 0 to 3 and from 0 to 5, and each is 0 at more than 960 of those sizes.

**Staying stamps.** So a stamp that loses members to a block cannot be cut and passed on, but a miner can still use it. This suggests a relay policy. Mempools hold each bundle's first release. A stamp that loses members *stays* in the mempool, unannounced and only as an input, as long as at least two of its members, and at least half of them, await mining.

Suppose that relay limits let a block take 500 groups, and let a mempool hold up to 500 stamps of up to 500 words each, with 2,000 words in all. If all bundles are narrow, a stamp of rank $r$ for $s$ words has $`2^{r-6}<2\mu\le(s+3)/2`$. Over all held stamps this sums to less than 1,750, where Lemma 5(b) allows $2^{13}$. So the miner can use them all at once, cutting the departed members unseen, and rebuild the rest of the block by Lemma 4(b).

With wide bundles, or past these limits, the stamps alone may not be enough to close a block. Take three lists of 1,365 narrow bundles, each of rank 15, whose words take turns in the block's order. The two steps at ranks 19 and 18 append at most 3,600 words, so an object of rank at most 17 must already have the first 495 in order. Its children are these stamps, or are made directly from them. But interleaving two of those chains that far down means opening 2,402 words, so among the first 495 words, each child changes from one list to another at most once. Two such children cannot supply words that take turns among three lists.

That block has 4,095 bundles. A bundle publishes at least three values, so the 8,191 values of [our working limit](../../conventions.md) allow only 2,730. A similar example fits within the limit. Take three lists of 2,730 bundles of one action, each of rank 16, and let the block take the first 910 words of each, in turns. A step at rank 17 opens at most the last 1,800 words of a list, so it keeps wanted words from one list only, in its unopened prefix. An object of rank at most 18 therefore has wanted words from at most two lists. So at rank 19 the unopened prefix holds at most two wanted words, and the other 2,728 would have to be opened.

## 7. Soundness

Our extractor works downward, one rank in each *pass*. It starts from a block proof, at rank 20, and recovers an assignment for it from the log of hash queries. That assignment contains a `walk` of rank 19, whose own assignment contains two objects of lower rank. To find the witness for one ledger item, the extractor opens only the child that supplied the item, and so on down, until it reaches the `pay` that proved it. A last pass, numbered $-1$, opens the history proof inside the `pay`.

We prove the two halves of this argument. One pass succeeds, except with small probability, if the hash is ideal on the inputs that its rank uses (Theorem 9). And if all 22 passes succeed, they yield every witness or a break (Theorem 12). The step that joins the halves is a heuristic, which we state after them. Throughout, the registry is fixed and the attacker is given no simulated proofs.

The first half needs a hypothesis on the IOP, and the second needs one on the circuits.

- **(I)** Each prefix of the IOP that ends in a prover's message has a set Bad of challenges, of density at most $\varepsilon$. A decoder that runs in time $\tau$ maps every accepted transcript (oracles included) with true claims and no challenge in Bad to an assignment.
- **(C3)** The circuits are correct: an assignment does what section 4 says, including the five rules. The weights in its fold are the $\omega_i$, which are functions of the fold's first message and the headers.

### The IOP

Hypothesis (I) is round-by-round knowledge soundness. It carries over from [the self-verifying proof format](self-verifying-proof-format.md) once we check our parameters. The decoder takes the points at which the second oracle agrees with a message sent in the clear, corrects the errors there, and then interpolates the first oracle.

**Lemma 8 (round errors).** For the IOP of section 4, any circuit of the three shapes and any public input, (I) holds with $\varepsilon=2^{-132}$. The time $\tau$, counted in products and quotients in $\mathrm{GF}(2^{64})$, is below $2^{36.9}$, $2^{39.5}$ and $2^{35.7}$ for the small, large and final shapes.

*Proof.* Numbered results, rounds and letters in this proof are those of the proof format. We need its Lemma 2 for narrow shapes, and its Theorem 1 for level 0 and the last level. Their proofs use a shape only through the degrees of the rounds, the coding lemmas that they import, and the ranges $\mu\mid k$, $k\le 2^{b-3}\le 2^{m'}$ and $\max(k+r,k^{+})\le 2^{m'}$, where $k^{+}=k+3\mu-1$. The following integers meet the inequalities of those lemmas, as exact arithmetic shows, and have $A\ge k^{+}+r$.

| Shape | Agreement $\mathsf a_0$ | List size $\mathcal J$ | $\mathsf m,\delta_1,\delta_2$ | Agreement $A$ |
|-|-|-|-|-|
| small | 79,159 | 979 | 248, 1234, 390538 | 862 |
| large | 162,332 | 2,270 | 687, 3402, 1564717 | 1,690 |
| final | 75,776 | 258 | 47, 385, 12599 | 547 |

With $q=2^{192}$ and $w=96$, the bad sets have at most the following densities. The last three columns give $-\log_2$ of each, rounded down.

| Rounds | Density | Small | Large | Final |
|-|-|-|-|-|
| before L4, where no degree exceeds $2^{31}$ | $2^{31}\mathcal J/q$ | 151.0 | 149.8 | 152.9 |
| L4 | $(N_0+2\mathcal J)/q$ | 144.6 | 140.1 | 151.4 |
| the seeds | $\epsilon_1$ | 143.7 | 133.7 | 145.2 |
| test 0 | $2^{-\mathsf g_0}\big(((\mathsf a_0-1)/n_0)^{t_0}+(t_0+1)/q\big)$ | 132.00 | 132.00 | 132.00 |
| test 1 | $2^{-\mathsf g_1}\big(((A-1)/n_1)^{t_1}+t_1/q\big)$ | 132.00 | 132.06 | 132.89 |

In all other rounds the density is at most $`(k/\mu+r-1)/q<2^{-184}`$. The time is that of Proposition 1, whose proof is the same at these sizes, with $w_0=55$, 55 and 52. ∎

[A script](../../lean/recursion/bounded-depth-merging/tools/shape_certificates.py) searches for such integers, and for the small shape it finds slightly better ones in L4. The lemma is about the IOP as specified.

These 132 bits per round rest on our own results about Reed–Solomon codes: Theorems 1(b) and 3 of [the polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md), and Lemmas 2 and 5 of [the analysis of folded openings](../short-proofs/folded-tower-openings.md). Published proximity bounds give a weaker guarantee for the same protocol. They count the challenges for which a combination of words is close to the code although the words are not. For the small shape, the count of [Ben-Sasson et al.](https://eprint.iacr.org/2020/654) at half the code's distance gives 31 bits per round. Adding a count that holds up to the larger Johnson radius, such as that of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056), gives 38. Section 4 of the proof format has the comparison.

### One rank

We cannot model all of BLAKE3 as a random oracle, because our circuits compute it. But by *Tagged*, the verifier of each rank has a set of inputs to itself, and we can make just that set ideal.

The compression function runs a block cipher. Its key is the 64-byte message block, and its 512-bit state holds the chaining value, constants, counter, length and flags. The 32-byte *digest* is a balanced function of the result. A *slice* is a set of inputs, and we use these.

- $\mathcal X_r$ is for the calls of $\mathsf V$ at rank $r$.
- $\mathcal Y_r$ is for headers, for pads, and for the folds made by parents of rank $r$.
- $`\mathcal X_{-1}`$, which has no marker, is for history proofs.

For each key, the marked inputs are a fraction $`\nu<2^{-161}`$ of the states. In the model $\mathsf O(\mathcal X)$, a uniform function $f$ answers the queries in the slice $\mathcal X$. An inverse query gets a preimage under $f$ if there is one, and real code answers everything else.

The extractor will follow digests back through the log, so it needs to know where each digest belongs. Inputs that differ only in the counter's byte for extended output form a *site*, and are answered together. A site's *class* is its counter, length and flags, with a bit that says left or right. Its input *names* digests of other classes, as in this table, and an entry of the log *matches* a name if it has that class and that digest.

| Site | What it names |
|-|-|
| A later block of a long input | The block before, through the chaining value |
| A Merkle node | Its left and right children |
| A block of a Merkle root | The block before, and two tree tops |
| The first block of a transcript hash | The hash before, and perhaps a Merkle root |

By inspection, our layout obeys four rules.

- **(T0)** The public input, all messages and all nonces sit on the transcript at places fixed by class. A class fixes the classes that it names. A site's digest is that of its first output.
- **(T1)** The classes can be ordered so that names point downward.
- **(T2)** A site names a class at most once.
- **(T3)** A round's challenges are output bits of its last site.

**Theorem 9 (one rank).** Assume (I) and (T0) to (T3). In $\mathsf O(\mathcal X_r)$, let a machine make $Q$ classical queries, among them those of $\mathsf V$ on any number of valid objects of rank $r\ge 0$. Then its log yields an assignment for each of these objects, in time $\tau$ per object plus lookups, except with probability

```math
Q(\varepsilon+\nu)+Q^2p/2.
```

*Proof.* Answer inverse queries from the log $Z$. This errs with probability at most $Q\nu$, and new sites are then uniform. From a site $z$ that ends a round, follow names in $Z$ back to the public input, and down each Merkle tree by position, reading missing entries as 0. If the chain back to the public input is whole, this gives a prefix of the IOP. Call $Z$ *bad* if a class repeats a digest, or if some $z$ has its challenges in the set Bad of its prefix.

Consider the $`j`$th new site. Each old entry offers it at most one value to match: the entry's digest if their classes are the same (T1), and otherwise one name (T2). If nothing matches, no old prefix changes. The new site's own prefix does not depend on its value (T1), and Bad does not depend on $f$. So the site makes $Z$ bad with probability at most $(j-1)p+\varepsilon$.

If $Z$ is not bad, a name has at most one match. So the prefixes along the chain that $\mathsf V$ hashed are those of one accepted transcript, whose oracles extend what $\mathsf V$ opened. Apply (I). ∎

The machine has no advice that depends on $f$. So it includes every prover whose objects are opened, honest or not, and $Q$ counts their queries too. At $\varepsilon=2^{-132}$ the bound [reaches 1/2](../../code/recursion/bounded-depth-merging/bounds.py) near $Q=2^{127.9}$. For quantum queries we would expect $Q\varepsilon$ to grow to order $Q^2\varepsilon$ ([Chapter 12](../../12-quantum-proofs.md)), which reaches 1 at $Q=2^{66}$ before constants.

A circuit only folds its children's claims, so we also need to know that a false claim cannot vanish there. A *bad fold* is a fold's transcript that passes its tests, with headers and pads opened, and has a false claim but a true accumulator.

**Lemma 10 (folds).** Assume (T0) to (T3). In $\mathsf O(\mathcal Y_r)$, the log of $Q$ classical queries holds a bad fold of rank $r$ with probability at most $Q(2^{-188}+\nu)+Q^2p$.

*Proof.* With the claims and pads fixed, the running claim stays false unless $\beta$ is one of 11 roots or some $\mathbf z_j$ is one of 2. A pad only shifts these roots, so they give sets Bad of density below $2^{-188}$. While a header or the pads are unopened in the log, take Bad to be empty. The hashes of headers end in one class and those of pads in another, and a site holds at most one $h$, so the layout rules apply. The one difference is that the name of the pads' digest is computed from a prefix. So an old entry offers two values to match in place of one, and the rest is as in Theorem 9. ∎

This bound reaches 1/2 near $Q=2^{127.5}$.

### Following an item down

The circuits above rank 0 mostly rearrange hashes: they open pairs and chains, and hash the pieces into new ones. Without a collision or a preimage of 0, this cannot put an item into a tree. An item in a parent's tree was therefore in a child's tree, or the parent added it and had to justify it.

To make this exact, let $\mathcal C$ be a set of correct evaluations of whole hashes, each under its domain tag and outside all the slices $\mathcal X_j$. It is *clean* if no two of them share a digest and none gives 0. A value $v$ is *below* $y$ if $v=y$, or if $y$ is the value of a pair or chain hash in $\mathcal C$ and $v$ is below one of its arguments. An *atom*, such as an item or an approval record, is the value of a hash in $\mathcal C$ under any other tag.

**Lemma 11 (path).** Let $\mathcal C$ be clean. Let $y$ be obtained from values $y_i$, atoms $v_j$ and 0 by hashing two values or opening one, any number of times, through pair or chain hashes in $\mathcal C$. Then an atom $v$ below $y$ is below some $y_i$, or is some $v_j$.

*Proof.* Suppose not, and call a value *clear* if $v$ is not below it. The $y_i$ are clear. So are 0 and the $v_j$, which differ from $v$ and are not the value of any pair or chain hash. The arguments of a clear value are clear. A hash of clear values differs from $v$ by its tag and has only one opening in $\mathcal C$, so it is clear too. Hence $y$ is clear, which is a contradiction. ∎

By (C3), the application constraints have this form, if we read the output of a `walk` as built up from its unopened prefix.

The extractor keeps a list of what it is still looking for. An *aim* $(y,a,v)$ has an atom $v$ below $y$, with the hash $`H_{\mathrm{rt}}(y,a)`$ in $\mathcal C$. An object with this root *backs* the aim. A *break* is an unclean $\mathcal C$, a preimage of the simulation trapdoor's constant, or a bad fold.

**Theorem 12 (descent).** Assume (C3), and take accepted blocks or stamps with $n$ groups in all. There is an extractor that, in each pass $r=20,\ldots,0$, asks for assignments for at most $9n$ valid objects of rank $r$, and in pass $-1$ asks the same for history proofs. If it is given them all, it computes a break or witnesses for every item. After pass $r\ge 0$, nothing that remains to be checked uses a slice $\mathcal X_j$ with $j\ge r$.

*Proof.* Start $\mathcal C$ with the hashes that Check computes for items, roots and headers. Validators hash roots from items, so each item has an aim that is backed by its block proof or stamp. Give an aim weight 8 if its atom is an authority item and 1 otherwise, for a total of $9n$. In pass $r$, ask for assignments for the backers of rank $r$, and add to $\mathcal C$ the hashes outside the $\mathcal X_j$ that their constraints read. Assume that no break appears, now or later. Then no assignment holds a preimage of the trapdoor's constant, so none has its root freed from the application constraints.

An assignment's header is that of its object, since both hash to $h$. So its root is hashed from the aim's $y$ and $a$ (a `seal` simply keeps its child's root). Its children have admitted ids and lower ranks, and pass $\mathsf V$ with the real hash. Their claims fold to a true accumulator, so they are valid. By Lemma 11 there are two cases.

- The atom is below one child's tree. Then the aim passes to that child, whose anchor is equal, lifted or 0. No ledger item lies under the anchor 0, since a `pay` or a lift would show 0 as a digest.
- The atom is added here. At rank 0, the assignment holds its witnesses. Otherwise it is an authority item, added by a `finish` on up to 8 approval records, and these become aims backed by the child.

In neither case does the total weight grow. The last claim follows from *Strict*, *Tagged* and *Bound*. ∎

Following paths keeps the work in proportion to the ledger. The full tree under one block proof can have about $2^{20}$ objects, however few transactions the block holds. For a block with $n$ groups, the extractor opens fewer than $2^{14}$ objects of the large shape, since a `walk` has two children and no object lies below another of its rank. It opens at most $14\cdot 9n$ of the small shape, and at most $n$ history proofs, one for each ledger item. With the times of Lemma 8, and [fewer than $2^{42}$ products](../short-proofs/recursive-inner-proofs.md) for a history proof, decoding [takes](../../code/recursion/bounded-depth-merging/bounds.py) fewer than $2^{55}$ products for $n=910$ and $2^{57}$ for $n=4{,}095$, plus lookups. Lemma 13 below opens every block of the chain, so for a year of 75-second blocks with 910 groups the bound is $2^{74}$. A reduction to a break pays this on top of the attacker's time.

### From items to the ledger

Witnesses for items are what [the recursive design's ledger](../systems/recursive-pruned-ledger.md) needs. Its Theorems 8 and 9 treat one branch, with an ideal transparent pool (Zcash's public coins), and another page [restates them with their hypotheses](../systems/recursive-safety-statements.md). Given witnesses, they rule out inflation up to a collision or a preimage of 0, in BLAKE3 or TurboSHAKE128, and theft up to these or a forgery, of a signature or of a signing device's MAC. For headers, BLAKE3 here means our tagged calls.

To use those theorems, we assume that our items mean what theirs do. The letters and rules in this subsection are those of that ledger and of [the base ledger](../systems/hash-signature-ledger.md) that it extends.

**(L)** The ledger has $C=4$, $\mathrm{thr}=t$ and one row of rules, of mode Cy with $\lambda=16$, $K=2^{14}$ and no cache steps. The history proof is H of [the inner proofs](../short-proofs/recursive-inner-proofs.md), at its shape and on its calls, with the nullifier function $\varphi$, the epoch trees and their records as in section 2 there. Chain state, anchors, mints and lifts are as in section 2 of the recursive design's ledger, at a lag that the base ledger's inequalities allow. Our bundles are its versions, our ledger and authority items are its $\mathsf v_j$ and $\mathsf s_j$, and our approval records are its words $`\mathrm{ok}=H_{\mathrm{ok}}(\mathrm{need},\mathrm{set},\mathrm{msg},\mathrm{avk})`$.

Validators apply that ledger's rules, except that in place of N5′ they run Check on the block proof at an anchor $`\mathrm{an}_\ell`$. Rule N2 reads this $\ell$, and $\mathcal C$ holds the validators' hashes of items, roots and headers. Unless $\mathcal C$ is unclean, the application constraints of an assignment add atoms only as follows, by hashes in $\mathcal C$. Here a *slot* holds a key and a signature, and it is *seated* if a Merkle path puts that key at a *seat*, a position in the account's list of keys.

- (i) A `pay` adds $\mathsf v$ on a witness for V1 to V7 at its anchor. The statement of its history proof holds $\mathrm{hist}$ and eight bits $`\mathrm{on}_i`$, one for each *port* through which that proof shares values with the `pay`. Each spend with $`b<e`$ has a port with $`\mathrm{on}_i=1`$, the spend's $\chi$, and $`\mathrm{lo}_i\le b`$.
- (ii) A `sign` opens $\mathrm{avk}$, with $\mathrm{thr}\ge 1$. It adds $\mathrm{ok}$ only if $0\le\mathrm{thr}-\mathrm{need}\le 2$ over the integers, and on that many seated slots, signed on $\mathrm{msg}$, at distinct seats in $\mathrm{set}$.
- (iii) A `finish` takes from its child's tree up to 8 words $`\mathrm{ok}_i`$ for one $\mathrm{msg}$ and $\mathrm{avk}$, with disjoint $`\mathrm{set}_i`$. It has $\sigma'\le 1$ slots of its own, seated under $\mathrm{avk}$ and signed on $\mathrm{msg}$, at seats outside these sets. It adds $\mathsf s_j$, on a witness for S1 and S2 with this $\mathrm{avk}$ and $\mathrm{msg}$, only if some $`\mathrm{need}_i>\mathrm{thr}`$ or $`\sigma'+\sum(\mathrm{thr}-\mathrm{need}_i)=\mathrm{thr}`$, for the $\mathrm{thr}$ under $\mathrm{avk}$. (A `finish` need not test that $`\mathrm{need}_i\le\mathrm{thr}`$, which (ii) ensures.) If it takes no $`\mathrm{ok}_i`$, it opens $\mathrm{avk}$ with $\mathrm{thr}\ge 1$.

The rule N5′ that we replaced asks for a *derivation* of the block's root, a list of steps with their witnesses. We can rebuild one from the paths that the extractor followed.

**Lemma 13 (ledger).** Assume (C3) and (L). From all the assignments that Theorem 12 asks for on the blocks of an accepted chain, a fixed program computes either a break, or for each block a derivation by which it meets N5′. The derivation has at most 21 steps per item and one more. So Theorems 8 and 9 and Corollary 5 of [the recursive design's ledger](../systems/recursive-pruned-ledger.md) hold for the chain, under their hypotheses, up to a break on a list of hashes that also holds $\mathcal C$, the hashes of these steps and those of the history proofs' assignments.

*Proof.* Assume that there is no break, and let $a$ be the block's anchor.

*Ledger items.* The aim of $\mathsf v$ passes through at most 20 children, at equal or lifted anchors, to the object that adds it. By the tags and (L), this is a `pay`. By Lemma 1 of [the inner proofs](../short-proofs/recursive-inner-proofs.md), the assignment of its history proof holds, for each port in use, a run of reads down from $\mathrm{hist}$. By N3 and V6 the $\chi$ of a group differ, so the runs share no line and hold at most $K$ reads. These runs are the sweeps of V8, and section 2 of the inner proofs gives the ledger's property (R) for them. So (i) is a pay step. Each lift, read upward, is a mix step on one child, which outputs $`H_{\mathrm{it}}`$ of $\mathsf v$ and the later anchor. The last of these anchors is $a$.

*Authority items.* The aim of $\mathsf s_j$ ends at a `finish`, and the aims of its $`\mathrm{ok}_i`$ end at `sign` objects. As $\mathcal C$ is clean, each $`\mathrm{ok}_i`$ has the same arguments in both assignments, and $\mathrm{avk}$ opens in only one way. By (ii), each $`\mathrm{need}_i\le\mathrm{thr}`$. So (ii) and (iii) give $\mathrm{thr}\ge 1$ seated slots, signed on $\mathrm{msg}$, at distinct seats among the 16. A mix step without children starts from $(\mathrm{thr},\emptyset)$ and adds these slots. It takes $\mathrm{ok}$ with $\mathrm{need}=0$, then takes $\mathsf s_j$, and outputs $`H_{\mathrm{it}}(\mathsf s_j,a)`$.

*The root.* A last mix step has all the items at $a$ as its children. It takes the joins that the ledger's validators compute, and outputs their root. ∎

Hypothesis (L) also gives pass $-1$ its counterpart of Theorem 9. Let $`\mathcal X_{-1}`$ be the states with the constants, length, flags and tag constant of H. These are BLAKE3 calls under public keys, and we assume that they too act as a random oracle. Then $`\mathsf O(\mathcal X_{-1})`$ is the compression model in section 4 of [the inner proofs](../short-proofs/recursive-inner-proofs.md). By Theorems 1 and 2 there, a log of $Q$ classical queries yields an assignment for each history proof that is accepted on logged calls, except with probability $Q(2^{-160}+2^{-208})+Q^2p/2$.

### The heuristic step

Each pass reads a log once and never rewinds, so it is tempting to run the passes in turn and add up their errors. But Theorem 9 extracts a `walk` of rank 19 that verifies under a random function, and the `walk` that we find inside a block proof verifies under BLAKE3, because that is what the circuit computes. The same happens at every lower rank, and for the history proof inside a `pay`. Our bounds hold in different models, and their sum is not a bound on any probability. The obstacle is a general one: [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show that in the random-oracle model, no succinct argument handles all computations that query the oracle. [Hall-Andersen and Nielsen](https://eprint.iacr.org/2022/542) show that the model alone does not give incrementally verifiable computation, under extra conditions such as zero knowledge.

So we assume that real proofs can be decoded, pass after pass. As the hash is a fixed function, we follow [Rogaway](https://eprint.iacr.org/2006/281) and speak of *explicit* machines, those that someone can write down. The heuristic can take two forms, each up to a loss that we do not quantify.

- *Extraction.* An explicit machine with signing oracles has an explicit extension that also supplies the assignments. Its interaction and output have the same distribution, and it takes the machine's time plus an overhead.
- *Plain games.* A machine *wins at pass $r$* if it shows three things: a chain that inflates the supply and passes every rule except perhaps the check of its block proofs, the assignments for the earlier passes, and a valid backer of rank at most $r$ for every remaining aim. (At pass $-1$, history proofs take the place of backers.) The assumption is that if an explicit machine wins with the real hash, then some explicit machine wins in $\mathsf O(\mathcal X_r)$.

The first form feeds Theorem 12 directly. In the second, an accepted chain that inflates the supply is a win at pass 20, with its block proofs as the backers. From a win at pass $r\ge 0$, the assumption takes us to $\mathsf O(\mathcal X_r)$, where Theorem 9 does the pass. By the last claim of Theorem 12, nothing left to check uses that slice, so the result is a break or a win at the next pass with the real hash. Pass $-1$ uses its counterpart of Theorem 9, and leaves us with all the assignments. The proof of Lemma 13 reads these and never checks a block proof, so it turns the inflation into a break. This form ties no witness to the attacker's own proofs.

That real folds are rarely bad is one more such step at each of the 20 ranks that fold, which makes 42 steps in all. The losses compound over the passes, and the attacker can make us use all 22.

Both forms come close to assuming their conclusion. If nobody can forge faster than a birthday search, then the second holds automatically, since such a search wins in $\mathsf O(\mathcal X_r)$ too. The first then holds as well, for machines that publish only forgeries. It also has limits. We expect it to fail for a machine that has collisions wired in or obfuscates its hashing, and [Fiore and Nitulescu](https://eprint.iacr.org/2016/112) construct signature schemes whose signing oracles rule out extraction (their Theorem 3). What Theorem 12 and Lemma 13 add to the assumption is that it is needed only for a fixed number of passes, each on at most $9n$ proofs, after which the ledger's theorems apply.

Nor do we have a theorem that excludes attacks on Fiat–Shamir like those of [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118), in which a circuit computes its own challenges. They suggest making circuits too weak to compute the hash, for instance by committing to intermediate values so as to reduce the depth. Our circuits must compute the hash, but we do commit to all wires, except those of the history proof, and we have the tags. (A prover can still give an unused hash call the tag of the proof's own rank, but no constraint reads the result.) Whether any of these measures is enough is open.

### What the ranks buy

The ranks give the argument an end, and do not add bits to it. The recursive design has its own counterpart of Theorem 9 (Theorem 3 of [the proof format](self-verifying-proof-format.md)). But its circuits check their children on the very slice that was just made ideal, and with the real hash we have no proof that its descent ends. Here, once a pass is over, nothing that remains to be checked uses its slice.

There is another way to make the descent end. [Chiesa, Guan, Samocha and Yogev](https://eprint.iacr.org/2023/1646) analyze recursion with extractors that never rewind (their sections 2.3 and 2.4). They work with what we call a *twin* of the scheme, in which a proof carries the list of its circuit's hash calls and the verifier checks them against the oracle. The twin is not succinct, and a single heuristic step leads from it to the real scheme. The recursive design folds, which puts it outside their setting. Theorem 1 of [our study of its twins](proof-cycle-twins.md) shows that, under further hypotheses, its descent does end in such twins, with one classical random oracle.

## 8. Measurements and Lean

### Costs

[The prototype](../../code/recursion/bounded-depth-merging) has all seven circuits, with the ledger's constraints, and runs on the test ledger of the recursive design. The table compares it with the 81 kB variant of that design. [The times](../../code/recursion/bounded-depth-merging/build/times.out) are medians on one core of a Xeon 8488C, for payments with two inputs and two outputs. They move by about a tenth from one run to the next.

| | Capped | Recursive |
|-|-|-|
| Wallet's proving, before the user approves | 0.27 s | 0.31 s |
| Wallet's proving, after the user approves | 0.28 s | 0.30 s |
| Merging lists of 4 and 2 words | 0.64 s | 0.66 s |
| Cutting and closing | 0.93 s | 0.58 s |
| Block proof from first releases, in a block of 1 payment | 1.52 s | 0.59 s |
| The same, per payment, in a block of 10 | 0.34 s | 0.36 s |
| The same, per payment, in a block of 75 | 0.32 s | 0.36 s |
| The same, with [circuits that merge 64 proofs at once](self-verifying-proof-format.md) | | 0.052 s |
| Check, including the claims | 5 ms | 9 ms |
| Single stamp | 81 kB | 81 kB |
| List stamp | 95 kB | 81 kB |
| Block proof | 61 kB | 60 kB |

The cap makes little difference to the wallet's time or to one merge. Closing takes longer, a block of one payment costs about 2.6 times as much, and large blocks miss the circuits that merge 64 proofs. At the rates for blocks of 75, rebuilding 910 payments from first releases costs the miner, or unpaid strangers, about 290 core-seconds for each 75-second block, against 47 with those circuits.

The wallet's times are for one group and one signer, and leave out the device's signing. A threshold of $t=2$ adds about 0.6 s, and $t=16$ adds 16 proofs before the last signer approves. After that approval, one proof serves up to 13 groups.

In both columns the notes spent are new, so the history proof has nothing to read. On its own, on the same processor, [that proof takes](../../code/short-proofs/recursive-inner-proofs/times.out) 0.01 s when empty, 0.06 s for two notes held for a year, 0.6 s for two held for ten years and 3.7 s when full. A capped wallet keeps no such proofs, so each group pays for the whole age of its notes.

We ran the prototype at [the edges](../../code/recursion/bounded-depth-merging/build/edges.out) of Lemmas 4 and 5. It made first releases at thresholds 1, 2, 9 and 16, and for bundles of up to 1,024 groups. It doubled a list eight times to 1,024 words, closed every third word of a list of 3,600, which it refused to cut for release, and closed a list of 4,095. The long lists there were synthetic stamps, made by giving the simulation trapdoor a test constant with a known preimage. [A run](../../code/recursion/bounded-depth-merging/build/block.out) without that shortcut merged, cut and closed 910 payments. The prototype also [refuses](../../code/recursion/bounded-depth-merging/build/rules.out) objects that break the rank rules or the ledger's, and tries out the masks and a simplified decoder. Without any proofs, [a search](../../code/recursion/bounded-depth-merging/rank_tests.py) tests Lemmas 3, 4(b) and 5 and Proposition A.

### Lean

[The Lean proofs](../../lean/recursion/bounded-depth-merging), whose README lists the theorems by name, cover three parts of this page.

- *Ranks.* They check Corollary 2 for ranks that depend on the length and the anchor (apart from $G\ge s$), the test of Lemma 3, the weights in Lemma 4(b) up to 3,600 words and in Lemma 5(a), the count of trees in Proposition A, and staying stamps in one mempool.
- *One rank.* They derive (I) with its 132 bits, and prove versions of Theorem 9 and Lemma 10, the latter with $2^{-152}$ in place of $2^{-188}$ (`step_r`, `step_all`, `fold_rare`). There the whole cipher is ideal, $Q\le 2^{131}$, and running time is not modeled.
- *Paths.* They prove Lemma 11 for the application constraints, and derive (C3), up to a break, from a mechanical check of the circuits, run as compiled code, for an assignment read with its unused hash calls switched off.

The theorem `cap_end` goes all the way from the bytes of the blocks to the safety of the ledger. It has four hypotheses.

1. The seven circuits pass the mechanical check.
2. Lean's validator accepts the blocks, and no id of a transparent input, and no id of a mint (a note made in public), occurs twice.
3. Lean's verifier accepts each block proof.
4. At each rank we are given a log from which assignments can be decoded, and which holds the verifier's calls on the block proofs and on every child of the assignments opened so far. We are given one more such log for the history proofs. (Lean opens every child, where Theorem 12 follows paths.)

It proves that the chain is safe up to a forged signature (on one branch, with fixed parameters and with signing devices that keep to their rules), or else exhibits a collision in BLAKE3 or in TurboSHAKE128 (the hash of the epoch trees), a preimage of 0, a preimage of the simulation trapdoor's constant or a bad fold. In the theorem the devices are given their accounts, so the MAC that enrolls an account plays no part.

The first three hypotheses hold together on a test chain from the prototype. In [a run](../../code/recursion/bounded-depth-merging/build/lean.out) of the compiled Lean programs, the prototype's circuit files pass the check, and fail it when any of seven sampled constraints is removed. So a use of the theorem on these files also trusts Lean's compiler and runtime. The validator accepts the chain, of 4,617 blocks over two epochs, with a stand-in for the transparent pool. Six of the blocks hold bundles, and so need proofs, and the verifier accepts those and refuses altered ones. That the attacker's run supplies the logs of the fourth hypothesis is the heuristic step, assumed once for each of the 22 passes. It is assumed for the whole tree under each block proof, which asks more than the $9n$ proofs per pass of Theorem 12.

The logs must be ones that somebody can produce. Lean ties a log to BLAKE3 only on the verifier's calls, and leaves its other entries free. Because collisions exist, we expect every accepted block proof to admit some suitable log that names an assignment holding a collision. Hence the theorem constrains an attacker only under the assumption that the attacker's calls, together with an efficient extractor's, form such logs.

The theorem would hold for any assignments handed to it, so it uses the ranks only through *Strict*. It repeats the bounds for one rank, which say something only for $Q$ below about $2^{128}$, but it gives no overall probability or extraction cost. It is about Lean's model of the verifier. That the prototype's verifier agrees with this model, or with the IOP of Lemma 8, is tested by the runs above and not proved. Theorem 1, section 5, the model with only one slice ideal, and Theorem 12 and Lemma 13 as stated are argued on paper.

## 9. Related work

The closest work is the tiered construction of [Chase, Kohlweiss, Lysyanskaya and Meiklejohn](https://eprint.iacr.org/2012/506) (their section 3.1 and Figure 2). A proof's tier is read from its instance, each tier verifies the one below, and each has its own setup. They get derivation privacy from witness indistinguishability (their Theorem 3.2), and our rule *Canonical* and Theorem 6 follow the same pattern. [Chakraborty et al.](https://eprint.iacr.org/2025/311) give a construction with one setup, in which a single proof merges children of any lower levels, as under our rule *Strict* (their Figure 8 and Theorems 9 and 11). There the level is sent with the proof. They also study fast extraction, and their introduction explains both why a depth counter conflicts with privacy and why a descent without one need not end.

Chakraborty et al. find the visible counter already implicit in the work of [Boneh, Segev and Waters](https://eprint.iacr.org/2011/311) on homomorphic encryption. There a bound on the number of steps is fixed in advance, and each level has its own argument system and reference string (their section 4), or the arguments form a tree of logarithmic depth (their section 5). That paper leaves unlinkability open.

Recursion to constant depth is proved secure by Chase and colleagues (their Theorem 3.3), by [Bitansky, Canetti, Chiesa and Tromer](https://eprint.iacr.org/2012/095) (their Theorem 6.1) and, with accumulation, by [Bünz, Chiesa, Mishra and Spooner](https://eprint.iacr.org/2020/499) (their Theorem 5.2). We meet only the condition on depth in these theorems, which also assume a SNARK with a setup and an extractor, and in the last case an accumulation scheme. Bitansky and colleagues also keep a visible level within one predicate (their Construction 8.2).

[Brakerski, Farber Brodsky, Paneth and Solomon](https://eprint.iacr.org/2026/678) merge proofs under a weight that is read from the instance and must rise at each merge (their Definition 3.1), much as our rank does. Like our Theorem 12, their security proof and that of [Devadas, Goyal, Kalai and Vaikuntanathan](https://eprint.iacr.org/2022/1236) (their Theorem 6.4) avoid opening the whole tree of merges, by paying only for its depth or by following one path. [Goyal](https://eprint.iacr.org/2024/737) cuts a batch proof down to a subset in a way that hides the deleted instances. The proof of our Theorem 9 follows [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834), who treat one instance (their section 8.5).

## Appendix

### The eleven scenarios

Each letter stands for $m$ narrow bundles, with $m=1,\ldots,40$. A string of letters is an input stamp, and a pair of parentheses is a merge. Inputs and earlier stamps are kept, except in scenario 8.

| Scenario | How $W$ is built | The block takes |
|-|-|-|
| 1 | ((A X) Y) | X |
| 2 | (((A X) Y) Z) | XYZ |
| 3 | (A (GX Y)) | GXY |
| 4 | (A (GX Y)) | X |
| 5 | ((A X) Y) | XY |
| 6 | (A (GX YZ)) | GX |
| 7 | (A GXYZ) | X |
| 8 | ((((A X) Y) Z) U) | YZ |
| 9, a carrier's own stamp | (A GXYZ) | AXYZ |
| 10, an overlap | (AXY GYZ) | nothing |
| 11 | (((AXY ZG) (TU NP)) QR) | XZTNQ |

### Proofs that a wallet keeps

A wallet might prove, for one span of time after another, that its notes stayed unspent, and merge these proofs as it goes. By Lemma 3, rank 12 has room for 4,096 of them. But a wallet that keeps just one proof raises its rank at every merge, and so covers only 13 spans. With two kept proofs it can cover 79, and with three, 299. The count is that of the egg-drop puzzle.

**Proposition A (kept proofs).** Let leaves of rank 0 arrive in turn and be combined by steps as in Lemma 3, without old leaves being remade. If at most $m$ objects are kept between arrivals, then an object of rank at most $r$ covers at most

```math
\sum_{i\le m}\binom{r}{i}
```

leaves. This bound is met, and in such a way that after each arrival an object of rank at most $r$ for all the leaves so far can be made, though not kept.

*Proof.* Take a spanning tree of the steps behind the object, and at each node put on the left the child that has the node's earliest leaf. Where the path to a leaf turns right, the node is younger than that leaf, and its left subtree holds an older leaf. So some object of that subtree was being kept when the leaf arrived. These subtrees are disjoint, so a path has at most $m$ right turns. The largest number of leaves in such a tree obeys $F(r,m)=F(r-1,m)+F(r-1,m-1)$ with $F(0,m)=F(r,0)=1$, and the sum solves this recurrence.

To meet the bound, build the largest tree from the left, making each node as soon as its children exist. The objects kept are the left siblings along the path to the next leaf. Joined from the bottom up, they stay within rank $r$. ∎

Arranging a long computation as a shallow tree is the depth reduction of [Bitansky, Canetti, Chiesa and Tromer](https://eprint.iacr.org/2012/095) (their section 8.1), and [Campanelli, Fiore and Pancholi](https://eprint.iacr.org/2025/1413) use a similar idea to boost the depth of incremental proofs (their Theorem 6). [Döttling, Lai and Malavolta](https://eprint.iacr.org/2019/650) keep the left siblings in the same way in their incremental proofs of sequential work (their section 1.3).

### Resetting a rank through the ledger

The model of section 3 leaves out posts to the ledger, and these suggest a way around Theorem 1. Let a block record, under a reserved mark, a salted digest of each list that its last merge took in, dropped words included. Someone who holds such a list and its salt could then prove a sublist afresh at a low rank, by opening the digest. The extractor would find the witnesses under the earlier block, by induction on the height, with no extra passes. Lean checks this induction for a variant without folds (`grounding`), in a symbolic model with injective hashes, assuming that proofs decode and that no other value in a block has the marked form. Whether this would save any work is open.
