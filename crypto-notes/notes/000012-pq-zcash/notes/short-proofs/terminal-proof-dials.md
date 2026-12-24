# Trimming the terminal while keeping its analysis

This page continues [our short hash-based block proof](recursive-backend-block-proof.md), the *terminal*. A terminal covers a block of payments in 14 to 24 kB by stacking two or three *layers*. Each layer but the last sends only digests of its Merkle trees and long messages, and the next layer proves that they open. At that size every digest counts, and this page collects the savings that leave the analysis standing.

There are many, because the analysis asks for little. It needs a lie to leave a nonzero polynomial of low degree in the next challenge, and it needs each digest to lead back to one hash query. It does not mind how a digest travels. The prover may search for digests with zero bits that need not be sent, or sort a tree so that siblings differ by little, as long as the verifier restores and checks all 256 bits. The first costs nothing in our bound, and the second about a third of a bit.

Two results need arguments of their own. Lemma Mix lets a layer replace the digests of its middle rounds with shorter seeds. Theorem B′ improves our fallback analysis, which bounds counterfeiting and asks only that the lower layers' hash resist collisions. By decoding with errors, it raises one terminal's bound from 57.1 to 60.5 bits, where treating that hash as a random oracle gives about 128 for each layer.

The proofs are for classical attackers, and Section 6 offers a conjecture about quantum ones.

## 0. The setting, and the options side by side

Results numbered without a link are those of [the terminal page](recursive-backend-block-proof.md), except Lemma 9′, which we prove in Section 1. Theorem B and Lemmas HT, I, SG and Sx are in [its companion](../recursion/terminal-proof-joins.md). These pages put the terminal on three back ends, which aggregate the wallets' proofs: the *tower* does it in batches, the *ranked merges* in four levels, and the *cycle* by unbounded recursion.

**Layers.** The *program layer* proves a program that verifies the back end's last proofs. Above it come an optional *hidden Keccak layer* and the *last layer*, each of which proves the Keccak calls that verify the layer below. All but the last are called *hidden*. The program layer may be *masked*, so that its openings say nothing about its witness.

In every layer, the prover P encodes a table as Reed–Solomon rows, and commits to the columns in Merkle trees whose roots are hashed into a *crown*. The verifier V draws a long *sample*, and P's answer $y$ singles out one table. A *front* of sumcheck-like rounds then reduces the statement to a linear claim on that table. The front's first challenge is $\tau$, and its claim is folded down to a message $y'$. Finally V draws projections $\gamma$, P responds, and V checks the response at a few columns. The sample and these last two rounds are [the projected-quotient test](projected-quotient-testing.md), which checks the long answer through a short random projection of its quotient.

Each round has a bad challenge with probability at most $2^{-132}$ per query. Rounds reach that by grinding: a challenge *ground* by $g$ bits counts only if $g$ further bits of the hash are zero.

**Hashes.** The challenges and the last layer's tree come from $\mathrm{G}$, which is BLAKE2b and which no circuit computes. Hidden layers commit with SHAKE128, which the next layer does compute. So we idealize one layer's tagged inputs, its *slice*, at a time, and call each such use of the random-oracle heuristic a *heuristic step*.

The extractor reads a proof from the log of queries. A query's tag gives it a *class*, such as a place in a tree, and the query *names* the digests in its input. The *walk* from a query follows these names down through the log. A new answer *clashes* if it equals a digest or name of its class that is already there. If each old query offers at most $j$ values to clash with, then by Theorem 4 a step loses about

```math
C2^{-132}+jC^22^{-257}
```

against $C$ queries. On this page, *bits* are $\log_2$ of the number of queries at which a bound reaches 1. A plain layer has $j=1$, and so 128.4 bits.

**The options.** The table gives the bits of one step with its slice ideal, and says whether the fallback, Theorem B, applies.

| Option | Section | Bits | Theorem B | Not covered together with |
|-|-|-|-|-|
| Changes to the fronts; constant tags; no session identifier | 1, 2 | 128.4 | Holds | |
| Staggered test | 2 | 128.4 | Holds | A mask on the same layer |
| Sorted last tree, with ground nodes | 2 | 128.1 | Holds | |
| Ground digests | 2 | 128.4 | Holds | A mask, in the case of the crown |
| Two levels | 2 | 128.4 | By the argument of Theorem 13′ of [the page on tags](../zero-knowledge/hidden-proof-layers.md) (Section 7) | |
| Sponge, framed; unframed | 2 | 128.4; 127.95 | Holds | Constant tags in the layer above, hiding by a mask on the same layer |
| Seeds | 3 | 128.4 | Does not apply | Two levels, matched tags, a sponge, twelve rounds, constant tags in the layer above, hiding by a mask on the same layer |
| Twelve rounds | 8 | 128.4 | Holds | Seeds, an unframed sponge |

Our *reference setting* draws on the first five rows, with every hash input one block long and with constant tags. As a variant, the hidden Keccak layer may hash its own tree with the framed sponge.

## 1. Fronts

A Keccak layer commits to a few states of each call, runs them forward and backward, and must show that neighboring runs agree at their *junctions*. The calls are dealt into *units*, so that call $(c',i)$ is number $c'$ of unit $i$. V is fast because every unit gets the same weights up to a factor, and it need only follow one of them.

The front of Lemma 9 works over $E=\text{GF}(2^s)$. It first gives random weights $A$ to the affine equations on the calls. It then brings them to the product form $`w_iU_{c'}`$, by one sumcheck round for each digit of $i$, and draws the junctions' weights with the last digit. We can draw those at the start instead, if they are products too.

**Lemma 9′ (early junction weights).** Let $\tau$ also give a uniform $u_i$ for each unit and one uniform vector $J$, and let the packed junction bits of call $(c',i)$ have the weights $`u_iJ_{c'}`$. Then Lemma 9 holds, with error $2/|E|$ at $\tau$ and the other errors as before. After the digit rounds, the junctions have the weights $`w_i\hat{u}J_{c'}`$, where $\hat{u}=\sum w_iu_i$.

*Proof.* Let $\delta_i$ be the vector of junction errors in unit $i$. The claim's error is a linear form in the equations' weights, plus $\sum u_i\langle J,\delta_i\rangle$. On a false table this is a nonzero polynomial of degree at most 2. Extend $u$ over the digits as $A$ is extended. For a digit of arity $b$, the true round polynomial gains $u(X)\langle J,\delta(X)\rangle$, which stays within its degree $2(b-1)$. For an honest table that term is zero. ∎

**Fields and packing.** After the front, a random $`\mathbb{F}_2`$-linear map moves the claim into $\text{GF}(2^{\mathsf{k}})$, the field in which the table is opened. If $`s<\mathsf{k}`$, a fixed injective map will do, since it sends no error to zero. Bits may be packed in any basis, with any number up to $s$ in an element. A column's bits may come in any order, except that a masked column must keep 256 bits from its rows of data in its first hash block.

**Three-operand adders (D3).** BLAKE3 often adds three words at once, and the program layer can check such a sum by cubic equations without committing to the partial sum. Section 4.2 of the terminal page gives the equations, their errors and their mask. Nothing outside the front changes.

**Rearranged programs.** A program may factor the sums of the verifier that it expresses in any way, provided that a constraint defines each word that it adds. That the result is still the same verifier is something we test and do not prove. For the tower, [a checker](../../code/short-proofs/recursive-backend-block-proof/tower/check_program.cc) takes the terminal's program and that of the *top*, the block proof that the terminal replaces. It fills the free words with random values, and derives each other word once from earlier ones. At the smallest and the largest capacity, the two programs [agree](../../code/short-proofs/recursive-backend-block-proof/blocks-tests.out) on all 13,189 hash calls and 14,194 checks of the batch verifier, and the added constraints are those of Theorem 13.

## 2. Commitments and trees

**The staggered test (ST).** V may draw its two projections one after the other, which shortens $y$ (Theorems 5 and 6 of [the staggered test](projected-quotient-staggered.md)). It draws $\gamma_1$ right after $y$, and P responds with $z_1$. The table is fixed only then, so the front comes after $z_1$, as does the *lag*, a few empty hash calls that precede the front. The second projection $\gamma_2$ and its response $z_2$ come at the end.

This works in an unmasked hidden layer just as in the last one. Both projections come from $\mathrm{G}$, and the verifier that the next layer proves reads $y$, $z_1$ and $z_2$ whole. But a false claim now meets only one projection, which puts a term $|F|^{-D}$ in that round's error, where $F$ is the code's field and $\text{GF}(2^{\mathsf{k}})$ has degree $D$ over it. So $\gamma_2$ gets grinding of its own. Appendix A of the terminal page counts the three errors. Any large enough set of passing columns still decodes, so Theorem B stands.

**Sorted trees.** Much of the last layer is Merkle siblings. Suppose that P sorts the digests at each height before pairing them. Among $2^{20}$ digests, neighbors differ by about $2^{236}$, a number 20 bits shorter than a digest. So P sends the difference in place of the sibling. A sign and a variable-length code leave a saving of about 17 bits.

The price is that a path no longer tells V where a column sits. So each column's hash includes its position $x$, and V accepts any path to a column that holds the position it asked for. A cheat can now commit to two columns at one position, but only by leaving another position empty. That is Hypothesis C of [the projected-quotient test](projected-quotient-testing.md), and the following form of Lemma 11′ proves it for our trees.

**Lemma (sorted trees).** Let $\mathrm{G}$ be ideal and the digests whole. Let the format fix the heights of trees with $n$ leaves in all. Let a node's class be its height and a block's class its number in the column, and let a column's first block hold its position. If no call names more than two roots, then except with probability $\frac{5}{6}C^22^{-256}$, everything that V accepts under the roots lies in one set of at most $n$ pairs $(x,\text{column})$, fixed when the roots are named. If no call names more than one root, $3/4$ replaces $5/6$.

*Proof.* Without clashes, a name has at most one match, which is older. Heights fall along a walk, so it ends in at most $n$ columns, and V hashes each column with its own $x$.

Each of the $C^2/2$ pairs of queries offers at most one clash, or two if one query names the other's class twice. With one root to a call, that happens only between adjacent heights, with a column's last block as the lowest, and so for at most $C^2/4$ pairs. With two roots, the proof of Lemma 11′ finds at most $C^2/3$. ∎

The test takes any $n$ pairs, with positions repeated or missing (Theorem 1G there, and Theorem 1 of [the deep pin](deep-pin.md)). Its last round must catch a cheat that has no $a$ passing pairs at distinct positions, for a threshold $a$. Such a cheat has passing pairs at fewer than $a$ positions, so that round keeps its error. Our bits use the larger constant, which is $j=5/3$. The quantum bound for a step, Lemma 4(b) of [the short tower](../recursion/short-proof-tower.md), needs every query to name each class at most once, and so does not cover sorted trees.

**Ground nodes (GW).** High in the tree there are few nodes, so sorting gains little, but P can afford to work harder on each. A node at height $h$ hashes its children with the least nonce that makes the digest's top $b_h$ bits zero. This crowds the digests together and shortens every difference by $b_h$ bits. The nonce is not sent, since V can repeat the search for the few nodes on its paths.

The lemma is unaffected. The class is still the height, a name is still a whole digest, and a fresh answer hits it with probability $2^{-256}$. V's searches count in $C$. An honest prover can fail in two ways. A node's search stops after $64\cdot 2^{b_h}$ nonces, and two opened paths are joined only if their digests differ by less than 58 steps of the code. At the terminal's parameters, [we compute](../../code/short-proofs/terminal-proof-dials) probabilities below $2^{-68}$ and $2^{-54}$.

**Ground digests (GD).** A hidden layer can shorten the digests of its messages and crowns in the same way. The last block has a free 24-bit nonce, which P chooses to make $d_z\le 18$ bits of the digest zero. The search fails with probability at most $e^{-64}$. The zeros are not sent, but the layer above tests all 256 bits, with the nonce in its witness. The nonce sits in the tag's index, or in the last bytes of data if the tags are constants. The class ignores it, and each message in a layer keeps a number of its own. In the arguments by rewinding, two openings count as equal if their data are.

We do not shorten the crown of a masked layer. It would keep only $256-d_z$ unpredictable bits, which would multiply the probability $p$ in the conjecture of Section 6 by $2^{d_z}$.

**No session identifier (NS).** The layout in Section 3 of [the short tower](../recursion/short-proof-tower.md) starts each column's hash from a 32-byte identifier of the statement. Hidden layers can use those bytes for data, since Theorem 4, Lemma SG and Theorem B never read them. The one thing lost is the estimate of the extractor's decoding time in Section 6 of that page, which charges each decoding to columns hashed for that statement.

**Two levels (K2L).** A large program layer commits to its table in a first tree, folds it to a single row, and commits to that row in a second (Theorem 3′). The rows can be laid out quite freely. Absent ones count as zero and have weight 0, and the mask's extra row may sit at any place that the fold gives a nonzero weight. Beyond that, the hiding proof of Theorem 7′ needs only the random entries of every row that is present, and one present entry in its two columns $T$ and $T+1$ for each cross term of the folds. So it also covers several copies of a program that share a table. Section 7 takes up rewinding for two levels.

**Constant tags (HT).** A Keccak layer with *constant tags* commits to the data in each call's input and to five 64-bit lanes of its output, and V supplies the tag and padding itself (Lemma HT). We can think of the committed states as a ring, in which the first runs forward from the input and one round backward from those five lanes. Lemma 9 holds for any schedule that starts in this way. That of Lemma HT becomes $(1,2)^8$: eight states, each run one round backward and two forward.

The affine equations now read only committed bits $x_i$, so the front can skip its first digit rounds (HL). By Lemma 9′ the junctions' weights are already products, and we start with $w_i=u_i$. The equations' term $\sum\langle A_i,x_i\rangle$ rides along with weight 1 until the digit rounds for the topmost AND gates. There it adds $A(X)x(X)$, whose degree $2(b-1)$ is below theirs. It leaves with the weights $`w'_i\hat{A}/\bar{w}`$, where the $`w'_i`$ are those rounds' Lagrange weights, $`\hat{A}=\sum w'_iA_i`$, and $\bar{w}$ is the number by which V divides the claim. This is the product form again, and the term stays in the claim's linear part all the way down to the table. Our prototype keeps those rounds.

**The framed sponge (FR).** A one-block call carries 128 bytes of data, while a long SHAKE128 message carries 168 per call. But an inner block can end in anything, even a tag. So one query may both end a message and continue another, and Lemma SG gives $j=2$. Framing restores $j=1$ for one byte in 168. Each inner block holds 167 bytes of data and then the layer's slice number, and bytes 160 to 167 of the last block hold the tag and padding. The layer above fixes these bytes, and a zero capacity, in the XOR of each call's input with the previous output (or with zero, for the first block).

## 3. Seeds in place of digests

A round of a hidden layer normally costs a digest and a nonce: P hashes its message with Keccak, and $\mathrm{G}$ turns the digest into a challenge. We could let Keccak give the challenge directly. P hashes its message with a hidden nonce until $g$ bits of the answer are zero, and sends $\sigma$ other bits of it as a *seed*. Read as a field element $x$, the seed is the challenge.

If at most $\rho$ values of $x$ are bad, a query finds one with probability at most $\rho2^{-g-\sigma}$. So we take $g+\sigma=132+\lceil\log_2\rho\rceil$. A round with 16 bad values and 16 bits of grinding needs a seed of 120 bits, under half a digest. The price is that challenges now come from a hash that a circuit computes. Theorem B no longer applies, and the heuristic step is the whole argument.

A round that needs several challenges takes $x,x^2,\ldots$. Its new error is a nonzero polynomial in $x$, because P's false values enter at distinct powers, and without any the old error remains. For the rounds of Section 3.2 of the terminal page, $\rho$ is $b-1$ for a round $\mathsf{S}$ with $b$ parts, $m$ for a round $\mathsf{T}$ with a tail of length $m$, and $2b-2$ for a round $\mathsf{H}$ with $b$ parts. The other rounds keep their counts, and where a generator of the field is needed, V refuses any other $x$.

In the program layer, the random map from $\text{GF}(2^{128})$ to $\text{GF}(2^{\mathsf{k}})$ becomes multiplication by $x$, followed by taking the low $\mathsf{k}$ bits. The same $x$ serves the front's last round, so the error becomes the low bits of $x(e_1+xe_2)$, with $e_1$ and $e_2$ not both zero. This takes each of the $2^{128-\mathsf{k}}$ values with given low bits at most twice. So $\rho=2^{129-\mathsf{k}}$, or $3\cdot 2^{128-\mathsf{k}}$ with three-operand adders.

We use seeds only from the first message after $\tau$ up to $y'$. The sample, $\tau$, $\gamma$ and the positions still come from the layer's part $`\mathrm{G}_y`$ of $\mathrm{G}$. So the transcript passes from one hash to the other and back, and both crossings need care. If the first seed did not depend on $`\mathrm{G}_y`$, P could learn the seeds before committing to its table. If $\gamma$ did not depend on the last Keccak call, P could choose $y'$ after seeing it. The *linked layout* closes both gaps.

1. The layer has one level, and a slice $\mathsf{K}$ of one-block Keccak inputs. Up to $\tau$, and from $\gamma$ on, it sends digests as usual.
2. In between runs a chain of *seed calls* $s_1,\ldots,s_m$ in $\mathsf{K}$. The tag of $s_i$ holds the slice number, the kind "seed" and $i$, which give it a class of its own. Its input is a 32-byte chain value and some data. The data are the messages, each value sent in clear before the next challenge, and a nonce if the call ends a round.
3. In every format, a call's digest is lanes 0 to 3 of its answer. If the call ends a round, the $g$ zero bits and the seed lie at other, disjoint places of the sponge's rate, set by V's fixed data, the *circuit files*. The challenge is a function of $x$, a fixed injective image of the seed.
4. *The first link.* The chain value of $s_1$ is the whole digest of the call of $`\mathrm{G}_y`$ that gave $\tau$, and its tag holds that call's number. Each later $s_i$ names $`s_{i-1}`$.
5. *The second link.* The call $s_m$ ends no round. The next call of $`\mathrm{G}_y`$ names its whole digest, beside its own chain value.
6. The seeds and that last digest are sent in clear. The layer's verifier $V_1$ makes all these calls, and tests the tags, links, clear values, zero bits and seeds.

The lemma uses the terminal page's two conditions on a layer. Condition (R) is round-by-round knowledge soundness. Condition (C) says that the extracted table decodes to what the layer claims to have verified, that V reads nothing public but the statement and the circuit files, and that the constraints, the lower check and the decoder avoid the layer's slice.

**Lemma Mix (linked seeds).** Let a hidden layer have the linked layout, and let it and the layer above satisfy (R) and (C), where a seeded round has at most $2^{g+\sigma-132}$ bad values $x$ after each prefix. Let the front's weights depend only on the statement, the challenges and the clear values. Let each layer's chain in $\mathrm{G}$ hash the circuit files, the statement and all earlier bits of the proof before its first root. Let the upper layer, under a slice $O$ disjoint from $\mathsf{K}$ and $`\mathrm{G}_y`$, prove that $V_1$ accepts, by equations that read the digest, the zero bits and the seed from each answer. Then Theorem 5 holds for the two layers: Theorem 4 applies first to $O$, and then, with $j=1$, to the union of $\mathsf{K}$ and $`\mathrm{G}_y`$.

*Proof.* *The upper layer.* Since the seeds are sent in clear, the real verifier can compute every challenge, and the decision of $V_1$ is then affine in the openings. The tags, the first chain value, the clear values, the zero bits, the seeds and the last digest all set bits of the calls to constants. The inner links equate output bits with input bits. So the solutions of the upper layer's equations are exactly the openings that $V_1$ accepts. Those equations are generated from the circuit files, the statement, the clear values and calls outside $O$, all of which are fixed before that layer's first root.

*Clashes in the hidden layer.* Read the union as one slice, and give every seed call its digest, whether or not its zero bits pass. Inverse queries are answered from the log, at the cost that Theorem 4 already counts (Lemma 2 of [the short tower](../recursion/short-proof-tower.md)). No input names its own class, or one class twice. Indeed $s_1$ names a class of $`\mathrm{G}_y`$, a later seed call names the one before, and the second link names $s_m$ and the previous call of $`\mathrm{G}_y`$. All other calls are as in Theorem 5. So $j=1$. Without clashes a name is matched only by older entries, so walks end, and a new entry changes none of them.

*Bad challenges.* Call a query that ends a round, in either hash, *lucky* if three things hold. Its walk contains the whole chain, as the circuit files lay it out; after the second link, both branches must meet in the same call for $\tau$. Its zero bits pass. And its challenge is bad for the prefix on the walk, where the earlier seeds are read from the answers there.

By the first link, the walk from a seed call holds the circuit files, the statement, the root, the sample with its answer, and $\tau$. By the second, the walk from a later call of $`\mathrm{G}_y`$ holds every seed call. Without clashes the walk is fixed when the query is made, and the answer is fresh. So a seed call is lucky with probability at most $2^{g+\sigma-132}2^{-g-\sigma}=2^{-132}$, and a call of $`\mathrm{G}_y`$ is as lucky as in Theorem 4.

Suppose that $V_1$ accepts, with no clash and no lucky query. Then its calls are the only matches on its paths, the seeds that it read are those of the answers, and no challenge is bad. It makes every seed call, so the extractor can read all the messages. The proof of Theorem 4 uses nothing else. ∎

The lemma is about soundness, and does not cover hiding or seeds that a further hash expands into longer challenges. It cannot be used under a layer with constant tags, which commits to only five lanes of each answer.

For that reason, seeds in both hidden layers ask more of the heuristic. Section 5 of [the short tower](../recursion/short-proof-tower.md) grants it to circuits that stay off their own slice whatever the witness. Without constant tags, a cheating table for the hidden Keccak layer may hold a call in the very slice that gives its seeds.

## 4. Matched tags

[Matched tags](../zero-knowledge/hidden-proof-layers.md) trade the hidden layers' heuristic steps for a collision assumption. They force P to feed $\mathrm{G}$ a Reed–Solomon encoding of the proofs that it has verified, and the extractor reads those from the log. In this section, results and letters are those of the page on tags. Its Lemma 10′ gives their mask, and its Section 6 fits them to a layer with two levels.

**Grinding the roots.** The reduction to collisions is charged one rerun of the attacker for each column, and with two levels both trees count. A tree of $n$ columns, with the challenge after its root ground by $g$ bits, costs $n2^{-g}$ reruns per query. That page's counts of about 125 bits take $\log_2n-g\le 2.5$ for each root. The two-level parameters that we use with tags stay below 2.4. Those made for terminals without tags [range from 2.9 to 6.7](../../code/short-proofs/terminal-proof-dials), so adding tags to them would call for harder grinding, or else give a weaker bound by the same Theorem 6.

**On the other back ends.** We built the tags for the tower, but Theorem 6 does not depend on what the program proves. It does need hypothesis (G), that the verified proofs can be rebuilt from listed linear forms of the table. Whether (G) holds for the programs of the cycle and the ranked merges is open.

## 5. Other forms of the suffix

The cycle ends in an *accumulator*, a claim $\text{val}=\mathsf{M}(a)$ about a fixed multilinear polynomial that is too large for the program to evaluate. V can evaluate it, but the accumulator would take 1,032 bytes to show. So the program first moves the claim to a point with a short description. In each of seven *suffix rounds*, P gives a small table $t$, the restriction of $\mathsf{M}$ to a few variables, and one short challenge $z$ fixes them all (Lemma 12). Only those challenges are shown, in 104 bytes.

The program draws them from a BLAKE3 slice of its own, which costs a heuristic step. That is Lemma Sx, which assumes that circuit files with the same key, the digest that names $\mathsf{M}$, have the same $\mathsf{M}$, and that no other code calls the slice, not even the cycle's circuit that the program imports.

**Several claims.** An accumulator could also hold several claims at the same point, since one more challenge combines them. Take three, $v_i=Y_i(a)$ for $i=0,1,2$, on multilinear polynomials that V computes from its circuit files. After absorbing the accumulator, the program draws a hidden challenge $c$. It then runs suffix rounds on all the variables, for the claim $\sum c^iv_i=\sum c^iY_i(a)$. At most two values of $c$ are bad. With a 128-bit $c$ and the suffix rounds' 18 bits of grinding, the new round has error $2^{-145}$, and Lemma Sx is otherwise unchanged.

**The recursive design.** [The recursive design](../systems/recursive-design.md) checks sums and signatures inside hash-based proofs that anyone can merge. In its 81 kB variant, the accumulator has one value and 54 variables. We treat them in twelve rounds whose challenges take [178 bytes](../../code/short-proofs/recursive-backend-block-proof/recursive-design), at $114+j$ bits for a round on $j$ variables, and put the polynomial's tables in V's circuit files. Every call of the suffix is numbered, so its step has $j=1$. Summing over the suffix and two layers gives 127.59 bits, and with three layers 127.37. With a sorted tree these become 127.46 and 127.27.

This form rests on Lemma Sx, on Lemma I for importing the design's last circuit, and on tests that the imported circuit and the tables are the right ones. Below that circuit stands the design's own extraction assumption, which the sums leave out. Theorem AS of [the page on that circuit's prover](seal-completeness.md) leads there for one circuit digest, on a chain that spans no upgrade, and for events that public data decide, if that assumption covers the reduction itself. It also needs five facts about that circuit's code, (t1) to (t5) there, and Assumptions (Cb) and (apart) from Section 5.3 of the terminal page. The Lean theorem [`short_stamp`](../../lean/recursion/terminal-proof-joins) checks the argument from the extracted witnesses down to the design's rules for payments, under the hypotheses listed after Theorem AS, but not the suffix.

## 6. Hiding against quantum queries

A masked program layer should reveal nothing through its *opened view*: the messages, columns and Merkle paths that its verifier reads. Theorem 16 and Corollary 17 prove this for classical queries and one-block hashing. They answer P's private hash calls with fresh values, and publish only those that a finished proof opens. An attacker is unlikely to notice, because each private input holds 256 unpredictable bits. We expect the same against quantum queries, with the usual square roots.

**Conjecture Zq.** Let the program layer have the mask of Theorem 7 or 7′, and let its Keccak slice and its part of $\mathrm{G}$ be ideal. (For a sponge, idealize the function of whole messages.) Let each attempt at a proof draw 32 fresh bytes and erase them afterwards, and let the first call of each column hold 256 bits from its masked rows. Let there be $n_m$ attempts, in any formats, with $N_h$ calls that are never shown. P makes up to $a$ attempts for a proof, and each aborts with probability at most $\mathsf{ab}$, counting the challenges that the mask does not cover. Put $p=2^{-256}$, and let there be $T$ quantum and $C$ classical queries.

- (a) In a game that reads no verifier's verdict, take two histories with the same statements and the same public outputs of the program. Their opened views can be told apart with advantage at most a multiple, fixed by the format, of

```math
n_m\sqrt{Tp}+(T+\sqrt{C})\sqrt{n_mp+N_h2^{-1344}}+\delta_0+n_m\mathsf{ab}^a.
```

- (b) In a game that reads verdicts, the same holds for $C\le 2^{80}$, with the terms $\Phi'^2$ and $2\delta_2$ added.

The terms $\delta_0$, $2\delta_2$ and $\Phi'$ are those of Theorem 1 of [the short tower](../recursion/short-proof-tower.md), which writes $q$ and $c$ for our $T$ and $C$. They pay for inverse queries, for extracting while the game runs, and for clashes and bad challenges. Theorem 2 there proves a hiding bound of the same shape as ours.

Our evidence is the classical proof, together with a plan for lifting it. We would puncture the oracle at the private inputs, as [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904) do, one stage at a time: the key, the masks, each block of the columns, each height of the tree, the crown, and each round with all its tries. Each stage's inputs hold a fresh 256-bit value from an earlier one, which accounts for the first term. The second is for meeting a call that is never shown. Failed attempts should do no harm, because P tests each challenge before sending the message that it guards, so what it has hashed is a prefix of a uniform view.

**Corollary to Zq (also a conjecture).** Suppose that the program has suffix rounds, whose chain absorbs a hidden salt derived from the attempt's fresh bytes. Let the suffix's slice be ideal too, including the calls that expand its challenges. Then the challenges shown are uniform, subject to the tests on them, within the bound of (a) after two changes. The term $n_mp$ is multiplied by the number of absorbing calls in a chain, unless those are numbered. And $\delta_0$ is taken at the density of the BLAKE3 counters in use.

Like their classical forms, these stop short of simulating a whole terminal. The simulator programs the Keccak slice, while the upper layers' provers need its real calls.

## 7. Rewinding with errors

Theorem B does without the heuristic steps for the hidden layers. It treats Keccak as plain code, and assumes that each collision finder that the proof builds from the attacker succeeds with probability at most $t/\mathsf{W}$, where $t$ is its expected time. We take $\mathsf{W}=2^{126.6}$, the level of an ideal sponge with SHAKE128's capacity and 32 bytes of output. One proof opens a dozen or so columns of a one-level layer, and decoding needs over a thousand. So the extractor rewinds the attacker to the draw of the positions, reruns it until $m$ runs succeed, and *pools* their columns. Since it rewinds the wallets too, the theorem covers supply integrity (no value is created) and not theft.

The analysis gives every column and message a *reference* value, the one that it has in the first of some independent reruns that opens it. A run *deviates* if it opens anything differently, and the two openings then contain a collision. Theorem B asks that none of the $m+1$ runs deviate, and pays a factor of $m+1$ for that. But the pool is a Reed–Solomon word, and can be decoded with errors. If we can tolerate deviations in one rerun in $b$, Markov's inequality charges only a factor of $b+1$.

Take the cycle's two-layer terminal. Theorem B pools 2,359 columns from 449 reruns, and pays a factor of 450. With $b=3$ we pool 6,212 columns from 1,657 reruns, and pay a factor of 4. The term in question is quadratic in the number of queries, so we gain half the logarithm of the ratio, or 3.4 bits.

There is one obstacle. The test pins a *fraction* $`\pi^{*}=(p^{*},g^{*})`$, which stands for the rows $`g^{*}/p^{*}`$, and a column $(x,v)$ can pass V's check although $`\pi^{*}`$ *misses* it, that is, $`p^{*}(x)v\ne g^{*}(x)`$. The decoder sees such columns as further errors, so we first show that there are few of them.

We use the letters of Section 3.1 of the terminal page. The rows have dimension $k$ over a field $F$, and the test is sound once $a$ columns pass. The *norm* of a pair $(p,g)$ is $\max(\deg p,\deg g-k+1)$, and that of $`\pi^{*}`$ is at most $s_0$. For a set $E$ of $a$ points, $N(E)$ is the space of pairs of norm at most $a-k$ that fit all of $E$ and satisfy both the answer to the sample and the final claim.

**Lemma (missed points).** Let there be at most $n\le|F|$ points. Fix them, the sample, its answer, a fraction $`\pi^{*}`$ and the final claim. Let $\gamma$ be the last draw of projections, of which there is at least one. (In the staggered test, $z_1$ is fixed too and $\gamma=\gamma_2$.) For each $u_0\ge 0$, the following holds outside a set of $\gamma$ of density at most

```math
\exp(n/|F|)\,\frac{(n/|F|)^{u_0+1}}{(u_0+1)!}.
```

If some response to $\gamma$ agrees on a set $E$ of $a$ points, and $`0\ne N(E)\subset F[X]\pi^{*}`$, then $`\pi^{*}`$ misses at most $u_0$ points of $E$.

*Proof.* Call $E$ *pinned* if $`0\ne N(E)\subset F[X]\pi^{*}`$, which does not depend on $\gamma$. Let $U$ be the set of its points that $`\pi^{*}`$ misses. By Lemma 1(ii) of [the projected-quotient test](projected-quotient-testing.md), some response agrees on $E$ exactly if $\gamma$ vanishes on a certain space, the image of $E$. By Lemma 4 there, that space depends only on $`\pi^{*}`$ and $U$, and has dimension at least $|U|$. That lemma's proof needs only that $E$ is pinned, and it allows repeated positions (see the proof of Theorem 1G).

So each $U$ that comes from a pinned set gives one event, of probability at most $|F|^{-|U|}$. The union over those with more than $u_0$ points has density at most $`\sum_{u>u_0}(n/|F|)^u/u!`$. This is within the bound, since $`u!\ge(u_0+1)!\,(u-u_0-1)!`$. ∎

Outside the bad sets of Theorem 1, or of its staggered form, $`\pi^{*}`$ is fixed before $\gamma$ and every set of $a$ passing points is pinned. For the next theorem only, we take $u_0=24$, where the density is below $`3/25!<2^{-82}`$, and add the lemma's set to the bad challenges of $\gamma$'s round.

We keep the notation of Theorem B. There are $Q$ queries, a run takes time at most $T_1$, and at most $n_s$ statements need witnesses. Hidden layer $d$ has $n_d$ columns, a root ground by $r_d$ bits, and $w_d$ messages. Its extractor counts on $j_d$ new columns from nearly every one of $m_d$ reruns, and $\Gamma_d$ bounds the probability that a fresh draw of positions brings fewer. Extracting the layers from $d$ up takes an expected $x_d$ reruns per query.

**Theorem B′ (pooling with errors).** In the setting of Theorem B, let every hidden layer have one level, with $n_d\le|F|$ and $a_d>24$. For each, fix $b_d\ge 3$ and a pool size $`a'_d`$, and define $m_d$ and $\Gamma_d$ with $`a'_d`$ in place of $a_d$. With $e_d=j_dm_d/b_d$ and that layer's $k$ and $s_0$, suppose that

```math
a'_d\ge a_d+e_d\quad\text{and}\quad a'_d\ge k+2(s_0+24+e_d).
```

Then Theorem B holds with $Q2^{-82}$ added, and with the last term for layer $d$ replaced by

```math
\frac{(b_d+1)\,T_1\,(n_s+y'_dQ)}{\mathsf{W}},\qquad y'_d=\max(n_d2^{-r_d},1/16)+(n_d+w_d+1)\,x_{d+1}.
```

*Proof.* We drop the index $d$. The extractor keeps the main run's messages, takes up to $j$ new columns from each successful rerun until it has $a'$, and decodes with errors.

*Deviations.* Let $\mu$ be the expected number of statements whose main run deviates. Weighted by the probability of reaching its starting point, each pooled run is distributed as a successful main run. By Markov's inequality, statement by statement, the probability that some statement has $m/b$ or more deviating runs is at most $b\mu$. With the main runs, the cost is $(b+1)\mu$.

The collision finder picks one of the $n_s$ statements at random, and draws the references for what its main run opens. It succeeds with probability $\mu/n_s$. Its expected time is at most $T_1(1+y'Q/n_s)$, by the count behind Theorem B, in Theorem 13 of [the page on tags](../zero-knowledge/hidden-proof-layers.md), with one run in place of $m+1$. Hence $\mu\le T_1(n_s+y'Q)/\mathsf{W}$.

*Decoding.* Otherwise, at most $e$ pooled columns come from deviating runs. The others, at least $a$ of them, equal their references and pass one test. So with no bad challenge, $`\pi^{*}`$ exists. It misses at most 24 of them, since 25 would lie in some set of $a$.

The extractor solves for a nonzero pair $(p,g)$ of norm at most $s_0+24+e$ that fits all $a'$ points, as in Berlekamp–Welch decoding. One exists: multiply $`\pi^{*}`$ by the polynomial that vanishes where it misses. For any solution, $`gp^{*}-g^{*}p`$ has degree below $a'-24-e$ and at least that many roots. So it is zero, and the solution reduces to $`\pi^{*}`$. ∎

**Two levels (a sketch).** Appendix B of [the page on tags](../zero-knowledge/hidden-proof-layers.md) proves its pooling theorem for two levels (Theorem 13′), as used on the tower and the ranked merges. We sketch the extension to Theorem B′. That proof pools columns of the first tree. In a run that neither deviates nor has a bad challenge, the second level is sound, so the opened columns fold to its row. All but $R\delta$ such columns fit the table, with the $R$ and $\delta$ of Theorem 3′, and so $k+2R\delta$ of them decode it. For Theorem B′, also count a run as deviating if its draw of those positions, or a later challenge, is bad. Then we need $a'\ge k+2(R\delta+e)$, and the bound gains $bQ2^{-132}$.

**The gain.** We [evaluate](../../code/short-proofs/terminal-proof-dials) both bounds for the terminal's 43 parameter sets, with $T_1=Q$ and $n_s=2^{31}$. The proofs below the terminal must withstand the reruns, and we charge them $2^{-124}$ for each unit of that time, or $x_0QT_12^{-124}$. For the cycle and the recursive design, this charge is a concrete form of their extraction assumption.

| Layers | Levels in the program layer | Bits by Theorem B | Bits by Theorem B′ |
|-|-|-|-|
| Two | One | 56.7–57.6 | 60.3–61.0 |
| Three | One | 54.4–55.9 | 57.6–58.9 |
| Two | Two (B′ by the sketch) | 53.4–55.4 | 58.9–60.8 |
| Three | Two (B′ by the sketch) | 51.8 | 56.5 |

Over all four rows, the bound of Theorem B′ reaches $2^{-20}$ at $2^{46}$ to $2^{51}$ queries. Where the bounds reach 1, the reruns take an expected time of about $2^{91}$ to $2^{107}$ for Theorem B and $2^{103}$ to $2^{116}$ for Theorem B′, and the charge must hold against machines that run so long. For the 60.5 bits of the cycle's two-layer terminal that is $2^{112}$. Honest work is rerun too. At the loads in Section 4 of [the supplement to the short tower](../recursion/short-proof-tower-recording.md), 100 payments per second for 50 years add $2^{61.8}$ to $T_1$, mostly for history proofs. That leaves 51 to 59 bits, against 42 to 53 by Theorem B, rounded down. The figures are low because the reduction rewinds: even a bare $Q^2/\mathsf{W}$ reaches 1 at $2^{63.3}$.

## 8. Twelve rounds of Keccak

TurboSHAKE, by [Bertoni et al.](https://eprint.iacr.org/2023/342) and specified in RFC 9861, uses the last 12 of Keccak's 24 rounds. The hidden layers can hash with one-block TurboSHAKE128, with domain byte 0x1F and the same tags. The hidden Keccak layer then commits to four states of each call instead of eight, on the schedule $(1,2)^4$. The last layer keeps its two states, on $(2,4)^2$, which halves the depth of its circuit. Their lags are 3 and 5 calls. All challenges come from $\mathrm{G}$, and [a test](../../code/short-proofs/recursive-backend-block-proof/hashes) ties the calls to the vectors of RFC 9861. Appendix F.2 of [the page on short hash-based proofs](short-hash-proofs.md) gives measured sizes. The proofs of 11.6 and 11.2 kB there hash with one-block calls and constant tags. Those of 10.6 and 10.0 kB also frame the hidden Keccak layer's own tree and sort the last tree at every height, and the second has 128 bits per round in place of 132. Two further forms, also at 128 bits per round, frame both hidden layers, and so have no constant tags. At that level a step with $j=1$ [gives 127.55 bits](../../code/short-proofs/terminal-proof-dials) in place of 128.4. The suffix keeps its 132, and the sum of Section 5 over it and three layers, with a sorted tree, falls from 127.27 to 126.11.

None of our proofs reads the number of rounds. So Theorems 5 and 11, Lemmas 9 and 9′, the framed case of Lemma SG, and the options ST, GD, NS, HT and HL carry over word for word, with the same bounds, and Conjecture Zq reads the same. The heuristic steps now idealize tagged calls of the twelve-round permutation. For a framed layer they idealize that permutation itself, in both directions, outside the set $\Lambda$ of Lemma SG. Theorems B and B′ carry over too, as statements about collisions in 32 bytes of TurboSHAKE128.

What needs checking is that the rest of the system stays out of the new slices. The tower design already uses TurboSHAKE128 for its *epoch trees*, the sorted Merkle trees of each closed epoch's published values, with domain bytes 0x2B and 0x2C (Section 13 of [its specification](../systems/tower-specification.md)). The digest of a verified proof's format has a domain of its own too. All these are one-block calls. Such a block ends in 0x80 if the message is shorter than 167 bytes, and otherwise in the domain byte with its top bit set. That last byte is fixed by code, and in circuits by constraints, which make it 0 in idle calls. Our tag fills bytes 160 to 166 of a message's last block, which therefore ends in 0x9F. A framed inner block ends in a slice number, which is below 16. So those calls miss our slices, once we keep 0 out of the slice numbers. For a framed layer we add them to the set $\Lambda$ of Lemma SG. Each has capacity zero and none is a first block of the layer, which is what the lemma asks of $\Lambda$. When both hidden layers are framed, the hidden Keccak layer's step treats the calls of the sponge below it as unrelated code, as the remarks after that lemma say.

The system around the terminal must still meet two conditions. First, domain 0x1F and two additional slice numbers are used by the terminal only. Second, other than in the terminal's own framed messages, no TurboSHAKE128 message longer than one block is hashed, whether in the circuits or in the code outside them, because the first block of a longer message ends in a free byte. Under a framed layer, no other use of TurboSHAKE may call the permutation on a nonzero capacity either, as a second block of output would, since $\Lambda$ cannot hold such a call. Both have to be checked on the circuits and the code.

The heuristic does assume a little more than before. On the cycle, the circuits below the program layer now contain its hash, kept apart from the slice by constants. On the tower and the ranked merges, the wallet proofs' 24-round Keccak ends in these same twelve rounds, at states that no constant fixes. There Theorem 11 holds if we treat the 24-round permutation as unrelated code.
