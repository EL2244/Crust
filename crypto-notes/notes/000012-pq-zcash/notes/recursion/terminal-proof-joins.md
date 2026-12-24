# Composing a short block proof with three back ends

Our [tower design](../systems/tower-specification.md) is a hash-based relative of [Tachyon](../../01-tachyon.md). It stacks proofs until one of them covers a whole block, and has three *back ends* for doing so, which end in block proofs of 60 to 138 kB for up to 12,288 payments of four actions. The *terminal* replaces these with [about 14 to 24 kB](../../code/short-proofs/recursive-backend-block-proof/blocks-times.out). Its first layer runs a program that verifies the back end's last proofs. Each further layer proves the Merkle openings of the one before, so that they need not be sent. [The terminal page](../short-proofs/recursive-backend-block-proof.md) builds and measures it. Here we ask whether each back end's security argument survives the replacement.

The answer splits at the program. One theorem, the same for every back end, takes an accepted terminal to a witness for its program (Section 1). A lemma for each back end turns that witness into the objects from which its own analysis starts (Section 2). From there down it no longer matters how the block was checked, and Lean proves that part for an arbitrary block check (Section 3).

For the terminal that verifies the main back end's batches, the middle link needs only correct circuits. On the other two back ends it takes further assumptions, which Section 2 states. The chief ones are that the ranked merges are sound proofs, and that the cycle's extraction assumption covers our reduction. On the main back end, a terminal of two layers takes the number of uses of the random-oracle heuristic from four to five, and the sum of our bounds on counterfeiting from 126.9 bits to 126.8. Rewinding can stand in for the steps that idealize Keccak in the terminal's hidden layers, but it covers counterfeiting alone and guarantees at most 61 bits (Section 5). We prove it for layers with one tree. The terminals over batches and merges have two, and for them we lean on an argument from [the page on hidden layers](../zero-knowledge/hidden-proof-layers.md). All the proofs are for classical attackers and correct circuits.

## 0. The compositions and their cost

In the tower design, a payment consists of *groups* of four actions, which spend and create its notes. The reference payment is one group. Each group makes two statements, its value *item* and its signature item, and the wallet proves both. The value item refers to an *anchor*, a recent state of the chain, and its proof verifies a *history proof* that the inputs have stayed unspent.

The items are the same in all three back ends, which are listed below. In the first two, the wallet proofs hash with SHAKE128 and are gathered into *batches*. A batch has 1,024 *slots*, each for a pair of items, and proves under BLAKE3 that their wallet proofs pass.

- In the *tower*, the main back end, a single proof called the *top* verifies the batches.
- The *ranked merges* combine batches through four levels of proofs, and end in a *wrap*.
- The *cycle*, the design's [recursive module](tower-recursive-module.md), has no batches. Its wallets prove the items with recursive proofs under BLAKE3, which merge to any depth and end in a *seal*. It assumes that witnesses can be extracted through the recursion.

A circuit that verifies a proof must compute that proof's hash, so no single model makes all these hashes ideal. We idealize them one at a time, from the block proof down, and call each use of the random-oracle heuristic a *heuristic step*. The main back end takes four: for the top, the batches, the wallet proofs and the history proofs.

The table lists each block proof with its *children*, the proofs that it verifies. Where there are two figures, they are for terminals of two and three layers.

| Block proof | Children | Heuristic steps | Bits |
|-|-|-|-|
| The top | Batches | 4 | 126.9 |
| Terminal over batches (T) | Batches | 5; 6 | 126.8; 126.7 |
| Terminal with matched tags (T0) | Batches | 4; 4 | 125.4–125.8; 124.9–125.3 |
| Terminal over an inner top (N) | A top made under BLAKE3 | 6; 7 | 126.5; 126.5 |
| The ranked merges' wrap | 1, 2 or 4 proofs of level 4 | 8 | 126.4 |
| Terminal in place of the wrap (M) | The same | 9; 10 | 126.2; 126.2 |
| Merged form: a terminal that also does the last merge (KM) | Two proofs of level 3 | 8; 9 | 126.3; 126.2 |
| The cycle's seal | One mergeable proof | Extraction is assumed | No bound |
| Terminal that shows an accumulator (RX1; RX2) | The same | 2 more; 3 more | No bound |
| Terminal with suffix rounds (RS1; RS2) | The same | 3 more; 4 more | No bound |

[We compute](../../code/recursion/terminal-proof-joins) the bits by adding up the steps' losses, as in Section 2 of the terminal page. If all parties together make $2^{128}x$ queries, a step loses $x/16+jx^2/2$, where $j$ is the *clash count* of Section 1. We take:

- $j=1$ for the top, for each of the two kinds of wallet proof, and for each layer of the terminal but the last;
- $j=5/3$ for the last layer, which allows it to save bytes by sorting its Merkle tree;
- $j=5/3$ for the batches, each level of merges and the wrap, by the Conjecture in Section 3.5 of the terminal page;
- $j=4$ for the inner top, and for a further term that pays for the suffix rounds of M and KM (Section 2).

The history proof adds $x/4096+x^2$, and hash collisions add $x^2/2$. The bits are $\log_2$ of the number of queries at which the sum reaches 1. With the top, for example, the sum is about $x/4+3.83x^2$, which is 1 at $x=0.48$. The table rounds to the nearest tenth. We have no parameter sets for M, for RX or for T with three layers, so those entries suppose that layers with round error $2^{-132}$ exist for them.

[The analysis of one level at a time](short-proof-tower.md) has 127.1 for the top, since it counts the two kinds of wallet proof as one event and has $j=1$ for the batches, by Theorem 5 of [the inner protocols](../short-proofs/tower-inner-protocols.md). We keep the larger terms, so that all back ends are charged alike.

Matched tags replace some steps by a collision assumption, and their figures come from Section 6 of [the page on hidden layers](../zero-knowledge/hidden-proof-layers.md), where they depend on the time charged for a query. The ranges charge each query one to two Keccak calls. They assume limits on the checking of relayed proofs, which no rule enforces, and without them the figures can fall to about 123.5 and 122.9.

These sums are a check on the parameters. They join one ideal model per step and charge nothing for the heuristic itself. Apart from T0's collision term, they also leave out the reductions' time, although the simulator of one step is the attacker of the next. Section 2 of the terminal page says what this can cost the top. The sums assume that [keyed BLAKE3 calls act as a random oracle](../systems/hash-modes.md). They concern supply integrity (no value is created), in the form that the unspent notes which anyone opens are worth no more than the shielded pool holds. They do not cover theft. The main back end also has a bound against quantum attackers, in Section 6 of [the analysis of one level at a time](short-proof-tower.md), and it does not pass to any terminal.

## 1. From a terminal to its program's witness

### Idealizing one hash

We use the model of [that page](short-proof-tower.md), which we call the *level analysis*. Each proof system marks its hash inputs with tags, and the inputs that bear its tags form its *slice*. We treat one slice as a random function, and everything else as a fixed *background*. The BLAKE3 slices are told apart by constants in the counter input, and are called *ranks*.

An extractor reads a proof from the log of queries. A query's tag gives it a *class*, such as a place in a Merkle tree, and the query *names* the digests in its input, as a tree node names its children. The *walk* from a query follows these names down through the log. A new answer *clashes* if it equals a digest or name of its class that is already there, and the clash count $j$ bounds how many such values each old query contributes. A finer count, over pairs of queries, can give a fractional $j$. Without clashes, the walk from the query that draws a challenge shows what the prover had committed to before seeing that challenge.

A *format* is a proof system for a fixed program, described by the verifier's *circuit files*. Its prover commits to a *table* that holds the witness. We use three hypotheses on a format, of which the terminal page calls the first two (R) and (C).

- **HR** is round-by-round knowledge soundness. Each prefix of the transcript fixes a set of *bad* challenges, of density at most $\varepsilon=2^{-132}$, and an accepted run with no bad challenge yields a table that meets the constraints. Rounds reach $\varepsilon$ by grinding: a challenge *ground by $g$ bits* counts only if $g$ further bits of the hash are zero.
- **HC** says that the table decodes to children that pass their own check, and that the verifier reads nothing public but the circuit files and the statement. The constraints, the children's check and the decoder make no call in the format's slice.
- **Rb** says that, given passing children and uniform challenges, the prover fails with probability at most a constant below 1.

The ideal counterpart of a format is the *box* $F[\mathrm{Chk}]$, which accepts a statement only when handed children that pass $\mathrm{Chk}$. Consider a game, such as counterfeiting on a ledger, that itself uses the slice only to make proofs, to check them, and to take the digest of circuit files or of a list. Given HR and HC, the *step theorem* (Theorem 1 of the level analysis, in the form of Theorem 4 of the terminal page) replaces the format by its box, with a straight-line simulator. If all parties make $C$ queries, the probability of each event of the game changes by at most

```math
\Delta_j(C)=C\,2^{-132}+jC^2\,2^{-257},
```

up to lower-order terms. This reaches 1 at $C=2^{128.4}$ for $j=1$, and at $2^{128.1}$ for $j=5/3$.

### The terminal

The terminal's circuit files hold a menu of programs $A_i$, made of quadratic constraints on 128-bit words and of BLAKE3 calls whose counters, lengths and flags are constants. A proof consists of a salt, some *exports* $e$ that the program makes public, and the layers. The verifier V chooses $i$ from the statement $x$, and computes the program's public words $\mathrm{pub}(x,e)$.

| Layer | What it proves | Hash of its trees | Source of its challenges |
|-|-|-|-|
| Last layer | The verifier of the layer below accepts | $`\mathrm{G}_0`$ | $`\mathrm{G}_0`$ |
| Hidden Keccak layer (optional) | The program layer's verifier accepts | $`\mathsf{K}_2`$ | $`\mathrm{G}_2`$ |
| Program layer | The constraints and calls of $A_i$ | $`\mathsf{K}_1`$ | $`\mathrm{G}_1`$ |

Here $`\mathrm{G}_0`$, $`\mathrm{G}_1`$ and $`\mathrm{G}_2`$ are slices of $\mathrm{G}$, which is BLAKE2b on one block. The slices $`\mathsf{K}_1`$ and $`\mathsf{K}_2`$ consist of one-block SHAKE128 inputs, told apart by a 4-bit *slice number*. The two lower layers are *hidden*: they send only digests of their trees and long messages. V draws every challenge itself. Each layer's transcript begins by hashing the circuit files, $x$, $i$, the salt, all earlier bits and the system of constraints that the layer proves.

Let $`\mathrm{Chk}_A(x;e,w)`$ say that the constraints of $A_i$ hold on $(\mathrm{pub}(x,e),w)$, and that its hash calls are true.

**Theorem J (the terminal gives a witness).** Let the circuit files have distinct digests and be conforming, in the sense of Section 3.5 of the terminal page: they describe its layers, at parameters that give HR, and their programs meet HC. Let a query's class fix where in its input the names sit, let all programs on the menu have equally many layers, and let no other code of the ledger query these five slices. Then the following replacements can be made in turn.

1. With $`\mathrm{G}_0`$ ideal, the last layer becomes a box that accepts only when handed openings that the layer below accepts.
2. If there is a hidden Keccak layer, then with $`\mathsf{K}_2\cup\mathrm{G}_2`$ ideal it becomes such a box too.
3. With $`\mathsf{K}_1\cup\mathrm{G}_1`$ ideal, the program layer becomes $`F[\mathrm{Chk}_A]`$, which accepts $(x,e)$ only with a passing $w$.

Each replacement costs $\Delta_1(C)$, except that the first costs $`\Delta_{5/3}(C)`$ if the last layer sorts its tree.

This is Theorem 11 of the terminal page, with Lemma 11′ there for a sorted tree. The layers have HR by its Theorems 3, 3′, 6, 7 and 7′ and Lemma 9, which rest on the [projected-quotient test](../short-proofs/projected-quotient-testing.md). The conditions on slices hold because $\mathrm{pub}$ reads only $x$, $e$ and the circuit files, which lie on every walk, and because $A_i$ computes neither Keccak nor $\mathrm{G}$. A layer above it computes only the Keccak calls of the layer below. Their tags are constants or are fixed by its equations, so in a table that meets the constraints they lie in the lower slice. Since names have fixed places, an old query contributes one value to the clash count, whichever program it belongs to, and so $j=1$ for any menu.

The three replacements live in three different ideal models, and each takes a heuristic step. Section 5 of the level analysis grants the heuristic for the circuit files of the main back end, and here we assume it also for those of the terminals and the ranked merges. We label a step *foreign* if no circuit at or below its layer contains the hash's code, *below* if only lower circuits do, and *own* if the layer's own circuit does. An own step assumes the most.

The last layer's step is foreign. The program layer's is below wherever batches prove SHAKE128 calls under it. The hidden Keccak layer's is own, although that layer draws no challenge from Keccak. The steps for the inner top and the suffix rounds, which we meet next, do idealize a hash with which the program computes challenges.

Below the terminal, the history proof, the inner top and each level of merges draw their challenges from BLAKE3, which their own circuits compute, and so does the wrap. With two layers, the own steps are thus one of five for T, two of six for N, four of eight for KM and five of nine for M. The top has one of four, and the wrap six of eight.

## 2. From the witness to each back end

Write $`H_{it}`$ for the design's item hash, one BLAKE3 call outside every rank. A group's value item is $`H_{it}(D,a)`$, where $a$ is its anchor and $D$ is a digest of the rest of its value statement. Its signature item is $S$.

### The main back end (T and T0)

The statement lists a pair $(D_i,S_i)$ for each group, and a table of anchors. The program runs the batch verifier on $k$ hidden batches, and looks up their slots in the list. Provided that the batch verifier's constraints are conforming, Theorem 13 of the terminal page turns a witness into a *cover*: $k$ passing batches that hold, for each $i$, a slot $`(H_{it}(D_i,a),S_i)`$ with $a$ in the table of anchors. This implies what the top claims. It is slightly stronger, since the top allows a zero anchor and lets a group's two items come from different slots.

[Matched tags](../zero-knowledge/hidden-proof-layers.md) give the cover with no heuristic step for the hidden layers. These hash with plain SHAKE256, and the prover is forced to feed an encoding of the batches to $\mathrm{G}$, from whose log the extractor reads them. Section 6 of that page applies its Theorems 6 and 8 to this program, for any $k$. Their hypotheses include (G), on the program, and (W), on finding collisions in expected time.

### Suffix rounds

The other children leave work undone. Their verifiers end in a claim $v=Y(a)$, where the multilinear polynomial $Y$ depends on fixed tables too large for the program to evaluate. The program could export $a$ and $v$ for V to check. But in the cycle these take 1,032 bytes, and anyone who holds the child could recognize them. So the program continues a BLAKE3 transcript for a few *suffix rounds*, which move the claim to a fresh point that has a short description, 104 bytes in the cycle's case.

Take two of the variables, and fix the others at $a$. The prover supplies the restriction $t=t_0+t_1X_1+t_2X_2+t_3X_1X_2$ as part of the hidden witness. At the point $(z,z^2)$ this is $t_0+t_1z+t_2z^2+t_3z^3$, so one challenge $z$ tests all four coefficients and replaces both coordinates.

In general a round treats $k$ variables. The transcript absorbs the $2^k$ coefficients or values of $t$, and the program checks that $t$ has the value $v$ at those coordinates of $a$. The challenge $z$ has $132+k-g$ bits, is ground by $g$, and is exported. The coordinates become $(z,z^2,z^4,\ldots)$, and $v$ becomes the value of $t$ there. After the last round, V evaluates the fixed tables at the new point, outside the circuit.

If $v$ is false, then $t$ is not the true restriction $`t^*`$. The monomials of $`t-t^*`$ become distinct powers of $z$ below $2^k$, so a query makes the claim true with probability at most $`(2^k-1)2^{-(132+k)}<\varepsilon`$. This is Lemma 12 of the terminal page. It needs the walk to hold everything on which $`t^*`$ depends.

### The ranked merges

A merge must combine two lists of groups, drop the duplicates and bring everything to one anchor. We commit to a list by a hash chain, which behaves like a stack: opening the last hash pops the last entry. Two sorted stacks merge by popping whichever has the larger key on top. From keys $(1,4)$ and $(2,4,5)$, the prover pops 5, 4, 4, 2, 1, and pushes all but one of the 4s onto a new stack, $(5,4,2,1)$. The order has reversed, so it alternates from level to level. No constraint ever compares keys. The circuit shows that whatever was pushed had been popped, and the verifier rebuilds the final stack for itself, in order.

Letters are local to this subsection. Values have 256 bits, as two halves in $\mathrm{GF}(2^{128})$, so $+$ is XOR and a constraint on values is one for each half.

A group has the *word* $`H_{it}(D,S)`$, and its *key* is its transaction's identifier followed by its index in that transaction. The chain of a list of words is given by $\mathrm{ch}()=0$ and $`\mathrm{ch}(l,w)=H_{it}(\mathrm{ch}(l),w)`$. The statement for a list $l$ at the anchor $\mathrm{anc}$ is $`N=H_{it}(\mathrm{ch}(l),\mathrm{anc})`$.

An anchor is a hash of an epoch number and three Merkle roots. One of them, $\mathrm{span}$, covers recent anchors. A *lift* from $a$ to $\mathrm{anc}$ is an opening of $\mathrm{anc}$ under $`H_{\mathrm{anchor}}`$, with a path of $\log_2E+2$ steps from $a$ to its root $\mathrm{span}$, where an epoch has $E$ blocks (Sections 9 and 10 of [the specification](../systems/tower-specification.md)). It is data in hand, and part of the witness for a value item. If $\mathrm{anc}$ is an anchor of the chain, then a nonzero $a$ is a leaf of its tree of recent anchors, unless the lift's calls collide with the chain's or give 0, the root of an empty subtree. Since $a$ is itself opened as an anchor, by the value statement or by the lift that ends at it, it is 0 only if that call gives 0. The ledger theorems of Section 3 make these exceptions.

The programs share three routines. A value that they read as a *bit* is a single bit of a word, and so is 0 or 1 in every table.

- $\mathrm{open}$ reads $`\mathrm{ep}<2^{64}`$ and the three roots, and sets $`\mathrm{anc}:=H_{\mathrm{anchor}}(\langle\mathrm{ep}\rangle,\mathrm{rt},\mathrm{hist},\mathrm{span})`$.
- $\mathrm{near}(a)$ reads a bit $p$ and a path of $\log_2E+2$ steps, and climbs the path from $a$ to a root $y$. It requires $p(y+\mathrm{span})=0$ and $(p+1)(a+\mathrm{anc})=0$.
- $\mathrm{push}(t,w)$ sets $`o:=o+t(H_{it}(o,w)+o)`$, where the output stack $o$ starts at 0.

There are five formats, each a merge proof as in Appendix B of [the one-proof design](../systems/one-proof-design.md), on a rank of its own. Each holds its child's *circuit digest*, the hash of the circuit files, as a constant. It takes the values of the child's fixed tables as hints, with *claims* that they are right, which are passed upward until a verifier outside the circuit evaluates the tables (Lemma B9 there). All but the wrap are *masked*, with random pads that are meant to hide the witness, and each column of their first table carries five more random symbols that mask it, its *salt*.

**The base merge Bs** (level 1, rank 33) runs the batch verifier (rank 1) on 1,024 slots $(v_i,S_i)$, and then $\mathrm{open}$. For each slot it reads $D_i$, $a_i$ and a bit $t$, runs $\mathrm{near}(a_i)$, requires $`t(H_{it}(D_i,a_i)+v_i)=0`$, and runs $`\mathrm{push}(t,H_{it}(D_i,S_i))`$. It outputs $`H_{it}(o,\mathrm{anc})`$.

**The merges M2, M3 and M4** (levels 2 to 4, ranks 34 to 36) begin with $\mathrm{open}$. For $k=0,1$ they read $c_k$ and $a_k$, run $\mathrm{near}(a_k)$, and run the verifier of the level below on $`H_{it}(c_k,a_k)`$. They put $(c,d,e')=(c_0,c_1,1)$ and take $Z$ *merge steps*, where $Z$ is 2,048, 4,096 and 8,192 respectively. A merge step reads values $b,x$ and bits $u,v,t$. With $`h=H_{it}(b,x)`$ and $e=u+v$, it requires

```math
u(h+c)=0,\qquad v(h+d)=0,\qquad e(e'+1)=0,\qquad t(e+1)=0.
```

It then sets $`(c,d,e'):=(b,\,c+d+h,\,e)`$ and runs $\mathrm{push}(t,x)$. A step with $e=1$ is a *pop*, and the bits $u$ and $v$ say which stack it opens. The output is again $`H_{it}(o,\mathrm{anc})`$.

**The wrap W** (rank 37) runs 1, 2 or 4 copies of M4's verifier, with repeats to fill any spare ones. Copy $i$ checks the statement $N_i$ of one list, a *run* of the block's groups, and exports the digest of $N_i$ under rank 36.

**The check outside the circuit** recomputes $N$ from the transactions and the anchor. At level $r$ it allows 1 to $1{,}024\cdot 2^{r-1}$ groups, with keys rising at odd levels and falling at even ones. It then runs the verifier with the true table values. For the wrap it recomputes each $N_i$ at level 4 and takes its digest under rank 36, which is the digest of a list that the step theorem allows a game to take. Mempools accept Bs, M2 and M3, and blocks accept W.

**Lemma (ranked constraints).**

(a) *Soundness.* Take a tree of tables whose root has level $r$, in which each table meets its format's constraints with true hash calls, and each child's output is the value on which its parent runs the verifier. Let the root's output be $`N=H_{it}(\mathrm{ch}(l),\mathrm{anc})`$, where $l$ lists the words $`H_{it}(D_i,S_i)`$. Suppose that among the calls of $`H_{it}`$ in the tables and in this computation of $N$, no two collide and none gives 0. Then for each $i$, some batch under the tree has a slot $`(H_{it}(D_i,a),S_i)`$, and the tables hold a chain of at most $r$ lifts from $a$ to $\mathrm{anc}$.

(b) *Completeness.* Let two proofs of the same level, at most 3, pass the check outside the circuit on $(l_0,a_0)$ and $(l_1,a_1)$. Let $\mathrm{anc}$ be an anchor with a known opening, and let each $a_k$ equal $\mathrm{anc}$ or have a known lift to it. Let $l$ hold words of groups from $l_0$ and $l_1$, with distinct keys, ordered in the opposite direction. Then the next level's constraints, apart from those of the two verifiers, have a witness with output $`H_{it}(\mathrm{ch}(l),\mathrm{anc})`$ and at most $|l_0|+|l_1|\le Z$ pops. A program with fewer merge steps serves if it has room for the pops down to the last word of $l$. Likewise Bs has a witness for any choice of slots, in slot order, whose $(D_i,a_i)$ are known and pass $\mathrm{near}$; the check outside the circuit also wants their keys to rise.

(c) *Padding.* Merge steps with $u=v=t=0$ and any $(b,x)$ can be appended to any table of M2, M3 or M4. The constraints still hold, and the output is unchanged.

*Proof.* (a) We use only the listed calls. Say that $x$ is *in* $c$ if $`c=H_{it}(b,x)`$, or if $`c=H_{it}(b,y)`$ with $x$ in $b$. Each value has at most one opening and 0 has none, so the values in $\mathrm{ch}(l')$ are exactly the members of $l'$. Since $t$ is a bit, the final $o$ of a table is the chain of the values that it pushed.

In a merge, $e=1$ forces $e'=1$, so the pops come before all other steps. At a pop exactly one of $u$ and $v$ is 1. So $h$ is one of $c$ and $d$, the new $d$ is the other, and the new $c$ is $b$. Hence $x$, and everything in the new $c$ and $d$, was in the old $c$ or $d$, and by induction in $c_0$ or $c_1$. A push with $t=1$ forces a pop.

Now descend the tree. At the root, the output $`H_{it}(o,\mathrm{anc}')`$ equals $N$, so $o=\mathrm{ch}(l)$ and $\mathrm{anc}'=\mathrm{anc}$. A word of $l$ is therefore in $o$, was pushed, and is in some $c_k$. That child's output is $`H_{it}(c_k,a_k)`$, so $c_k$ is its final $o$ and $a_k$ is its anchor. By $\mathrm{near}$ and $\mathrm{open}$, either $a_k=\mathrm{anc}$ or the table holds a lift from $a_k$ to $\mathrm{anc}$. We continue to a base merge, which pushed the word for a slot with $t=1$. The word determines $(D_i,S_i)$, and the slot's constraint makes its value item $`H_{it}(D_i,a)`$, with $a$ at most one more lift away.

(b) Suppose that the keys of $l_0$ and $l_1$ rise; otherwise reverse their order. Pop the word with the larger key, either one at a tie, and push it exactly when it is the next word of $l$. The popped keys never rise, so all of $l$ is pushed in order. After its last word, pad as in (c). There are enough steps because the bound on a list doubles with each level. In Bs, a dropped slot takes $t=p=0$ and $a_i=\mathrm{anc}$.

(c) Such a step has $e=t=0$. ∎

By using one child twice, a prover can also raise a single proof by a level, drop groups from it, or lift it.

The lemma is about the programs. To use it, we need the proof system around them to be sound and complete. Theorems B11 and B13 of the one-proof design, with the remark after the first, give results like clauses (ii) and (iv) below, the first with only a sketch of a proof, but for that design's own circuits. For ours we make an assumption.

**Assumption RN.** Each of Bs, M2, M3, M4 and W has these properties, with its fixed circuit files.

- (i) The program is the one above, with its bits read as bits of words. Each of its 128-bit words has one place in the table, each hint has one defining constraint with one solution, and the constraints on the mask's pads hold when the pads are 0. Each table number names one fixed table. The constraints and claims of the child's verifier hold on $(N,\pi)$, with true hash calls and true table values, exactly when that verifier, run as code with true table values, accepts $(N,\pi)$. For Bs, this refers to the batch on its slots. The factors of a claim, which say where a table is evaluated, read only absorbed words, challenges and the values of earlier claims.
- (ii) HR holds: every round has bad sets of density at most $\varepsilon$, and from each run that is accepted with true table values and has no bad challenge, an extractor gets a table whose calls, constraints and claims are true. Hash calls follow the layout in Appendix A of the one-proof design, and each bad set depends only on what the transcript holds before its challenge. (The out-of-domain points of Lemma B8 there are drawn before the statement is absorbed, and their bad sets depend on the circuit digest and the committed word. The classical proof of the step theorem still applies. It needs only that the walk from a challenge fixes its bad set, and that the statement is on the walk of every challenge whose bad set depends on it.)
- (iii) The verifier reads nothing public but the circuit files and the statement. The constraints, the child's check and the decoder call only the child's rank and the hashes $`H_{it}`$, $`H_{\mathrm{span}}`$ and $`H_{\mathrm{anchor}}`$, and these three lie outside every rank.
- (iv) Rb holds: on a table that meets the constraints and claims, with uniform challenges, the prover fails with probability at most a constant below 1.

Clauses (i) to (iii) give HC. The children are the lower proofs, together with the values that the other constraints read, and their check is that the proofs pass and those constraints hold. The bits in Section 0 for the wrap, M and KM are conditional on RN.

### Terminals over the ranked merges (M and KM)

In M, the statement is the runs and the anchor, from which V computes each $N_i$. The program holds $k$ copies of M4's verifier, as the wrap does, with the claimed table values $d_c$ among its words. It then continues the last child's transcript, which absorbs a label that holds the numbers of chains and claims, a hidden salt, the other children's final states and every $d_c$. At most seven challenges, ground by 7 bits, combine the claims into one. A quadratic sumcheck reduces that to one point, in rounds that err by $2/2^{128}$ and are ground by 5 bits. Eight suffix rounds follow, and export 121 bytes.

The *merged form*, KM, saves a level. Its program is M4's own, which verifies and merges two M3 proofs, and it settles their claims in the same way on M3's rank. Since a suffix only lengthens a transcript on a slice that we idealize anyway, it adds no heuristic step in either form.

**Lemma $`\mathrm{A}_k`$ (deferred claims are true).** Assume RN, and that the program computes the claims and factors of the child's verifier, with no quotient $0/0$. Let the children's rank be ideal, and let $C$ count the box's calls too. Except with probability $\Delta_4(C)$, the following holds for every witness that is handed to the box and passes $`\mathrm{Chk}_A`$. In M, each copy of the verifier meets the constraints that it has in the wrap, with true claims. In KM, the witness extends to a table that meets M4's constraints and claims, with true hash calls.

This is Lemma 14 of the terminal page, which rests on Lemma 12′ there. The places that absorb the other children's states name the last calls of their transcripts, so the walk fixes every claim before the challenges that combine them. A query contributes at most four values to the clash count: its digest, its key and the two halves of its message. A false $d_c$ stays false through the combination, the sumcheck and the suffix rounds, and then fails the last constraint. With all the claims true, RN(i) says that each child passes. For KM's table the pads are set to 0, and if the program has fewer than $Z$ merge steps, part (c) above supplies the rest.

### The inner top (N)

The same device gives the main back end a second terminal. Its program verifies an *inner top*: the top, unmasked, and made with the BLAKE3 transcript and trees that the batches and merges use, on rank 2. This takes one more heuristic step than T. In return it keeps the top's exact statement, and its capacity of 49,152 groups, against 12,288 for T.

The inner top's transcript starts from a hidden salt and a digest of the list and the anchors, which V computes on rank 2. The program exports the three challenges with which the top tests its list, and eight suffix challenges, 169 bytes in all. From these V computes the top's product over the list, the values of twelve fixed tables, and one value for the table of anchors.

**Lemma IT (inner top).** Assume the hypotheses of Theorem B.4 of [the page on the top](../short-proofs/short-tower-block.md), for the inner top's levels. Let the program's constraints and claims hold exactly when the inner top's verifier accepts, and let its factors be fixed by the transcript, as condition (D) in Section 5 of the terminal page asks. With rank 2 ideal, $`F[\mathrm{Chk}_A]`$ can be replaced, at a cost of $\Delta_4(C)+C2^{-237}$, by a box that accepts only when handed batches that satisfy the top's claim.

This is Lemma 13′ of the terminal page. The statement lies on the walk through its digest, and the last term pays for the at most $2^{19}$ constants from which such a digest can start. The top's claim on the table of anchors rides on three of the suffix rounds, with 6, 6 and 1 variables. Those rounds have at least as many variables of their own, so their challenges are long enough for either claim. The proof follows one false claim, which is fixed before the suffix begins, and so the errors do not add.

### The cycle (RX and RS)

The cycle's proofs defer their claims about the circuits' matrices, and fold them into an *accumulator* $\mathrm{acc}=(a,\mathrm{val})$, where $a$ has 42 coordinates in $\mathrm{GF}(2^{192})$. To *decide* it is to check that $\mathrm{val}=\mathsf{M}(a)$, where $\mathsf{M}$ is the multilinear extension of all those matrices. The seal is a proof for a fixed circuit $\mathsf{c}$, which verifies one mergeable proof. Its *header* is $m=(\mathrm{id},\mathrm{rank},\mathrm{key},\mathrm{root},\mathrm{acc})$. The first two entries are constants that mark the circuit (this rank is not a slice), $\mathrm{key}$ is a digest that fixes $\mathsf{M}$, and $\mathrm{root}$ is a hash of the groups and the anchor.

The terminal's program imports $\mathsf{c}$. V applies the cycle's rules to the statement, except the one on a proof's length, and computes the root. In RX the program exports the accumulator and V decides it. In RS the accumulator stays hidden. A transcript on a new rank, 40, starts from the key and absorbs a label, a hidden salt and the accumulator. Seven suffix rounds, with $k=5,5,4,5,5,5,5$ and $g=18$, then treat 34 of the variables. The other eight select a circuit and one of its matrices. V evaluates each matrix at the new point, and a last constraint combines these values with the weights that $a$ gives them.

The program *imports* $\mathsf{c}$ if some substitution sends each variable of $\mathsf{c}$ to an affine form in the halves and bits of the program's words, and each constraint and hash call of $\mathsf{c}$, and each equation for its public words and header, to a counterpart among the program's. The program's field has degree 2 over the circuit's $\mathrm{GF}(2^{64})$, and this lets one program constraint represent two of the circuit's. The exact condition appears in Section 5.3 of the terminal page.

**Lemma I (import).** Suppose that the program imports $\mathsf{c}$. Then a witness gives an assignment $\mathsf{z}$ that satisfies $\mathsf{c}$, in the sense of Lean's `Ob.Sat`, and has the public words $(h,\mathrm{id},\mathrm{rank},0)$, where $h$ is the hash of the header $m$.

**Lemma Sx (the suffix decides).** In RS, suppose also that circuit files with one key have one $\mathsf{M}$, and that neither $\mathsf{c}$ nor any other code queries rank 40. With that rank ideal, $`F[\mathrm{Chk}_A]`$ can be replaced by a box that accepts only when handed such a $\mathsf{z}$ whose accumulator has $\mathrm{val}=\mathsf{M}(a)$. This costs $\Delta_2(C)$, or $\Delta_1(C)$ if the transcript's calls are numbered.

These are the two parts of Lemma 15 of the terminal page. The calls of $\mathsf{c}$ have counters below 64, far smaller than those of the rank, and a registry of counters keeps other code away from it (Section 8). It matters that the transcript absorbs the key and the accumulator themselves. Their hash $h$ is computed outside the slice, so a walk that began from it would not show the claim.

Below $\mathsf{z}$ stands the assumption of [the recursive module](tower-recursive-module.md), that a feasible extractor outputs a graph of witnesses below every accepted proof. It speaks of accepted seals, and we hold only an assignment. So the simulator runs the seal's prover on $\mathsf{z}$, which [succeeds on every such assignment](../short-proofs/seal-completeness.md) unless its challenges are unlucky.

Theorem AS of that page carries this out, for one circuit digest and for events that can be decided from public data. Besides Theorem J and the two lemmas, it takes as hypotheses five facts about the seal's code and the terminal's agreement with it, and two assumptions from Section 5.3 of the terminal page. Assumption (Cb) says that it is hard to find an assignment on which most tries are unlucky, and Assumption (apart) keeps the signing devices away from the terminal's slices. The extraction assumption must also be widened to cover the simulator, which samples the terminal's oracles and runs every party but those devices.

## 3. The ledger theorems under any block check

Each back end has an *end theorem* in Lean. Given extraction, it leads from the bytes of accepted blocks to witnesses for the payments, unless a hash is broken. Its upper half is about the block proof that the terminal replaces. [The Lean for this page](../../lean/recursion/terminal-proof-joins) proves the lower halves separately, on the end theorems' own circuits. They allow any block check whatever, so tops, wraps or seals can share a chain with terminals. They ask instead that each accepted proof come with the objects in the last column.

| End theorem | Its lower half | What must be handed over |
|-|-|-|
| Main back end: `imageBase_end` (Appendix D of [the page on the top](../short-proofs/short-tower-block.md)) | `short_tower`, `short_tower_batches` | Evidence for each listed item, as a cover provides: a wallet proof, its verifier's table, inputs of the top's program, or (for T0) a batch that passes |
| Ranked merges: `imageU_named` | `short_ranked` | For each run, a table for M4 (as in KM), an M4 proof that passes, or one copy's inputs in the wrap (as in M) |
| Cycle: `bytes_R`, through `whole_R` | `short_module` | A header with the statement's root, and satisfying assignments linked into a derivation, one of them under that header's hash |

The theorems `short_stamp` and `short_paid` do the same for [the recursive design](../systems/recursive-design.md), whose proofs also merge to any depth, and for its option for [signing and proving in either order](../../goals.md#r6), in which [a device signs by making a key proof](../signing/signer-proof-payments.md). Both conclude for a history read out in full, at any large enough number of reads. Neither they nor `short_module` need the accumulator to be decided.

All three take as given that each assignment's step is valid once its children's are, which the shared Lean derives circuit by circuit from a compiled check of the files and, for payments, a decoded history proof. The cycle's circuits for quorums of three or more do not fit this form. Assignments of `null` and `sgx` are not among those handed over, and one of `sgt` enters as a leaf by a separate theorem, `sgt_enters`, with its own exceptions for the assignments below it. The theorem `short_module` also assumes that the statements to which those steps refer meet the ledger's relation with signatures that verify (`AllTrue`), and `short_stamp` that their signature rows verify (`Files`). The theorem `short_paid` checks no key proof. It assumes that each accepted one comes with an opening of its blinded key (`Owes`), and takes what such a proof shows as a parameter.

All three conclusions make an exception for two events. Two different headers among those handed over may collide under keyed BLAKE3. Or an assignment may hold the simulation trapdoor, in the technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010): a preimage of a public constant, which nobody generates, and whose finder could forge proofs. For this, the circuits handed over must all carry the same constant, and hash headers of 129 to 256 words, or also 10 to 16 inside the assignments of `short_stamp` and `short_paid`, as those of both designs do. The theorems also except a collision or a preimage of zero among the hash calls involved, in the conclusion (`OrBreak`) or by hypothesis.

All the lower halves keep their end theorems' other hypotheses, such as a mechanical check of the circuits, and that no identifier from the transparent pool is used twice. The checks run as compiled code, so a use of the theorems on given files also trusts Lean's compiler and runtime. Our files for [the main back end](../../code/systems/proof-tower-machine-checks/test.out), [the ranked merges](../../code/short-proofs/recursive-backend-block-proof/ranked/image.out) and [the cycle](../../code/recursion/tower-recursive-module/check.out) pass theirs.

The lower halves for the main back end and the ranked merges also need extraction to succeed at the steps below the block proof. The theorems `short_tower` and `short_tower_batches` go down to the wallet proofs, and conclude whatever the step for those proofs gives (`StepK`). In `short_tower_end` that is the end theorem's conclusion, with the bounds for all the steps. The theorem `short_ranked` also includes the bounds for its steps, and `ranked_hides` shows, from a further test that our files pass, that Lean's model of each merge's prover hides its witness given true randomness. For batches, with BLAKE3's cipher ideal and $C\le 2^{129}$ queries, extraction fails with probability at most about $`\Delta_{5/3}(C)`$. The merges and the wrap have the same bound, so for Lean's model of these formats the 5/3 that Section 0 takes from a conjecture is proved. What a terminal gives up is Lean's steps for the top, with its quantum lemma `FinQ`, and for the wrap (`TU.stepW`), and Lean's verifiers for both.

The lemma on ranked constraints is checked in [the shared Lean](../../lean/shared/recursive-ledger). Part (a) is `txtB_inv`, `txtM_inv` and `LedgerRules.Chain.sound`, where the hash is the set of calls in hand, with no collision and no output 0 among them, and the levels are counted from 0. Part (b), for at least $|l_0|+|l_1|$ merge steps, is `txtB_can` and `txtM_can`.

That a terminal yields what must be handed over is proved on paper, in Sections 1 and 2, with their heuristic steps, their assumptions and their hypotheses on the programs. For the variant with signing and proving in either order, [one step is open](../short-proofs/seal-completeness.md): its devices reply with proofs, which Assumption (apart) excludes. For the cycle, [Lean](../../lean/short-proofs/recursive-backend-block-proof) reduces some of those hypotheses, the ones behind Lemma I and the suffix's constraints, to a mechanical check of the circuit files (`seal_circuit_import`, `suffix_sat`). For T it does so in two parts that are not joined: `client_slots` for the program's constraints and slots, and `clientL` for the batch check. That the checks pass on a given program is a hypothesis of these theorems. [Compiled](../../code/short-proofs/recursive-backend-block-proof/lean-programs.out), those for the cycle pass on the prototype's program.

## 4. Hashing with a sponge

So far, a hidden layer hashes a column as a chain of one-block inputs, with 128 bytes of data in each. It could instead hash each column, tree node and long message as a single SHAKE128 message, at up to 168 bytes per call. The message is padded with zeros so that its last block ends in seven bytes of tag and SHAKE128's padding byte. In the *framed* sponge (FR, in Section 2 of [the terminal's options](../short-proofs/terminal-proof-dials.md)), each earlier block ends in a byte that is the layer's slice number. That byte is below 16, while the last byte of a padded block has its top bit set. So a framed earlier block is neither a last block nor a one-block input of any slice.

If SHAKE128 is a random function of whole messages, then classes and names work as before, and Proposition 12 of [the page on hidden layers](../zero-knowledge/hidden-proof-layers.md) has the argument that gives Theorem J with $j=1$ for a terminal of two layers. An attacker, however, can call the permutation. The next lemma idealizes the permutation itself, but leaves a set $\Lambda$ of inputs to the background, where wallet proofs can go on using the real one.

**Lemma SG (sponge).** Let $\Lambda$ be a set of inputs to Keccak-f whose capacity (lanes 21 to 24) is zero, and which includes no first block of the layer. For the framed sponge take the one-block inputs of all other slice numbers, and otherwise take $\Lambda$ empty. Let $f$ be uniform among the permutations that agree on $\Lambda$ with a given background, and let $C$ count all new queries in both directions, apart from those at $\Lambda$ or at its image, which the background answers. Then the step theorem holds for the layer, with $j=1$ if the sponge is framed and $j=2$ if it is not.

*Proof.* We recover whole messages from the log. A forward query $x$ outside $\Lambda$ is *rooted* if its capacity is 0 or that of an earlier inner answer $y$. Its block is then the rate part of $x$, or of $x+y$. It is *last* if this block ends in a tag of the layer and the padding byte, and *inner* if it ends in the slice number. Without framing, every rooted query counts as inner.

Exclude two events. One is that an inner answer has capacity 0, or the capacity of an earlier inner answer or of an earlier unrooted input, found in either direction. The other is that a backward answer has capacity 0 or that of an inner answer. Then each rooted query has a single path of earlier forward queries, and so a single message. At its last query we enter that message in the log, with lanes 0 to 3 of the answer as its digest, and extraction proceeds as before.

A fresh answer is uniform on all but a fraction $2^{-255}$ of the states. Each old query gives it one value to avoid: a capacity if the new query is inner or backward, and a digest or name if it is last. Only without framing can a query be both inner and last. So after $i$ queries, the next one fails with probability at most $j(i+1)2^{-256}$. ∎

With framing, then, the program layer's bound holds beside the wallet proofs' own Keccak code. This is for supply integrity only, where wallets can count as part of the attacker, since their cSHAKE, SHA-3 and ML-KEM call $f$ outside $\Lambda$. Without framing, we must treat the Keccak code in the batches as an unrelated function. We must do the same for a hidden Keccak layer above a program layer that uses a sponge, whose inner inputs lie in no fixed $\Lambda$. The cycle's program layer needs no $\Lambda$ for the circuits below it, since none computes the full Keccak-f. But Assumption (apart) then asks that the devices not call Keccak-f at all.

## 5. Assuming less of Keccak

### Constant tags

The hidden Keccak layer both hashes with Keccak and proves Keccak calls. Constraints can fix the tags of those calls, but a cheating prover's table need not meet the constraints, and might hold a call in the layer's own slice. We rule this out by leaving the tags out of the table.

The layer commits to only a few states of each call. It runs each of these some rounds backward and forward, on uncommitted wires, until neighbors meet at a *junction*. A *schedule* lists the pairs of round counts.

**Lemma HT (constant tags).** Let the program layer hash one-block inputs and draw its challenges from $\mathrm{G}$. In the layer above, use the schedule $(0,2),(1,2)^7,(1,0)$, committing to lanes 0 to 19 of the input, seven inner states, and lanes 0 to 4 of the output. Let V supply lanes 20 to 24 of the input, which hold the tag, padding and capacity, as constants. Let the last junction compare only the first plane of five lanes, before the map $\chi$. Then HC holds, the errors are those of Lemma 9 of the terminal page, and the uncommitted wires have AND depth 2.

*Proof.* Since $\chi$ permutes each plane, the last junction says exactly that the committed output lanes are right. Its weights are packed challenges, pulled back through the transpose of Keccak's linear layer, and the constants move into the value of the running claim. A round takes one AND layer forward and two backward (Lemma 8 there). ∎

Constant tags cost no bytes, and the terminal page adopts them. They narrow what the own step assumes but change no bound, since the step theorem reads only the tags of true tables. The small depth suits a countermeasure of [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118). Their attack on Fiat–Shamir computes a challenge on uncommitted wires, and they suggest keeping the circuit shallower than the hash. Once its table is fixed, our layer chains three empty hash calls, its *lag*, before the next challenge. Whether such countermeasures suffice is, as they say, an open question.

### Rewinding instead of a heuristic step

We can also do without an ideal Keccak, and ask only that it resist collisions. One proof opens about a dozen columns of a hidden layer, where decoding needs over a thousand. So we rewind the attacker to just before those positions were drawn, run it again and again, and *pool* the columns. Either they all belong to one committed table, which we decode, or two runs open a digest differently and we have a collision. The steps on BLAKE3 ranks stay as they are, and so does the step for the wallet proofs, which idealizes their own slice of SHAKE128.

Let $\mathrm{G}$ be ideal and supply every challenge, and let Keccak-f be plain code, used with any tags, on one-block inputs or as a sponge. The game leaves out proof of work, and never reads extracted children. The game and the attacker $\mathcal{A}$ are timed and can be reset. Wallets and devices are part of the attacker, so we cover supply integrity only. In the weaker box $`F_N[\mathrm{Chk}_A]`$, the attacker declares the verdicts, the game names at most $n_s$ accepted statements at its end, and an event counts only if these get passing witnesses. A statement that an honest block prover has begun to prove needs no extraction, since its witness is known. We assume that each collision finder built in the proof succeeds on the 32-byte digests with probability at most $t/\mathsf{W}$, where $t$ is its expected time, with code and advice counted. The value $\mathsf{W}=2^{126.6}$ is that of an ideal sponge, by Lemma 4(ii) of [the ledger theorem without oracles](../systems/ledger-theorem-no-oracle.md).

Number the hidden layers from $d=0$, the program layer, to $d=L$. Layer $d$ has one tree of $n_d$ columns, whose root is ground by $r_d$ bits, and $w_d$ long messages, one to a round, in rounds ground by at least 4. Its last round is ground by $g_d$ and draws $q_d$ positions. If no earlier challenge was bad and the layer's other checks pass, its long messages and any $a_d$ columns of the committed matrix that pass V's tests suffice to decode, by Theorem 1 of the terminal page. Fix $j_d$, $\theta$ and $m_d$ with $`\Pr[\mathrm{Bin}(m_d,1-1/\theta)<a_d/j_d]\le 2^{-100}`$, and let $\Gamma_d$ be the probability that fewer than $j_d$ of the positions miss a given set of $a_d-1$. The expected reruns per query are at most $x_d$ for the extractor and $y_d$ for the collision finder, where $`x_{L+1}=0`$ and

```math
x_d=m_d2^{-g_d}+(m_d+1)x_{d+1},\qquad y_d=x_d+(m_d+1)\big(\max(n_d2^{-r_d},1/16)+(n_d+w_d)x_{d+1}\big).
```

**Theorem B (extraction by pooling).** In this setting, with conforming circuit files, let $\mathcal{A}$ cause an event with probability $`P_{\mathcal{A}}`$ in a run of $Q$ queries. Let $T_1$ bound the time of every run, including the game, V and the decoders, and let $\Delta(Q)$ be the last layer's bound in Theorem J. Then a machine $\mathcal{B}$ of expected time $T_1(1+x_0Q)$ causes the event against $`F_N[\mathrm{Chk}_A]`$ with a probability $`P_{\mathcal{B}}`$ that satisfies

```math
P_{\mathcal{A}}\le P_{\mathcal{B}}+\Delta(Q)+Q\varepsilon+\sum_d\Big[Q\theta\Gamma_d2^{-g_d}+Q^2\Big/\binom{n_d}{q_d}+n_s2^{-100}+\frac{T_1(1+y_dQ)}{\mathsf{W}}\Big].
```

*Proof.* Let $\mathcal{B}$ run the game, declare V's verdicts, and hand in what the simulator in Theorem 13 of [the page on hidden layers](../zero-knowledge/hidden-proof-layers.md) finds for the named statements. That theorem applies. Its hypothesis (P) holds by Theorem 1 of the terminal page and the proof of Theorem 3 there, the last layer's extractor is that of Theorem J, and two different openings of one digest contain a collision because their lengths are fixed. A rerun enters the pool of layer $d$ only if the layers above it were decoded in that rerun. So a pool that fails to fill inside a rerun costs time, which $x_d$ counts, and the term $n_s2^{-100}$ is for the real run alone. ∎

With $T_1=Q$ the last term is about $y_dQ^2/\mathsf{W}$, so half the bits of $\mathsf{W}$ are gone before $y_d$ takes its share. Everything below $\mathcal{B}$, the cycle's extraction assumption included, must also hold for expected time, which turns $\Delta_j(C)$ into about $`\mathbb{E}[C](2^{-132}+\sqrt{2j}\,2^{-128})`$. The remark on the lower proofs after Theorem 13 of the page on hidden layers derives this bound, which allows the number $C$ to depend on the answers.

The terminal's parameter sets are for T, N, KM and the cycle, and have $r_d\ge 17$. Those for N and the cycle have one tree in each layer, and [the bound reaches 1](../../code/short-proofs/terminal-proof-dials/bounds.out) between $Q=2^{54.4}$ and $2^{57.5}$. The program layers of T and KM have two trees (Section 3.4 of the terminal page), which the theorem does not cover. The argument of Theorem 13′ of the page on hidden layers extends it to them, and gives 51.8 to 55.4 bits. Honest work is rerun too, and counts in $T_1$. With 50 years of it at 100 payments per second, the whole range falls to 42–53 bits. Theorem B′ of [the terminal's options](../short-proofs/terminal-proof-dials.md) decodes the pool with errors. Under its conditions and without that load it gives 57.7 to 61.0 bits with one tree, and its sketch for two trees gives 56.5 to 60.8.

## 6. Hiding

A terminal shows its statement, its format and its length. It should hide everything else about its children, such as which anchor each group used. There are two ways to arrange this.

**A fresh child** (M, RX, and RS without a mask). If the program layer is not masked, the terminal is a public function of $x$, the child and randomness that depends on no secret (we set the salt to 0, or else assume a PRF). So it shows no more than the child does, as in Proposition C6 of [the page on short hash-based proofs](../short-proofs/short-hash-proofs.md). Anyone who holds the child can link the two. The block prover therefore makes a fresh child and keeps it private, and we assume that such a child hides its own witness.

**Assumption WI.** Take the prover of M4 with fresh masks, or a masked step of the cycle that *rerandomizes* a mergeable proof (proves it again with new masks). A feasible machine chooses a list, an anchor and two inputs for them that the prover's program accepts, and whose children pass their verifier with true table values and, in the cycle, carry a true accumulator. It sees, for one of the two, the proof with all that travels beside it, or the prover's abort. It cannot tell which input was used.

The two inputs share the list and the anchor, and may differ in the children, their anchors and the lifts. The cycle's accumulator is part of what is shown, and is not fixed beforehand. It is folded from the children's challenges, so the step has to pad it, as in Lemma 8 and Theorem 9 of [the recursive design's hiding analysis](../zero-knowledge/proof-cycle-node-hiding.md). What the list itself fixes, such as the notes behind a digest $D$, is hidden by the wallets' proofs and commitments, and not by this assumption.

**A mask** (T, N, KM and RS). With the program layer's slices ideal and fresh randomness, Theorem 16 of the terminal page simulates the openings of a masked program layer from $(x,e)$. Its simulator is efficient: it draws uniform values, solves the verifier's linear equations and programs the slices. T exports nothing, and KM and RS export only the suffix's challenges. If the suffix's rank is ideal too, these are uniform, since its transcript holds a hidden salt and shows no state (Corollary 17 there). This takes a heuristic step rather than a PRF assumption, because a state enters BLAKE3 both as a key and as a message. In T, KM and RS, the children can then be proofs that were relayed in public. In the cycle the block prover still rerandomizes first, and keeps to itself that proof and any helper for its table values.

N also exports three of the inner top's own challenges, so anyone who holds that top can link it to the terminal, despite the mask. The batches can be public, but the block prover must make the inner top with a fresh, secret salt and keep it private. That top's chain continues into the suffix, on rank 2. With that rank ideal, the argument of Corollary 17 starts from the top's salt, and covers these three challenges too.

These results stop short of a simulator for the whole proof, since Theorem 16 programs the Keccak slice while the provers above it need real calls. They treat one-block slices, so hiding on the sponge is open. A game that reads verdicts also takes the heuristic steps of the upper layers. For T0, Theorem 11 of the page on hidden layers gives a simulator for a masked program layer, under its conditions (H1) to (H3) on the prover and the salts, and a PRF assumption on keyed SHAKE256. The top [hides under every hash](../zero-knowledge/masked-proof-hiding.md), given true randomness, conditions on its layout and a prover that takes least nonces, caps its searches and tests its challenges early. The terminal does not inherit that.

## 7. Malleability and aborts

A prover has $2^{256}$ proofs of each statement to choose from, through salts, nonces and masks, so it can mark a proof as it likes. Our theorems also do not exclude that someone who has seen a proof can make another of the same statement.

An honest prover aborts only on unlucky hash values, independently of its witness. A search for a nonce covers at least 64 times the expected number of tries, or very nearly, and a round refuses only a few challenges, such as zero. Over all the rounds of each parameter set, [we compute](../../code/recursion/terminal-proof-joins/aborts.out) an abort probability below $2^{-84}$. A sorted tree raises this to [$2^{-54}$](../../code/short-proofs/terminal-proof-dials/bounds.out). A mask also needs the challenges to pass a test, called Good on the terminal page. In a layer of one level it fails with probability about $2^{-20}$ per try, or $2^{-80}$ over four.

Otherwise the prover succeeds exactly when it has a witness for the program. For T, Theorem 13(c) of the terminal page says when it has one, and for N the top's own rule does. For M, any children that pass their own check on the block's runs will do, by Assumption RN, and KM needs the conditions of part (b) of the lemma on ranked constraints. For the cycle, any passing child will do if the program adds no condition to those of $\mathsf{c}$ and the suffix. The box of Theorem J may abort, so that theorem does not carry liveness over. Corollary 1 of [the level analysis](short-proof-tower.md) gives a box without aborts, and needs Rb and 256 fresh bits in each try.

## 8. Rules of the ledger

The results above are for an experimental ledger, and apply only if it keeps the rules of the tower design and the rules below.

- Each consensus branch fixes the circuit digests of the terminal and of its children, and verifiers are built from the sources in the circuit files.
- The statement is derived from chain data, with its order, runs and table of anchors. Repeats and zeros among its entries are refused.
- A block uses the smallest format that has room. T holds 512, 1,536, 3,072, 6,144 or 12,288 groups. KM has one format, with $Z=8{,}192$. M holds up to four runs, and the cycle's terminals hold 4,095 transactions. All formats have equally many layers (Theorem J).
- The proof's length is capped, and it is checked only under a valid block header. The header binds the proof, and no transaction identifier depends on it. Provers retry after an abort.
- No layer draws challenges from its own Keccak slice, and every root is ground by at least 17 bits, as the figures for Theorem B assume. A digest has at most 18 bits ground to zero and left unsent (Section 2 of the terminal's options).
- A registry lists the BLAKE3 counters, the Keccak slice numbers and the personalization string of $\mathrm{G}$, which differs from the top's. No other code uses these slices. Besides the ranks, the registry lists every counter that the children's circuits and [the proofs inside them](../short-proofs/recursive-inner-proofs.md) use.

## 9. Related work

[A separate construction of ours](keccak-layer-tower.md) stacks hidden Keccak layers in the same way, over another inner proof, and extracts one hidden layer from collision resistance. [Chen, Bünz, Boneh and Zhang](https://eprint.iacr.org/2022/1355) shorten the opening proofs of the Orion commitment, in part by hashing the opened columns inside its outer proof. [Belling, Soleimanian and Bégassat](https://eprint.iacr.org/2022/1072) embed a public-coin verifier in a SNARK with short inputs to the Fiat–Shamir hashes for its challenges, and [Chen](https://eprint.iacr.org/2025/1905) builds a lattice-based SNARK from folding with no Fiat–Shamir hash in any circuit.

Theorem B pools openings as [Chiesa, Dall'Agnol, Guan and Spooner](https://eprint.iacr.org/2023/1737) do for interactive arguments from vector commitments, and [Chiesa et al.](https://eprint.iacr.org/2024/1434) give upper and lower bounds for the security of Kilian's protocol by rewinding. [Attema, Fehr and Klooß](https://eprint.iacr.org/2021/1377) rewind through many rounds of Fiat–Shamir, for special-sound protocols, at a loss that is only linear in the number of queries.

Lemma SG idealizes the permutation under a sponge, as [Chiesa and Orrù](https://eprint.iacr.org/2025/536) do in their analysis of Fiat–Shamir from duplex sponges.

Deferring a verifier's expensive claims is the idea of [Bowe, Grigg and Hopwood](https://eprint.iacr.org/2019/1021), which [Bünz, Chiesa, Mishra and Spooner](https://eprint.iacr.org/2020/499) develop into accumulation schemes.
