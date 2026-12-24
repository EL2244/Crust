# The builder variant of the prime design: history indexed by proofs

In [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, time is divided into *epochs*, and validators [forget the old ones](../../05-sets.md). To spend an old *note*, or hidden coin, its owner must prove that it was not spent in any of them. So somebody has to index those epochs, and Tachyon lets [anyone do it, untrusted, while the epoch runs](../../goals.md#r24). The [prime design](prime-design.md), which keeps Tachyon's layout on a hash-based recursive proof, instead has validators sort each epoch once it has closed. Can hashes do the job Tachyon's way?

This page specifies a variant in which outside *builders* do it, by a radix sort that they prove piece by piece. At the end, a single cell of at most 64 values shows that a given value is absent from a whole epoch. The price is unpaid proving, where a validator's sort takes seconds. At ten payments per second the index [takes](../../code/systems/prime-consensus-rules/hours.out) 6.2 core-hours per epoch, and the proofs that lead from one stamp to a later one take 7 more. The variant also departs from [the prime design's rules](prime-design-rules.md) in how it makes notes unique, and in how its circuits compare sets.

We prove on paper that the variant keeps funds safe (Section 8). Take one chain under one set of steps, with circuits that enforce those steps. Given the witnesses of the accepted proofs, and unless the hash or a randomized test fails, the shielded pool creates no value, no note is spent twice, and a note is spent only with the signatures of its account. Three lemmas lead up to this. When the pieces of an index are packed under one proof, only genuine pieces can be taken out again. A circuit that fuses many steps, with certain shortcuts, proves nothing to a validator that the steps could not prove one by one, apart from a limit on padding. And with an ideal hash, making the randomized test fail without a collision or a preimage takes a classical attacker far more work than finding a collision.

## Sorting an epoch inside proofs

Each *action*, a spend or an output, publishes two values called *tachygrams*. They reach the chain in *stamps*, each a proof together with the values that it covers. A note has a different *nullifier* for each epoch, and a spend's tachygrams are two of these. So the spender's task is to show that a nullifier is not among an epoch's tachygrams.

An epoch may have millions of them, and one proof handles only thousands. Tachyon splits them into buckets, level by level, by whether a value plus an offset is a square, as [the lattice-node design](lattice-node-design.md) describes. We keep that plan, with bits of a hash in place of squares. The builder picks a hash key, which gives every value a string of bits, its *route*. It then alternates two moves. It *joins* the sets from two adjacent parts of the chain, and it *halves* the result by the next bit of the route. Take an epoch with four stamps of equal size.

1. Join stamps 1 and 2, and halve by the first bit. Do the same with stamps 3 and 4. Each of the four new sets covers half of the epoch and half of the routes.
2. Join the two sets whose routes begin with 0, and halve by the second bit. Do the same for 1. Each of the four sets now covers the whole epoch and a quarter of the routes, such as those that begin with 01.

If the routes are evenly spread, no proof handles much more than two stamps' worth. And the first proofs could be made before stamp 3 existed.

Each final set is stored as a *bank* of 256 *cells*, where the next eight bits of a value's route choose its cell. A nullifier can then be in only one cell of one bank, so opening that cell settles whether it was published. A badly chosen key can only make something overflow, and leave the builder without a proof.

What stops a builder from skipping a stamp? The chain keeps a running hash of the stamps' tachygrams, the *anchor*. Every set carries the anchors at its two ends, and two sets join only if their ends meet. Unless the hash fails, a bank that left out a stamp would end at an anchor that the chain never had. So would any spend built on it, and validators would refuse that spend.

## 1. Words and hashes

A *word* is 32 bytes. $H_t$ is one hash function under the tag $t$. Each tag takes a fixed number of arguments, and lists carry their length. We assume that nobody finds a collision, within or across tags, or an output of 0, and that $H_t$ is a PRF when any of its words is secret. $\mathsf{B2}$ is BLAKE2b with 32-byte outputs, which gives transaction ids (txids).

The *sighash* $m$ is the word through which signatures cover a transaction. It hashes what the txid hashes (Section 5), including the *branch*, or version of the consensus rules. It also hashes the amount and owner of every transparent (public) input.

Integers are unsigned and have 64 bits, except that the balance $\mathsf{vBal}$ is signed and the running sum $\mathsf{net}$ lies in $\mathbb{Z}/2^{72}$. Values are at most $`\mathsf{MAX}<2^{51}`$. Heights have 32 bits and an epoch has $E=4096$ blocks, so the last epoch is $\mathsf{ELAST}=2^{20}-1$.

The route $R_0.x$ of a word $x$ under the builder's *routing word* $R_0$ is a fixed function of the two, with 64 bits. Each prefix of up to 40 bits is a universal hash keyed by $R_0$. One choice is 64 bits of their product in $\mathrm{GF}(2^{256})$, in any basis. Our circuits read each word as four elements of $K=\mathrm{GF}(2)[X]/(X^{64}+X^4+X^3+X+1)$, and take

```math
R_0.x=r_0x_0+X^3r_3\,x_1+X^3r_2\,x_2+X^3(r_1+r_3)\,x_3,
```

the constant coefficient of the product modulo $z^4+z^2+Xz+X^3$. That costs four products in $K$ for each word. For $x\ne x'$, the difference of the two routes is a nonzero $K$-linear form in $R_0$, so $k$ given bits of them agree for less than a $2^{-k}$ share of the nonzero $R_0$. Universality spreads words that were chosen without knowledge of $R_0$, while safety needs only that the route is a function. Our counts of steps ask for more than universality: they take the routes of tachygrams, which are hash outputs, as uniform.

## 2. Keys, notes and roots

An account is one word, $`\mathsf{avk}=H_{\mathsf{pol}}(\mathsf{alg},t,\mathsf{kr},\mathsf{hv})`$. It fixes a signature scheme $\mathsf{alg}$, a depth-4 Merkle tree $\mathsf{kr}$ of keys, and the number $t$ of them that must sign, with $1\le t\le 16$. Each leaf is 0 or $`H_{\mathsf{kl}}(\text{key digest},\mathsf{uw})`$, where the digest is the key itself if that is a word, and otherwise its hash under a tag of its own. The *upgrade word* $\mathsf{uw}$ is reserved for a later change of scheme. The word $`\mathsf{hv}=H_{\mathsf{hv}}(\mathsf{vr})`$ hashes a secret viewing root, and each address takes $`(\beta,\mathsf{nk})=\mathrm{PRF}_{\mathsf{vr}}(\text{index})`$. How these secrets arise is left to wallets: only the step AuthSign opens $\mathsf{avk}$, and no step opens $\mathsf{hv}$.

The shielded part of a transaction is its *bundle*. Besides its actions, a bundle sets aside an amount $\mathsf{feemax}$ for the fee. What the fee does not use comes back as a new note, the *fee change*.

| Word | Role |
| --- | --- |
| $`\mathsf{ak}=H_{\mathsf{ak}}(\mathsf{avk},\beta)`$ | An address's spend key |
| $`\mathsf{pk}=H_{\mathsf{pk}}(\mathsf{ak},\mathsf{nk})`$ | The key to which notes are paid |
| $`\mathsf{cm}=H_{\mathsf{cm}}(\mathsf{rcm},\mathsf{pk},v,\psi)`$ | The commitment to a note of value $v$, with randomness $\mathsf{rcm}$. An output takes $\psi=\mathsf{rk}$ |
| $`\mathsf{pad}=H_{\mathsf{pad}}(\mathsf{rcm},\mathsf{pk},v,\psi)`$ | An output's tachygrams are $\mathsf{cm}$ and $\mathsf{pad}$ |
| $`\mathsf{nid}=H_{\mathsf{nid}}(\mathsf{cm},e_0)`$ | The note's identity, where $e_0$ is the epoch of the block that published $\mathsf{cm}$ |
| $`\mathsf{mk}=H_{\mathsf{mk}}(\mathsf{rcm},\mathsf{nk},\mathsf{nid})`$ | The key to its nullifiers |
| $`\mathsf{nf}_e=H_{\mathsf{nf}}(\mathsf{mk},e)`$ | Its nullifier for epoch $e$. A spend's tachygrams are $`\mathsf{nf}_e`$ and $`\mathsf{nf}_{e+1}`$ |
| $`\alpha=H_{\mathsf{sp}}(\theta,\mathsf{nid})`$ or $`H_{\mathsf{ou}}(\theta,\mathsf{rcm},\mathsf{pk},v)`$ | A commitment to a spend or an output, with randomness $\theta$ |
| $`\mathsf{rk}=H_{\mathsf{rk}}(\alpha,\mathsf{au})`$ | What an action shows in place of a key. The word $\mathsf{au}$ says who must approve: the note's $\mathsf{ak}$ for a spend, and for an output any word $`H_{\mathsf{ak}}(\mathsf{avk},\beta)`$ of the approving account |
| $`\mathsf{fcw}=H_{\mathsf{fcw}}(H_{\mathsf{fm}}(\mathsf{feemax},r),\mathsf{au})`$ | The *fee-cap word*, which does the same for the fee. Here $`r=H_{\mathsf{fb}}(\mathsf{pk},\mathsf{rcm})`$ |
| $`\mathsf{cm}_{\mathsf{chg}}=H_{\mathsf{cm}}(H_{\mathsf{cg}}(\mathsf{rcm},e),\mathsf{pk},\mathsf{feemax}-\mathsf{fee},\mathsf{fcw})`$ | The commitment to the fee change, which is one more tachygram |

### What makes a note unique

If two notes shared their nullifiers, spending one would destroy the other, and we want [consensus to rule that out](../../goals.md#r42). The prime design does so by putting the creating txid in $\psi$. Here a note is the pair $(\mathsf{cm},e_0)$, as it is in [the lattice-node design](lattice-node-design.md), which follows Tachyon with Module-SIS folding. Validators refuse a tachygram that they have seen in this epoch or the last (rule C6), so the pair never repeats. A commitment that is published again later is a new note, with new nullifiers.

That refusal could be used to block a payment, by publishing its commitment first. This is why an output's $\psi$ is its $\mathsf{rk}$, and the fee change's is $\mathsf{fcw}$. Whoever publishes the $\mathsf{cm}$ or $\mathsf{pad}$ must show that word too, and needs the approval of the account behind it.

The price is that a spend depends on $e_0$. A reorganization that moves a note across an epoch boundary voids the approvals of its spend, so wallets act on final blocks. The spend of an unmined note must be approved on a guessed epoch. Appendix B of [the prime design](prime-design.md) compares the two rules.

Each *plan*, a payment laid out [for approval on a signing device](prime-device-spec.md), draws fresh words $\theta$, $\mathsf{rcm}$ and $k$, where $k$ is the randomness behind the $\mathsf{au}$ of its outputs and of $\mathsf{fcw}$. So if a wallet rebuilds a stalled payment from other notes, both transactions can be mined, and it pays the same debt twice. If it reuses the three words, the outputs' tachygrams repeat. Then C6 refuses the second transaction for as long as it remembers the first, but the two are linked.

### Roots and approvals

A validator reads a bundle as a list of claims, and hashes each claim to a word, its *root*.

- For each action, $`d=H_{\mathsf{dg}}(\mathsf{rk},\mathsf{tg},\mathsf{tg}')`$ claims that it is a valid spend or output with these tachygrams. The prover may hash the pair in either order, and either order parses, but validators hash it in ascending byte order.
- The root $`f=H_{\mathsf{fee}}(\mathsf{fcw},\mathsf{fee},\mathsf{cm}_{\mathsf{chg}},\mathsf{vBal},e)`$ claims that the bundle balances, when $\mathsf{vBal}$ and the fee leave the shielded pool.
- The *approval roots*, $`a=H_{\mathsf{au}}(\mathsf{rk},m)`$ for each action and $`\mathsf{aF}=H_{\mathsf{af}}(\mathsf{fcw},m)`$, claim that these words were approved for this transaction.

If $A$ is the canonical list of these roots (Section 3), the whole bundle comes down to one *bundle word*, $`\mathsf{wd}=H_{\mathsf{wd}}(A)`$.

In $f$ and in the fee change, $e$ is the epoch of the stamp's anchor. [The privacy theorem for this variant](../zero-knowledge/ideal-real-privacy-lifting.md) relies on this *epoch rule*. Its Appendix B also adds a last epoch $\mathsf{emax}$ to $`H_{\mathsf{fm}}`$, which the fee step tests against $e$.

To approve some words $w_i$, an account chains them, as $`c_0=H_{\mathsf{c0}}()`$ and $`c_i=H_{\mathsf{c}}(c_{i-1},\mathsf{kind}_i,w_i)`$, where each kind is $\mathsf{rk}$ or $\mathsf{fcw}$. With $c$ the last link, it signs $`M=H_{\mathsf{msg}}(m,c,\mathsf{avk})`$.

## 3. Names

A set passes from one proof to the next as a hash, its *name*. The *members* of a name $N$, written $\operatorname{mem}N$, are the multiset of nonzero words under it. Zeros are padding.

- A *list* is $`H_{\mathsf{list}}(\mathsf{kind},\mathsf{depth},\mathsf{root})`$, where the root is that of a full binary $`H_{\mathsf{nd}}`$ tree of this depth over *chunks* $`H_{\mathsf{ch}}(\text{16 words})`$. The depth is at most 9, so a list holds up to 8,192 words. The kind is $\mathsf{tg}$ for all lists of tachygrams, $\mathsf{act}$ for roots, $\mathsf{anc}$ for anchors and $\mathsf{wd}$ for bundle words. The *canonical* list $L(\mathsf{kind};t_1,\dots,t_k)$ has its words in strictly ascending byte order, then zeros, at the least depth that fits. The empty one, of whichever kind is needed, is $\mathsf{eps}$.
- A *join* $`H_{\mathsf{jn}}(N,N')`$ has the members of both names.
- A bank is an $`H_{\mathsf{bn}}`$ tree of depth 8 over 256 cells. Each cell is an $`H_{\mathsf{nd}}`$ tree of depth 2 over four chunks, and so holds 64 words.

A name *opens whole* if the witness holds every preimage down to all its words. A word $x\ne 0$ is in a name *by a path* if the witness holds the preimages through any joins, and then down the full depth of a list or bank, to a place that holds $x$.

An ordered sequence is hashed as a chain $s(e;x_1,\dots,x_k)$, which starts at $`s_0=H_{\mathsf{s0}}(e)`$ and continues with $`s_i=H_{\mathsf{sq}}(s_{i-1},x_i)`$.

A stamp in a block of epoch $e$ moves the anchor from $a$ to $`H_{\mathsf{st}}(a,e,n)`$, where $n$ is the canonical list $\mathsf{cT}$ of its tachygrams. We call this a *tick*. If $\mathsf{final}(e-1)$ is the last anchor of one epoch, the next begins at $`\mathsf{entry}(e)=H_{\mathsf{ep}}(\mathsf{final}(e-1),e)`$.

## 4. Steps

An *object* is a proved statement, made of a type and a *header* of a few words. A *step* takes a witness and up to two objects, its *children*, tests some conditions, and outputs a new object. A *derivation* is a finite directed acyclic graph (DAG) of the steps in the tables below, in which every child is the output of a step. The conditions are exact, and Section 7 says how circuits enforce them.

The tables are pseudocode. `[T]` is a child of type T, `[T]?` is one that may be absent, and the children are called `L` and `R`, or just `L` if there is one. As before, `L(kind;words)` is a canonical list. Parentheses after a step hold the witness, and `_` is any value. Every name in an equation between multisets opens whole.

Besides its own conditions, a step makes these *general checks* and no others.

- Its children are those shown, and its words and names follow Sections 1–3 and the limits on lists and sizes in rule N2 of Section 7.
- Every epoch in a header or witness is at most `ELAST`, and `cm`, `pad`, `nf` and `cm_chg` are nonzero.
- The field `dep`, which counts how deeply a name's joins are nested, is at most a parameter `DJ`. We set it to 20, and builders join in balanced order.

### Indexing an epoch

`Heap(e,a0,a1,dep,S)` says that stamps of epoch `e` lead from the anchor `a0` to `a1`, and that `S` names their tachygrams. `Routed(e,a0,a1,R0,depth,bits,dep,S)` keeps those of them that remain after `depth` halvings, where bit `j` of `bits` is the side taken at level `j`. `Bank(e,as,an,R0,depth,bits,B)` says the same of a whole epoch, from its entry `as` to the next entry `an`. The route of a word `x` selects the cell numbered by bits `depth` to `depth+7` of `R0.x`.

| Step | Conditions | Output |
| --- | --- | --- |
| `HeapStart(a0,e,n)` | `n≠eps`; `a1=H_st(a0,e,n)` | `Heap(e,a0,a1,0,n)` |
| `HeapAdd[Heap](n)` | `n≠eps` | `Heap(e,a0,H_st(a1,e,n),dep+1,H_jn(S,n))` |
| `HeapRoute[Heap](R0)` | `R0≠0` | `Routed(e,a0,a1,R0,0,0,dep,S)` |
| `StampRoute(a0,e,n,R0)` | HeapStart, then HeapRoute | `Routed(e,a0,a1,R0,0,0,0,n)` |
| `EmptyRoute(a,e,R0)` | `R0≠0` | `Routed(e,a,a,R0,0,0,0,eps)` |
| `RoutedJoin[Routed][Routed]` | Equal `e,R0,depth,bits`; `L.a1=R.a0` | `Routed(e,L.a0,R.a1,R0,depth,bits, 1+max dep, H_jn(L.S,R.S))` |
| `Halve[Routed](S0,S1)` | `depth<32`; `mem S = mem S0 + mem S1`; bit `depth` of `R0.x` is 0 on `mem S0` and 1 on `mem S1`. A side may be empty | `Halves(e,a0,a1,R0,depth,bits,S0,S1)` |
| `Choose[Halves](b)` | `b` is a bit | `Routed(e,a0,a1,R0, depth+1, bits+b·2^depth, 0, Sb)` |
| `Store[Routed](a',B)` | `e<ELAST`; `a0=H_ep(a',e)`; `mem S = mem B`; every member `x` of `B` lies in the cell that its route selects | `Bank(e,a0,H_ep(a1,e+1),R0,depth,bits,B)` |

Whoever learns $R_0$ while the epoch runs can grind commitments against it. At ten payments per second [an epoch fills 4,096 banks](../../code/systems/prime-consensus-rules/builder/epoch.out), with 26 words to a cell on average. So some 39 commitments, at $2^{20}$ tries each, overflow a chosen cell and force more halving. Halving stops after 32 levels, and there 65 commitments at $2^{40}$ tries each, about $2^{46}$ in all, overflow a cell for good. No bank under $R_0$ then covers that cell's 32-bit prefix. A builder therefore draws a new $R_0$ for each epoch and keeps it, with the objects whose headers hold it, to itself until the epoch closes. [The lattice-node design](lattice-node-design.md) treats a secret offset in the same way.

### Trees of banks

A busy epoch has many banks, each with its own proof. The next steps pack them under one proof, and take any of them out again. Write $\mathsf{nt}=(e,\mathsf{as},\mathsf{an},R_0)$ for the fields that they share. `Tree(nt,rt)` holds the root of a Merkle tree of arity four, whose leaves are `H_bk` of the banks' headers. Since a step has only two children, each node is assembled from two Pairs. A Range does the same one level up, as a binary tree of headers, so that one child can serve many epochs. It holds Trees, or the Segs and Stretches defined further on.

| Step | Conditions | Output |
| --- | --- | --- |
| `BankPair[Bank][Bank]` | Equal `nt`; `x,x'` are `H_bk` of the headers of `L,R` | `Pair(nt,x,x')` |
| `PairJoin[Tree][Tree]` | Equal `nt` | `Pair(nt,L.rt,R.rt)` |
| `TreeJoin[Pair][Pair]` | Equal `nt` | `Tree(nt,H_bt(L.x,L.x',R.x,R.x'))` |
| `Raise[Tree]` | | `Tree(nt,H_bt(rt,rt,rt,rt))` |
| `TreeDown[Tree](levels)` | Exactly `LV` levels, from `r_0=rt`. Level `i` has four words and a place `j` in `0..3`, with `r_(i-1)=H_bt(u_0..u_3)` and `r_i=u_j` | `Tree(nt,r_LV)` |
| `TreeOpen[Tree](depth,bits,B)` | `depth≤32`; `bits<2^32`; `rt=H_bk(nt,depth,bits,B)` | `Bank(nt,depth,bits,B)` |
| `RangeStart[T]` | `T` is Tree, Seg or Stretch, each with its own tag `H_rl,T` | `Range(H_rl,T(header))` |
| `RangeJoin[Range(l)][Range(r)]` | | `Range(H_rn(l,r))` |
| `RangeEmpty` | | `Range(0)` |
| `RangeSub[Range](l,r,b)` | The root is `H_rn(l,r)`; `b` is a bit | `Range(l)` or `Range(r)`, by `b` |
| `RangeOpen[Range](T,header,path)` | `T` is Tree, Seg or Stretch. The path leads from the root through at most 40 `H_rn` nodes to `H_rl,T(header)` | `T(header)` |

The parameter `LV` is at least 1, and we set it to 4. A builder repeats the last object of a level to fill a group of four. It then applies Raise until the height is a multiple of `LV`, so that descents end at a leaf.

No step tests the order, number or height of the leaves, and no header holds a height. The tags make such tests unnecessary, since a leaf cannot be passed off as a node, or a node as a leaf.

**Lemma (opened banks).** In a derivation whose hash calls show no collision and no output 0, every Bank has the header of a Bank that some Store of the derivation outputs. And every object that RangeOpen outputs has the type and header of an object below it, which is the child of a RangeStart.

*Proof.* An object is *below* another if the second is derived from it. We define two kinds of word inductively. A word is *good* for $\mathsf{nt}$ if a call in the derivation outputs it, either as $`H_{\mathsf{bk}}`$ of a Store's output header that begins with $\mathsf{nt}$, or as $`H_{\mathsf{bt}}`$ of four words that are good for $\mathsf{nt}$. A word is *sound* for an object $O$ if it is 0 or a call outputs it, either as $`H_{\mathsf{rn}}`$ of two words that are sound for $O$, or as $`H_{\mathsf{rl},T}`$ of the header of an object of type $T$ below $O$ that is the child of a RangeStart. What is sound for $O$ is sound for every object above it.

We show by induction over the derivation that each Bank is as claimed, that the two words of a Pair and the root of a Tree are good for their $\mathsf{nt}$, and that the root of a Range is sound for it. Store, BankPair, PairJoin, TreeJoin, Raise, RangeStart, RangeJoin, RangeEmpty and the identity step Id keep this true by definition.

Only four other steps output these types, and each makes a call whose output is a good or sound word. That word is not 0, and it has only one preimage, tag included. So TreeDown and RangeSub pass to good or sound arguments. RangeOpen does so all along its path, and ends at the header of an object below it. If that is a Tree, its root is good by induction. And the arguments of TreeOpen's call are a header that a Store has output. ∎

### From banks to an unspent note

The sort pays off in one condition. For a word `x` and a Bank, `Abs(x)` says that `x≠0`, that bits 0 to `depth-1` of `R0.x` spell `bits`, and that the cell selected by this route, reached by a path and opened whole, does not hold `x`.

A segment `Seg(as,es,en,an,s)` strings such facts together. It covers the epochs `es` to `en-1`, from the entry `as` to the entry `an`, and the chain `s` holds one absent word for each. Making it takes no keys, so a wallet can hand the work to an untrusted *sync service*. The wallet then uses the note's Secret to check that those words are its nullifiers, which gives a Clear. Together with the note's inclusion this gives `Live(nid,e,a)`: the note exists at the anchor `a`, and was unspent before epoch `e`.

Within an epoch, a proof moves to a newer anchor along a `Stretch(a0,a1,dep,M)`. This is a run of ticks from `a0` to `a1`, and `M` names the anchors that they reach.

| Step | Conditions | Output |
| --- | --- | --- |
| `ClearOpen[Bank](x)` | `e<ELAST`; `Abs(x)` | `Seg(as,e,e+1,an,s(e;x))` |
| `ClearExtend[Seg][Bank](x)` | `R.e<ELAST`; `L.an=R.as`; `en=R.e`; `Abs(x)` | `Seg(L.as,es,en+1,R.an,H_sq(s,x))` |
| `ClearJoin[Seg][Seg](xs)` | The *boundaries meet*: `L.an=R.as` and `L.en=R.es`. The sequence `xs`, which has no name and no limit of its own, has `R.en-R.es` words; `R.s=s(R.es;xs)` | `Seg(L.as,L.es,R.en,R.an,s')`, where `s'` is `L.s` extended by `xs` |
| `NoteStart(v,psi,rcm,ak,nk,e0)` | `v≤MAX`; computes `pk,cm,nid,mk` | `Secret(nid,cm,e0,pk,v,mk)` |
| `Bind[Seg][Secret]` | `s=s(es;nf_es..nf_(en-1))` | `Clear(nid,cm,e0,as,es,en,an)` |
| `LiveOpen[Secret](a',n)` | `n` is a list; `cm` is in `n` by a path | `Live(nid,e0,H_st(a',e0,n))` |
| `OldLiveOpen[Clear][Bank]` | Equal `as,an`; `es=e0=R.e`; `en=es+1`; `cm` is in `B` by a path | `Live(nid,en,an)` |
| `LiveExtend[Live][Clear]` | Equal `nid`; `es=e`; `as=a` | `Live(nid,en,an)` |
| `LiveCross[Live][Clear]` | Equal `nid`; `es=e`; `en=es+1`; `an=H_ep(a,en)` | `Live(nid,en,an)` |
| `StretchStart(a0,e,n)` | `n≠eps`; `a1=H_st(a0,e,n)` | `Stretch(a0,a1,0,L(anc;a1))` |
| `StretchJoin[Stretch][Stretch]` | `L.a1=R.a0` | `Stretch(L.a0,R.a1, 1+max dep, H_jn(L.M,R.M))` |
| `LiveShift[Live][Stretch]` | `a=a0`, or `a` is in `M` by a path | `Live(nid,e,a1)` |

### From notes to a stamp

`Act(a,net,A)` is a set of actions at the anchor `a`, with their net value and the list `A` of their roots. A spend and an output each enter it through an intermediate header, SpH or OuH. FeeJoin checks the balance and turns the Act into an unfinished bundle, `Bun(a,last,A)`. FeeStart makes a bundle that has no actions.

`Auths(s,o,A)` holds one account's approval of one transaction, and `s` records how far checking has got. AuthSign runs once for each of the `t` signatures, at increasing *seats* in the account's tree of keys. AuthWalk then unwinds the signed chain and collects the approval roots. AuthJoin adds them to the bundle in increasing order of `o`, a hash of the account and the sighash, so that no account joins twice for one transaction.

| Step | Conditions | Output |
| --- | --- | --- |
| `SpendAttach[Live][Secret]` | Equal `nid`; `v≤MAX`; `e<ELAST` | `SpH(nid,nf_e,nf_(e+1),a,pk,v)` |
| `SpendRoot[SpH](theta,ak,nk)` | `pk=H_pk(ak,nk)` | `Act(a,+v,L(act;d))` |
| `OutputAttach(rcm,pk,v)` | `v≤MAX` | `OuH(rcm,pk,v)` |
| `OutputRoot[OuH](theta,au,a)` | Computes `alpha,rk`, and then `cm,pad` with `psi=rk` | `Act(a,-v,L(act;d))` |
| `ActSum[Act][Act](A)` | Equal `a`; `mem A = mem L.A + mem R.A` | `Act(a,L.net+R.net,A)` |
| `ActExtend[Act or Bun][Stretch]`, `StampExtend[Stamp][Stretch]` | `a=a0`, or `a` is in `M` by a path | The same object at `a1`. These two steps are the *lifts* |
| `FeeJoin[Act]` `(pk,rcm,feemax,au,fee,vBal,e,A)` | Computes `fcw,cm_chg,f`; `fee≤feemax≤MAX`; `abs(vBal)≤MAX`; `net=vBal+feemax`; `mem A = mem L.A + {f}` | `Bun(a,0,A)` |
| `FeeStart(pk,rcm,au,a,e)` | Computes `fcw,cm_chg,f` with `feemax=fee=vBal=0` | `Bun(a,0,L(act;f))` |
| `AuthSign[Auths]?` `(alg,t,kr,hv,m,c,key,uw,path,sig)` | With no child, `place=-1`, `left=t`, `A=eps` and `o=H_on(avk,m)`. With one, `s=H_as(avk,m,c,place,left)` and `left≥1`. In both cases `alg<256`; `1≤t≤16`; the path shows the key's leaf under `kr` at a seat `place'>place` in `0..15`; `Verify(alg,key,H_msg(m,c,avk),sig)` | `Auths(H_as(avk,m,c,place',left-1),o,A)` |
| `AuthWalk[Auths](A')` | `s=H_as(avk,m,c_i,_,0)` or `s=H_aw(avk,m,c_i)`. One or more links lead back from `c_i` to `c_j`. Each link's word opens, by its kind, as an `rk` or `fcw` with `au=H_ak(avk,_)`. `mem A' = mem A +` their approval roots | `Auths(0,o,A')` if `c_j=c_0`, and otherwise `Auths(H_aw(avk,m,c_j),o,A')` |
| `AuthJoin[Bun][Auths](A)` | `s=0`; `o>last`, as whole words; `mem A = mem L.A + mem R.A` | `Bun(a,o,A)` |
| `Close[Bun]` | | `Stamp(a,L(wd;H_wd(A)))` |
| `Gather[Stamp][Stamp]?(Y,D)` | Equal `a`; `mem Y + mem D = mem L.Y + mem R.Y`, where an absent child counts as `eps` | `Stamp(a,Y)` |
| `Id[T]` | `T` is Stamp, Bun, Act, Auths or Range | The same object |

Close turns a bundle into one word, and a stamp lists one word per bundle. As in [the lattice-node design](lattice-node-design.md), each word is a claim that is true by itself. So Gather, which merges stamps, may also *cut* any words from them, and needs no proof for the list `D` of words that it drops. No step opens a bundle word or turns a Stamp into another type, so a bundle cannot be split.

Anyone may run FeeStart and Close, and no step tests the order of a list. It is the validator who insists on the right roots in the right order, by computing each bundle word for itself (rule C5). Act, Bun and Stamp need no list of tachygrams either. The roots $d$ and $f$ fix them, and validators hash $\mathsf{cT}$ outside the circuit.

### Fused steps

Each run of the prover, a *recursive step*, has to verify its children's proofs, so it is worth *fusing* many steps into one run. The fused step Read, for example, takes one Range and repeats RangeOpen, TreeDown, TreeOpen and ClearExtend over many epochs.

A fused step also takes shortcuts. To add up four Acts by the tables takes three ActSums, and hashes two intermediate lists that nobody else will see. A circuit would rather test once that the final list is the sum of the four. But we would like to reason about the tables alone. So we list the shortcuts that are allowed, and prove that they can be undone.

The witness of a recursive step switches on some of the circuit's *slots*. This picks a finite DAG of *instances* of steps, from the tables or from the cursor steps below. It must meet four rules.

**(X1) Wiring.** One instance gives the output, unless a child is merely passed on. That happens in *import*, which moves a proof between circuit sizes, in *mask*, which hides its witness, and in *wrap*, which turns it into a *block proof* that cannot be merged again. These three keep the type and header, and count as no instance. Every input of an instance has the type that the step names, and is a child, the output of another instance, or a header taken from a Bag (below). A slot that is off adds no word, value or state. A word 0 under `H_rn` counts as RangeEmpty.

**(X2) Conditions.** Every condition of every instance, including the general checks, is tested on the header words that its inputs carry, with $\mathsf{net}$ in $\mathbb{Z}/2^{72}$. The only exceptions are (X3) and (X4).

**(X3) Hashes left out.** The following hashes may be left out of objects other than the output, if no instance reads the missing word.

- (a) The chain `s`, in a run of ClearOpen, repeated ClearExtend and Bind, where each `x` is computed as `H_nf(mk,e)` from its Bank's epoch and the Secret that Bind reads.
- (b) The name of a Stretch. Take $k\le 2^{\mathsf{DJ}}$ ticks $`a_{i+1}=H_{\mathsf{st}}(a_i,e_i,n_i)`$ for $`0\le i<k`$, with each $n_i\ne\mathsf{eps}$ and each $e_i$ in range. If $a=a_i$ for some $i\le k$, they stand for a Stretch and a lift or LiveShift from $a$ to $a_k$.
- (c) The join made by RoutedJoin or HeapAdd, if the object goes through nothing but HeapRoute and RoutedJoin to one Halve, Store or Flatten (below). That instance opens all the joined parts whole, or leaves this to the next one under (d).
- (d) The list `S` of a Flatten, if its Flat goes straight to one Halve or Store. Flatten then tests only the fields. The Halve or Store opens whole, in place of `S`, the names of Flatten's inputs, or their joined parts under (c), and the Flat's members are by definition the sum of theirs. So one recursive step can join and halve two objects, each a Routed or a Flat.

**(X4) List trees.** Instances that emit or pass on lists of one kind, $\mathsf{act}$, $\mathsf{wd}$ or $\mathsf{anc}$, may be grouped into a tree. Each inner object is used once, by an instance of the tree, and its list is never hashed to a name. The *leaves* are the named lists that enter and the words that the steps add: $d$, $f$, approval roots, the word of Close, and the anchor of StretchStart. An $\mathsf{anc}$ tree is a single StretchStart. Close belongs to a $\mathsf{wd}$ tree, and the list that it hashes must have a name. The tree's output may be any list $N$ of its kind with

```math
\operatorname{mem}N+\sum_D\operatorname{mem}D=\text{the sum of the leaves},
```

where dropped lists $D$ occur only in $\mathsf{wd}$ trees. The circuit enforces this in one of four ways.

- *Test.* $N$, each $D$ and the named leaves open whole, and the equation is tested once, as in N2.
- *Pack.* The named leaves open whole, and $N$ is hashed from the leaves' words, each placed once, with zeros elsewhere.
- *Stack.* There are two named leaves and no added word. Each is opened one level, to show its depth, its root and the tree's kind. The roots are raised by empty subtrees to a common depth $`d<9`$. With $l$ and $r$ the two roots, $`N=H_{\mathsf{list}}(\mathsf{kind},d+1,H_{\mathsf{nd}}(l,r))`$.
- *Graft.* There is one named leaf, opened one level and raised to a depth $d\le 9$. A path of $d-h$ nodes leads to an empty subtree of height $h$. $N$ has the same siblings, over a subtree of height $h$ that is packed from the added words.

**Cursors.** A job that is too large for one recursive step passes its unfinished state to the next in a *cursor*. There are four cursor types, which C5, wrap, Id and RangeStart all refuse.

- A *Bag* carries several objects as one, for wide merges. Each of its five words is 0, a word of an input Bag, or `H_hd(type,header)` for an input that is not a Bag, with headers padded by zeros to one length. To *take* a header is to open a nonzero word under the tag `H_hd`.
- A *Flat* has the fields of a Routed, with `S` a single list. The step Flatten takes one or two objects, each a Routed or a Flat. With one it keeps the fields, and with two it applies RoutedJoin's conditions and fields, including `dep≤DJ`. It opens their names and `S` whole, and `mem S` is the sum of their members. Halve and Store accept a Flat in place of a Routed.
- A *BindCur* serves a long Bind. It holds a Secret's header and `(es,k,s)`, and starts from a Secret with `k=0` and `s=H_s0(es)`. Each move replaces `s` by `H_sq(s,nf_(es+k))` and adds 1 to `k`. Given a Seg with the same `es` and `s`, and with `en=es+k`, it yields Bind's output.
- A *JoinCur* serves a long ClearJoin. It holds `(s0,e,k,sL,sR)`, and starts with `k=0`, `sL=s0` and `sR=H_s0(e)`. Each move extends both chains by the same word and adds 1 to `k`. Given Segs whose boundaries meet, with `L.s=s0`, `R.es=e`, `R.en=e+k` and `R.s=sR`, it yields ClearJoin's output with the chain `sL`.

### Undoing the shortcuts

Two things stand in the way. First, a circuit tests a multiset equation by comparing two products at a random point (N2). We call it a *slip* if such a test passes on unequal multisets of nonzero words.

Second, we cannot always recover the same header. FeeStart outputs the canonical list of $f$, but under (X4) it may output, say, a list with $f$ in second place. Barring collisions and zeros, no derivation holds that Bun, because FeeJoin and AuthJoin make lists of at least two members. Closing it gives a bundle word that no derivation holds either. This does no harm, since every real bundle has at least two roots.

So call a word $`H_{\mathsf{wd}}(A)`$ *stray* if an instance of Close hashes $A$ and $A$ has exactly one member. An object $O'$ *matches* $O$ if their types and headers are equal, with three exceptions.

- The lists of an Act, Auths or Bun, and the name $M$ of a Stretch, need only have the same members.
- For a Stamp, $\operatorname{mem}Y'$ is $\operatorname{mem}Y$ with all stray words removed.
- The roots of two Ranges open to the same shape of tree, with 0 at the same leaves and matching objects at the others.

**Lemma (expansion).** From the witnesses of a finite DAG of recursive steps that meet (X1)–(X4), one can compute a collision, an output 0, a slip, or a derivation that holds a match for each of their outputs, cursors aside. In this derivation, N2's limit on the size of a test counts only nonzero words.

In the last case, if a recursive step outputs $\mathsf{Stamp}(a,Y)$ with $Y$ as C5 computes it, then the derivation holds that very Stamp. Its instances of NoteStart, OutputAttach, SpendRoot, OutputRoot, AuthSign and FeeStart are those of the recursive steps, with the same witnesses.

*Proof.* Assume that there is no slip, and no collision or output 0 among the hash calls, including those of C5 and those that we make below. Then multiset tests are exact, and the words that steps add to lists are nonzero. Two openings of a name agree, as do a path and an opening, since $`H_{\mathsf{list}}`$ hashes the kind and the depth.

We go through the recursive steps and their instances in order, building the derivation and keeping three invariants.

- (I1) Each object that is not a cursor has a derived match. An unnamed list is read as the multiset that we give it below.
- (I2) In both the given and the derived headers, each $\mathsf{act}$ or $\mathsf{wd}$ list, each $M$ and each Range root opens whole from the preimages met so far. A Range opens down to zeros and headers of earlier objects.
- (I3) Each nonzero word of a Bag is the digest of an earlier object. A Flat has a derived Routed with the same fields except for the name, which opens whole and has the same members. A BindCur has a derived Secret, and its chain is $`s(\mathsf{es};\mathsf{nf}_{\mathsf{es}},\dots,\mathsf{nf}_{\mathsf{es}+k-1})`$. A JoinCur has words $x_1,\dots,x_k$ that extend `s0` to `sL`, and `H_s0(e)` to `sR`.

By (X1) and (I3), each input of an instance is an earlier object, even if it is taken from a Bag. If the instance reads only words on which its inputs equal their matches, then by (X2) we can replay it as it stands. The other cases follow.

*Hashes left out.* We compute them. In (a), ClearExtend tests that each Bank's epoch is the next one, so the words are $`\mathsf{nf}_{\mathsf{es}},\mathsf{nf}_{\mathsf{es}+1},\dots`$, as Bind requires. In (b), we keep the object if $a=a_k$. Otherwise we run StretchStart on each tick and StretchJoin in balanced order, so that $\mathsf{dep}\le\mathsf{DJ}$. Then $a$ is either $a_0$ or a member. In (c), a join of names that open whole opens whole, with the sum of their members. In (d) there is nothing to compute, since no derivation holds a Flat. We need only (I3). Each input of Flatten has a derived Routed with its fields and members, by (I1) or (I3). That Routed, or the RoutedJoin of the two, has the fields of the new Flat, and its name opens whole with the members that (d) gives the Flat.

*Stretches and Ranges.* StretchJoin adds members, and so keeps matches. If a path shows $x$ in $M$, then $x$ is a member of the matching $M'$, which opens whole and so has a path to it. RangeStart and RangeJoin extend the openings on both sides. RangeSub and RangeOpen follow the opening of (I2), so the same turns in the match lead to a matching root or header.

*Cursors.* Starting or advancing a cursor keeps (I3). Its final use becomes the table's step on the derived Routed, Secret or sequence of words. The output is the same, since Halve and Store read a name only through its members. The derived join may hold far more padding than the Flat, which is why the size limit must ignore zeros.

*List trees.* Each of the four ways gives the equation of (X4) and an opening of $N$. For Stack and Graft, the opening extends those of the leaves from (I2), and empty subtrees have no members. A lone step on named lists is treated as a tree too, and if it keeps its list then $N$ is its leaf. An $\mathsf{anc}$ tree becomes its StretchStart. In an $\mathsf{act}$ tree, we give each inner object the sum of the leaves below it. This is part of $\operatorname{mem}N$, so it fits in a list of depth at most 9. We replay each step with such a list as its witness, or with the list that the step itself fixes. These steps read lists only through their members.

*Close.* This step does depend on a list's layout. Let its child be $\mathsf{Bun}(a,\mathsf{last},A)$, with match $\mathsf{Bun}(a,\mathsf{last},A')$. Below the match, lifts and Id lead to a FeeJoin, an AuthJoin or a FeeStart. In the first two cases we repeat that step with the witness $A$, and then repeat the lifts. This derives the child itself, and Close adds $`H_{\mathsf{wd}}(A)`$. In the third case $A$ has one member, so the word is stray. For a stray word, we close the match and drop its word by a Gather with one child.

*Trees of bundle words.* Here we drop words first, so that every inner list fits. Delete the stray words from both sides of the equation. Split each leaf into a kept part and a dropped part, so that the kept parts sum to $\operatorname{mem}N$ without its stray words. Drop the other parts at the leaves, by Gathers with one child. Then give each inner object the sum of the kept parts below it, and replay with $D=\mathsf{eps}$.

*The validator's list.* A bundle's canonical list holds both $f$ and $\mathsf{aF}$, so its word is not stray. For the $Y$ of C5, then, $\operatorname{mem}Y'=\operatorname{mem}Y$. One more Gather, with one child, output $Y$ and $D=\mathsf{eps}$, derives $\mathsf{Stamp}(a,Y)$. ∎

To apply the lemma to circuits we assume that they meet (X1)–(X4), which is the hypothesis of [correct circuits](../../conventions.md#from-proofs-to-witnesses). For (X1), a single bit must switch a slot's word, value and checks together. Where slots form a chain, those that are on must be a prefix, whose length fixes the end state and the count. [The prime design's rules](prime-design-rules.md) have a similar lemma without slips, since their multiset tests are exact.

### How likely is a slip?

Fix two unequal multisets of at most $2^{14}$ nonzero words each, and then draw the two challenges of N2 uniformly. Distinct nonzero words give linear factors that are not multiples of one another. So the two products differ as polynomials in the challenges, of degree at most $2^{14}$, and they agree at a random point with probability at most $2^{14}/2^{192}$.

A circuit gets its challenges by hashing. The prover can then try many inputs, and it can hash a name before it knows an opening. The next lemma charges for both.

**Lemma (slips).** Let $H$ and $\mathsf{B2}$ be independent random functions with 256-bit outputs. Let tests follow N2, and let no input $z$ fix more than $\tau$ of them. A classical attacker outputs the witnesses of a finite DAG of recursive steps. Suppose that the attacker and the evaluation of these steps together make at most $q$ distinct calls, whose inputs hold at most $n$ words in all. Then the probability that the calls hold a collision or an output 0, or that a test slips, is at most

```math
\frac{q(q+2n+1)}{2^{257}}+\frac{2^{14}\tau q}{2^{192}}.
```

*Proof.* Order the calls by the time at which they are first made. Each gives a uniform word, independent of the earlier ones. So there is a collision or an output 0 with probability at most $q(q+1)/2^{257}$. A call is *late* if its output is a word in the input of an earlier call, and some call is late with probability at most $qn/2^{256}$.

Take a call $`H_{\mathsf{z1}}(z)`$, and suppose that the calls before it hold no collision. One of its tests is *ready* if those earlier calls suffice to read the test from $z$ and to open all its names whole, with at most $2^{14}$ nonzero words on each side. The two multisets of a ready test are fixed before the call is answered. The answer $a'$ is uniform. Unless $`H_{\mathsf{z2}}(a')`$ has been called already, which would make our call late, its value is uniform and independent of $a'$. So a ready test with unequal sides passes with probability at most $2^{14}/2^{192}$, and there are at most $\tau q$ ready tests.

Now let a test slip, with no collision and no late call. Its challenges come from some call $`H_{\mathsf{z1}}(z)`$. The calls by which the step reads the test from $z$ and opens its names form a tree under that call, in which each output is a word in the input of the call above. Suppose that some of them were first made after $`H_{\mathsf{z1}}(z)`$, and take a highest one. The call above it came no later than $`H_{\mathsf{z1}}(z)`$, so it is late. Hence all were made before, and the test was ready. With no collision, the multisets read then are those of the witness, which are unequal. ∎

The second term reaches 1/2 at $q=2^{177}/\tau$, and our circuits make at most one test in a step, so that $\tau=1$. The first does so at about $q=2^{125.5}$ if calls average 16 words, so slips are not the limit. The bound is evidence about the rules rather than a security level, because the circuits compute $H$, and no circuit computes a random function.

For quantum queries, [the usual estimates](../../conventions.md#profiles-p1-and-p2) give about $2^{89}$ for a slip and $2^{85}$ for a collision, a margin of 4 bits where the classical one is about 50. The error of one try, $2^{-178}$, meets profile P1. Profiles P2 and PD would need a larger field or a repeated test.

## 5. Transactions and their ids

A bundle's *body* holds $\mathsf{vBal}$, the number $n$ of actions, their $\mathsf{rk}$ in ascending byte order, $\mathsf{fcw}$ and the memo. Then come the pairs of tachygrams, the fee and $`\mathsf{cm}_{\mathsf{chg}}`$. It holds no signature. The *stamp part* holds the anchor, $\mathsf{cT}$, the txids of the stamp's *guests*, and the proof. The guests are the other transactions that the stamp covers, which are *stripped* of their own stamp parts.

The txid binds the branch, the expiry, the ids of transparent inputs, the transparent outputs and a commitment to the bundle. It leaves out the pairs, the fee, $`\mathsf{cm}_{\mathsf{chg}}`$ and the stamp part, so it survives proving again and merging. The formulas in rule T3 of [the prime design's transparent rules](prime-transparent-spec.md) are an instance.

The flag byte, the bundle commitment and the digests are as in "Formats and checks" in [the prime design's rules](prime-design-rules.md). The *auth digest*, which covers what the txid leaves out, takes $\mathsf{B2}$ of the proof. So it can be opened to the names without the proof's bytes.

## 6. Consensus

A block at height $h$ lies in epoch $y=\lfloor h/E\rfloor$, and must meet these rules.

- **C1 (format).** Transactions parse and are in range, as in "Formats and checks", with exactly $n$ pairs. A transaction's branch is the chain's at $h$. Tachygrams are nonzero. If $n=0$ then $\mathsf{vBal}=0$. The expiry, a 32-bit height, is 0 or at least $h$.
- **C2 (cover).** The block's txids are distinct. The stamps' guest lists together name each stripped transaction of the block once, and nothing else. A stamp *covers* its own bundle and those of its guests.
- **C3 (anchor).** A stamp's anchor is $\mathsf{entry}(y-1)$, $\mathsf{entry}(y)$, or the anchor after an earlier block of epoch $y-1$ or $y$. An epoch's anchors start at its entry.
- **C4 (contents).** If a stamp covers $N$ actions in $B$ bundles, then $2N+B\le 8191$. Among them no $\mathsf{rk}$, no pair $(\mathsf{fcw},\mathsf{fee})$ and no tachygram repeats, and $\mathsf{cT}$ is the canonical list of their tachygrams.
- **C5 (proof).** The validator computes each covered bundle's word from its body, its $m$ and the epoch $e$ of the stamp's anchor. Let $Y$ be the canonical list of these words. The branch's proof key (N6) must accept the block proof of $\mathsf{Stamp}(\mathsf{anchor},Y)$.
- **C6 (window).** Each tachygram in turn is looked up in epochs $y$ and $y-1$. If it is there, the block is refused. Otherwise it is inserted into epoch $y$ before the next is looked up.
- **C7 (ticks).** The anchor advances at each stamp, in block order, and becomes $\mathsf{entry}(e+1)$ after the last block of epoch $e$, even if the epoch had no stamp, as in Section 3. For C3 and C5, the anchor after that last block is $\mathsf{final}(e)$, an anchor of epoch $e$.
- **C8 (balance).** A bundle adds $\mathsf{vBal}+\mathsf{fee}$ to its transaction's balance, and takes as much from the counter of the shielded pool's value. The counter is nonnegative after each block.

A block's header has no branch field. Blocks are capped at 2 MB. We use the proofs of the recursive design's 128 kB variant, whose [block proof takes 107 kB](prime-measured-costs.md), so a block has room for 18 stamps. The largest bundle, with $n=4095$, fills a list of depth 9 exactly. At 96 bytes per action it takes 393 kB, which with its stamp part leaves 1.5 MB of a block for its memo and transparent part. A reorganization may reach back into epoch $y-1$, whose blocks are checked against $y-2$. So validators keep epoch $y-2$ until the first block of epoch $y$ is final.

A mempool checks the same $Y$ against a mergeable proof, one that is not yet wrapped. There two bundles conflict if they share a tachygram, an $\mathsf{rk}$ or a pair $(\mathsf{fcw},\mathsf{fee})$.

**Tr (the transparent pool).** Each transparent input has an id that can be used only once, and a signature on $(m,\mathrm{id})$ that is checked outside the circuit. We leave the signature scheme open. The plan carries the amounts and owners that $m$ covers, and consensus checks them. The coinbase counts as an input with a single-use id, and may carry a bundle. Validators make no notes.

A transaction with transparent outputs and no such input must have $\mathsf{vBal}+\mathsf{fee}>0$. It then spends a note, which its txid fixes through $\mathsf{rk}$, so the txid cannot recur (Section 8). A txid that moves no value may be mined twice, even in one epoch, but no id comes from such a txid.

Theorem (safety) of Section 8 does not depend on Tr, but it takes the value that enters the shielded pool as given. For that value to be backed, and for the ledger as a whole, Tr must give four things. Ids never recur. A transaction's transparent part pays at most its inputs plus its bundle's balance (C8). An input needs its owner's approval of $(m,\mathrm{id})$. The coinbase is exempt from the previous two, and its issuance is exact: it pays out the subsidy, the balances of the other transactions and the balance of its own bundle. Proposition (ids) of Section 8 proves the first for the prime design's coins, and validators test the other three.

## 7. Duties of circuits and provers

- **N1 (types).** Objects are typed, and recursive steps may form any finite DAG.
- **N2 (multisets).** A word $x$ is split injectively into two elements of $\mathrm{GF}(2^{192})$, with $0\mapsto(0,0)$. A multiset equation is tested by comparing the products of $1+a\cdot\mathrm{lo}(x)+b\cdot\mathrm{hi}(x)$ over its two sides, so padding contributes 1. The challenges $a$ and $b$ are the low 192 bits of $`a'=H_{\mathsf{z1}}(z)`$ and of $`H_{\mathsf{z2}}(a')`$. The input $z$ holds the proof key, the step's id, the bits that pick its instances, every child's header, and the names and words on each side of each test that the pair serves, in places that the id and the bits fix. Among these are Gather's `D`, the $N$ of (X4), every name that is opened under (X3)(c) or (d), names made inside the step and names in headers taken from a Bag. Any part of $z$ may enter by its hash. Each word is multiplied in by its own constraint, and no side exceeds $2^{14}$ words. No challenge or partial product passes between recursive steps. The witnesses `A`, `A'`, `Y`, `D`, `S0` and `S1` are lists, never joins. Lists may also grow without challenges, as in (X4). Whether a word is zero is tested on the word itself, and not on its factor.
- **N3 (children).** A prover checks its children's proofs.
- **N4 (masking).** Every Stamp, Bun, Act or Auths that leaves a party, and every input of a wrap, ends in a fresh masked step of one fixed small circuit. Circuits of all sizes share one table of constraint matrices. A block proof is never a child.
- **N5 (no simulation trapdoor).** No circuit has a secret whose holder can prove every header, true or false. That technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010) eases [proofs of privacy](../../08-zero-knowledge.md). Nobody need generate the secret, since it can be a preimage of a public constant, but whoever found one could forge proofs. Without a trapdoor, [the privacy theorem](../zero-knowledge/ideal-real-privacy-lifting.md) uses a simulator that searches for hash collisions, and assumes that the PRFs withstand that much work.
- **N6 (keys).** The *proof key* hashes the circuits and the parameters that they read. It leaves out the branch, which $m$ already covers, so branches may share a key. A new key voids all objects. Proofs under the old one are never imported, since a fault in its circuits could then create value forever.

AuthWalk, AuthJoin and Close are fused. So with one signer two recursive steps follow the approval, one for the signature and one for the rest, if the second has room for the bundle's $2n+2$ roots. Two chunks hold those of 15 actions.

## 8. Safety

Extraction speaks of one stamp at a time. We now show that valid steps and the validator's rules keep a whole chain safe. The argument follows that of Theorem (ids and single spend) in [the prime design's transparent rules](prime-transparent-spec.md), and is simpler in one respect. There a note is unique because its txid is, so notes and coins share one induction. Here C6 makes a note unique at once.

**Setting.** A validator follows one chain from genesis, with the pool's counter at 0, and applies C1–C8. The steps and the formulas of Sections 1 to 5 are the same at all heights. We make two assumptions.

- *Extraction.* Every $\mathsf{Stamp}(\mathsf{anchor},Y)$ that C5 accepts is the output of a finite DAG of recursive steps that meet (X1)–(X4), and their witnesses are handed over. This combines [the usual assumption for recursive proofs](../../07-recursion.md) with the assumption that the circuits are correct.
- *No break.* Let $Q$ hold the calls to $H$ and $\mathsf{B2}$ that are made by the validator, by these recursive steps and by their expansion, read as tagged tuples. No call in $Q$ gives 0, no two give the same output, and no test slips. So a word has at most one preimage in $Q$, and we say that it *fixes* that preimage.

A block *publishes* the tachygrams of its bundles, in its epoch. A *commitment* is the output of an $`H_{\mathsf{cm}}`$ call in $Q$, whose arguments are its *opening*. A *note* is a pair $(\mathsf{cm},e_0)$ such that a block of epoch $e_0$ publishes the commitment $\mathsf{cm}$. An $\mathsf{rk}$ or $\mathsf{fcw}$ *opens on* an account $\mathsf{avk}$ if calls in $Q$ give it from $`\mathsf{au}=H_{\mathsf{ak}}(\mathsf{avk},\beta)`$, for some $\beta$.

**Theorem (safety).** In this setting, on an accepted chain:

- (a) each note is published once, by an output or as fee change;
- (b) each action is a spend or an output, each spend consumes a note that an earlier block publishes, at the value in its opening, and no two actions spend one note;
- (c) after each block, the counter equals the total value of the unspent notes;
- (d) each $\mathsf{rk}$ and $\mathsf{fcw}$ of a bundle opens on one account, and for a spend its $\mathsf{au}$ is the $\mathsf{ak}$ under the note's $\mathsf{pk}$. For each such account $`\mathsf{avk}=H_{\mathsf{pol}}(\mathsf{alg},t,\mathsf{kr},\mathsf{hv})`$ there is a chain $c$ that holds exactly the bundle's words that open on $\mathsf{avk}$, each once. Signatures on $`H_{\mathsf{msg}}(m,c,\mathsf{avk})`$, for the bundle's sighash $m$, pass in the recursive steps under the keys at $t$ distinct seats of $\mathsf{kr}$.

*Proof.* By Lemma (expansion), each accepted stamp has a derivation whose calls are in $Q$, and whose instances of AuthSign are those of the recursive steps. We argue about these derivations, and use no limit on the size of a test. Two openings of one name agree, as do an opening and a path, so the members of a name that opens whole in $Q$ are well defined.

**Step 1: a note has one sequence of nullifiers.** Only NoteStart makes a Secret. Its $\mathsf{nid}$ fixes $(\mathsf{cm},e_0)$, then $\mathsf{cm}$ fixes $(\mathsf{rcm},\mathsf{pk},v,\psi)$, and $\mathsf{pk}$ fixes $(\mathsf{ak},\mathsf{nk})$. So all Secrets with one $\mathsf{nid}$ have the same header, and we may write $`\mathsf{nf}_i(\mathsf{nid})`$. Likewise $\mathsf{rk}$ fixes $(\alpha,\mathsf{au})$, and the tag of the preimage of $\alpha$ tells a spend from an output. A spend's $\mathsf{rk}$ fixes its $\mathsf{nid}$.

**Step 2: a real anchor implies a real history.** Fix a height $h$. A word is *genuine for $e$* if the validator computes it before block $h$, as $\mathsf{entry}(e)$ or as the anchor after a stamp of epoch $e$. The word fixes $e$ and the anchor before it, or 0 in the case of $\mathsf{entry}(0)$. So it occurs only once among the chain's anchors, since going back from two occurrences would end in an anchor equal to 0. A *run* from $b_0$ to $b_k$, with $k\ge0$, is a sequence of calls $`b_{i+1}=H_{\mathsf{st}}(b_i,e_i,n_i)`$ in $Q$. We prove six claims, those on objects by induction on the derivation. In each, Lemma (opened banks) reduces RangeOpen to an object below.

(i) *If a run ends at a word that is genuine for $e$, then all its words are genuine for $e$. Its calls are the ticks of $k$ consecutive stamps of epoch $e$, in blocks below $h$, and each $n_i$ is the $\mathsf{cT}$ of its stamp.* By its tag, a genuine $`b_{i+1}`$ is the anchor after a stamp. It fixes $e_i=e$, the list $n_i$ and the anchor $b_i$ before the stamp, which is $\mathsf{entry}(e)$ or follows another stamp of $e$.

(ii) *A lift or LiveShift that ends at a word genuine for $e$ starts at such a word.* Each Stretch has a run from $a_0$ to $a_1$, and its name $M$ opens whole, with members $b_1,\dots,b_k$. StretchStart and StretchJoin keep this true. The step starts at $b_0$ or at a member, and (i) applies.

(iii) *Each Heap, Routed and Halves has a run from $a_0$ to $a_1$ in which every $e_i$ is its field $e$. If $a_1$ is genuine, then its names open whole, and hold these tachygrams of the run's stamps. A Heap holds all of them. A Routed holds exactly those whose routes under $R_0$ spell $\mathsf{bits}$ in their first $\mathsf{depth}$ bits. The side $S_b$ of a Halves holds exactly those among these whose next bit is $b$.* For HeapStart, HeapAdd and StampRoute, (i) makes each $n_i$ a list that the validator computed (C4), and the child's last anchor genuine. EmptyRoute has the empty run. In RoutedJoin the right child's first anchor is genuine, by (i), and is the left child's last. In Halve the members of $S$ are shared out between $S_0$ and $S_1$, and the test on each side decides where each goes. HeapRoute and Choose pass a name on.

(iv) *If a Bank with fields $(e,\mathsf{as},\mathsf{an})$ has $\mathsf{an}$ genuine, then $\mathsf{as}=\mathsf{entry}(e)$, $\mathsf{an}=\mathsf{entry}(e+1)$ and epoch $e$ ends before $h$. A word that passes `Abs` is not published in $e$, and a word that is in $B$ by a path is.* The header is that of a Store, by the lemma. There $`\mathsf{an}=H_{\mathsf{ep}}(a_1,e+1)`$, which is $\mathsf{entry}(e+1)$ by its tag and epoch, and this fixes $a_1=\mathsf{final}(e)$. So $a_0$ is genuine, and since Store computes it as $`H_{\mathsf{ep}}(a',e)`$, it is $\mathsf{entry}(e)$. The child's run therefore passes through all the stamps of epoch $e$, whose lists hold all that $e$ publishes (C2, C4). By (iii), the members of $B$ are the published words with the Bank's prefix, and Store has tested that each lies in the cell that its route selects. `Abs` tests the prefix and opens that cell.

(v) *In each $\mathsf{Seg}(\mathsf{as},\mathsf{es},\mathsf{en},\mathsf{an},s)$ we have $`\mathsf{es}<\mathsf{en}`$, and $s$ is the chain of words $x_i$ for $`\mathsf{es}\le i<\mathsf{en}`$, by calls in $Q$. If $\mathsf{an}$ is genuine, then $\mathsf{as}=\mathsf{entry}(\mathsf{es})$, $\mathsf{an}=\mathsf{entry}(\mathsf{en})$, the epochs below $\mathsf{en}$ end before $h$, and no $x_i$ is published in epoch $i$.* For ClearOpen this is (iv). In ClearExtend, (iv) covers the new epoch and makes the child's last anchor genuine. In ClearJoin, the right child's first anchor is genuine and equals the left child's last, and the words appended are the right child's. Only Bind makes a Clear. It copies $\mathsf{nid}$, $\mathsf{cm}$ and $e_0$ from a Secret, and the claim carries over with $`x_i=\mathsf{nf}_i(\mathsf{nid})`$.

(vi) *If $\mathsf{Live}(\mathsf{nid},e,a)$ is derived and $a$ is genuine, then $a$ is genuine for $e$. For the pair $(\mathsf{cm},e_0)$ that $\mathsf{nid}$ fixes, $e_0\le e$ and a block of epoch $e_0$ below $h$ publishes $\mathsf{cm}$. For $`e_0\le i<e`$, epoch $i$ ends before $h$ and does not publish $`\mathsf{nf}_i(\mathsf{nid})`$.* Five steps make a Live.

- In LiveOpen, $a$ is the anchor after a stamp of epoch $e=e_0$, by (i), and the path shows $\mathsf{cm}$ in that stamp's list.
- In OldLiveOpen, (iv) shows that epoch $e_0$ publishes $\mathsf{cm}$, and (v) that it does not publish $`\mathsf{nf}_{e_0}(\mathsf{nid})`$.
- In LiveExtend, (v) makes the child's anchor genuine and adds the epochs of the Clear.
- In LiveCross, with the child at epoch $e$, (v) gives $\mathsf{an}=\mathsf{entry}(e+1)$ and adds epoch $e$. That word fixes the child's anchor as $\mathsf{final}(e)$.
- In LiveShift, apply (ii).

**Step 3: an accepted bundle opens.** The list of an Act, Bun, Auths or Stamp opens whole in $Q$, since the step that names it either computes it or opens it in an equation. Induction on the derivation shows what the lists hold.

- An Auths holds only approval roots.
- An Act holds the roots $d$ of a multiset of instances of SpendRoot and OutputRoot, whose signed values sum to $\mathsf{net}$ modulo $2^{72}$. Lifts lead from each spend's anchor to the Act's.
- A Bun holds such a multiset, approval roots and one root $f$, and lifts lead from each spend's anchor to the Bun's. The values sum to the $\mathsf{vBal}+\mathsf{feemax}$ of that $f$ modulo $2^{72}$, or there are none and $\mathsf{vBal}+\mathsf{feemax}=0$.
- Each member of a Stamp is the word $`H_{\mathsf{wd}}(A)`$ of a derived Bun with list $A$. Lifts lead from that Bun's anchor to the Stamp's.

Take a bundle of block $h$, in epoch $y$. Exactly one stamp covers it (C2), at an anchor that is genuine for some $e\in\lbrace y-1,y\rbrace$ (C3). By C5 the bundle's word is a member of $Y$, so the list that the validator builds for it is the list of a derived Bun. Tags differ, and this list has no repeat. So the multiset has exactly one spend or output for each of the $n$ actions, with that action's $\mathsf{rk}$ and pair of tachygrams, and $f$ has the validator's arguments. Three facts follow.

- Each spend comes from a Live whose anchor is genuine for $e$, by (ii). So its epoch is $e$, and (vi) applies. Its value and $\mathsf{pk}$ are those of a Secret with the same $\mathsf{nid}$. Its pair is $`\lbrace\mathsf{nf}_e(\mathsf{nid}),\mathsf{nf}_{e+1}(\mathsf{nid})\rbrace`$, which contains $`\mathsf{nf}_y(\mathsf{nid})`$.
- Each output's pair is a pad and a commitment, both with $\psi=\mathsf{rk}$. The fee change is a commitment to the value $\mathsf{feemax}-\mathsf{fee}\ge0$, with $\psi=\mathsf{fcw}$.
- The values spent, less the values of the outputs, equal $\mathsf{vBal}+\mathsf{feemax}$ over the integers, since $n\le4095$ and $`\mathsf{MAX}<2^{51}`$ keep both sides below $2^{63}$ in size.

Steps 2 and 3 hold at every accepted height.

**Step 4: approvals.** Every $\mathsf{Auths}(s,o,A)$ has $`o=H_{\mathsf{on}}(\mathsf{avk},m)`$ for an account $`\mathsf{avk}=H_{\mathsf{pol}}(\mathsf{alg},t,\mathsf{kr},\mathsf{hv})`$ and a word $m$, and for some word $c$ it is in one of two states.

- *Signing.* Here $`s=H_{\mathsf{as}}(\mathsf{avk},m,c,\mathsf{place},\mathsf{left})`$, the list $A$ has no member, and signatures on $`H_{\mathsf{msg}}(m,c,\mathsf{avk})`$ have passed at $t-\mathsf{left}$ distinct seats, none beyond $\mathsf{place}$.
- *Walking.* Such signatures have passed at $t$ distinct seats. One or more links lead back from $c$ to a word $c_j$, each link's word opens on $\mathsf{avk}$, and the members of $A$ are their approval roots for $m$. Either $`s=H_{\mathsf{aw}}(\mathsf{avk},m,c_j)`$, or $s=0$ and $c_j=c_0$.

A first AuthSign gives the first state. The word $s$ fixes its arguments, and its tag tells the states apart. So a later AuthSign extends the first state at a higher seat, AuthWalk starts from it only at $\mathsf{left}=0$ and otherwise extends the second, and Id changes nothing. Only AuthJoin adds approval roots to a Bun. It takes an Auths with $s=0$, and $\mathsf{last}$ makes the words $o$ rise strictly from one join to the next.

**Step 5: the claims.** (a) Tags differ, so by Step 3 a published commitment is that of an output or a fee change. C6 refuses a word that is published twice in one epoch.

(b) The first two parts are Step 3 and (vi), since $\mathsf{cm}$ has one opening. For the third, let an action of block $h$, in epoch $y$, spend $(\mathsf{cm},e_0)$ at an anchor of epoch $e$. Let another action spend it in a block $h'\le h$ of epoch $y'$. Both have the same $\mathsf{nid}$. The second publishes $`\mathsf{nf}_{y'}(\mathsf{nid})`$ in epoch $y'$, and $e_0\le y'$ by (vi). If $`y'<e`$, this contradicts (vi) for the first. Otherwise $y-1\le e\le y'\le y\le e+1$, so both pairs contain $`\mathsf{nf}_{y'}(\mathsf{nid})`$, and $y'$ is $y-1$ or $y$. C6 tests and inserts tachygrams one at a time, so it refuses the later of the two.

(c) By Step 3, the notes that a bundle spends are worth $\mathsf{vBal}+\mathsf{fee}$ more than those that it publishes, fee change included. That is what C8 takes from the counter. By (a) and (b), each published note is new, and each spent note was published and unspent.

(d) The approval roots in the validator's list are one for each $\mathsf{rk}$ and one for $\mathsf{fcw}$, all for the bundle's $m$. By Step 4 they are shared out among the Auths that were joined. Each of these has a member, so its $m$ is the bundle's, and their words $o$ differ, so their accounts do. Each word of the bundle is thus a link of exactly one such Auths, with the right kind, and opens on that account and no other. The state $s=0$ means that the links are the whole of $c$. For a spend, SpendRoot has taken $\mathsf{au}=\mathsf{ak}$ with $`\mathsf{pk}=H_{\mathsf{pk}}(\mathsf{ak},\mathsf{nk})`$. ∎

Part (d) speaks of signatures that pass. To say what it means for an owner, we add the owner's own calls. An account *approves* a word for $m$ if one of its uncompromised keys signs $`H_{\mathsf{msg}}(m,c,\mathsf{avk})`$ for a chain $c$ that holds the word.

**Corollary (owners).** Take an account in which fewer than $t$ seats hold compromised keys. Suppose that no signature passes in the recursive steps under an uncompromised key, on a message that the key did not sign. Add to $Q$ the calls by which the account's holders compute $\mathsf{avk}$ from its keys, its addresses, their notes and nullifiers, the words of their plans with the tachygrams, and the sighashes and messages that they sign. Assume no break in the larger set.

- (a) Two notes share no nullifier. A nullifier of a note at one of the account's addresses is published only by the one spend of that note, whose $\mathsf{rk}$ the account approved for the $m$ of that transaction.
- (b) Let a plan have an output whose $\mathsf{rk}$, or a fee change whose $\mathsf{fcw}$, opens on the account. Its $\mathsf{cm}$, $\mathsf{pad}$ or $`\mathsf{cm}_{\mathsf{chg}}`$ is published only by a bundle that shows this word, and for whose $m$ the account approved it.
- (c) A mined transaction whose sighash is one that the holders computed has the words, $\mathsf{vBal}$, memo and transparent part that they hashed. Each word that they opened has the same opening in the derivation: it spends the same note, makes the same output, or sets the same cap and owner for the fee change.

*Proof.* (a) A nullifier fixes $\mathsf{mk}$, which fixes $\mathsf{nid}$. By its tag and Step 3, a published nullifier lies in the pair of a spend with that $\mathsf{nid}$, and there is at most one. The note's $\mathsf{pk}$ fixes $\mathsf{ak}$, which fixes the account, so by (d) signatures pass at $t$ of its seats. The word $\mathsf{avk}$ fixes the tree of keys down to the keys themselves, so these are the keys that the holders put there, and one of them is uncompromised. (b) The tachygram fixes $\psi$. By Step 3, whichever action or fee change publishes it has $\psi$ as its own $\mathsf{rk}$ or $\mathsf{fcw}$, and (d) applies as before. (c) Each of these words fixes its preimage. ∎

The hypothesis on signatures follows from unforgeability if the extractor uses no uncompromised key and asks for no new signature, as [the Lean checks assume](prime-lean-checks.md#the-idea-keep-a-log). The forger runs the attacker and the extractor, and guesses which key is forged, at the cost of a factor of the number of keys to be protected. Such an extractor is a condition on the signature scheme too, since [Fiore and Nitulescu](https://eprint.iacr.org/2016/112) show that in the standard model extraction cannot hold beside every signer.

Last, we turn to ids. Tr leaves the transparent pool open, and we take the prime design's.

**Proposition (ids).** In the setting of the theorem, let ids, txids and the set of held coins follow rules T1, T3 and T5 of [the transparent rules](prime-transparent-spec.md), with no coin held at genesis. Let each block at height $h$ have one coinbase, which is exempt from T5 and whose only input is the id $(2,h)$. Let every transaction with a transparent output have a transparent input or $\mathsf{vBal}+\mathsf{fee}>0$. Then no id serves twice as an input, a txid with a spend, a transparent input or a transparent output occurs once, and no id is made twice.

*Proof.* Let the three claims hold below height $h$, and let block $h$ be accepted. Only ids that transactions made for their outputs are ever held. The id $(2,h)$ differs from them and from the coinbase ids of other heights, and only the coinbase names it. The block's other inputs are distinct and held before it. If an earlier block used one of them, that id was made before the earlier block and removed in it. To be held again, it must have been made twice below $h$.

Txids within a block are distinct (C2), so let a txid of block $h$ occur earlier. The two transactions share their input ids, outputs and words $\mathsf{rk}$. An input would serve twice. An $\mathsf{rk}$ that is a spend in one is a spend of the same note in the other, by Step 1, against (b). With a transparent output and no input, $\mathsf{vBal}+\mathsf{fee}>0$ in block $h$. Then there is a bundle, which spends at least $\mathsf{vBal}+\mathsf{feemax}\ge\mathsf{vBal}+\mathsf{fee}>0$, and so has a spend.

Finally, an id fixes its txid and the number of the output, and a txid with an output occurs once. ∎

With the second and fourth duties of Tr, each block then raises the sum of the counter and the held coins by exactly its subsidy. By (c), notes and coins together are worth what has been issued.

If $H$ and $\mathsf{B2}$ are random functions, Lemma (slips) bounds the probability of a break. Its attacker is then whatever hands over the chain and the witnesses, $q$ and $n$ count all the calls in $Q$ as well, and $\tau$ is that of the circuits. The proofs go through unchanged if $`H_{\mathsf{fm}}`$ also holds a last epoch $\mathsf{emax}$, as in the privacy theorem, since that only adds a test.

## Parameters fixed at genesis

**For the life of the pool** we fix the hash and its tags, the formulas of Sections 2 and 3 (but for the option below on $`H_{\mathsf{fm}}`$), the choice of $\psi$, a note's identity and the epoch rule. We also fix that an Auths holds one account's approval, AuthJoin's test of order, the range of C3, the window of C6, $E$, and the first anchor, $`\mathsf{entry}(0)=H_{\mathsf{ep}}(0,0)`$. Signature schemes may be added but never removed. The bundle word is exempt: its formula, closing into one word and the freedom to cut may all change.

**The proof key** fixes the circuits, and with them the fused steps, the sizes of chunks, lists and cells, $\mathsf{DJ}$, the route function, the signature scheme, and whether $`H_{\mathsf{fm}}`$ holds $\mathsf{emax}$. Under a new key builders must index history again, and notes from past epochs wait until they have. Sharing a key between branches needs a trusted map that gives each its key. Whether that is safe is open even for the recursive design, whose proof system we borrow (Appendix G of [the page on block proofs](../short-proofs/graded-tower-seal.md)).

**The prover's randomness** is one of the choices in Appendix H of [the recursive design's specification](recursive-design-specification.md). The masked steps of N4 draw true randomness, so mergers and block provers need it too. N4 does not cover other objects that a wallet might hand to a hired prover, such as a Live, and [the privacy theorem](../zero-knowledge/ideal-real-privacy-lifting.md) leaves hired provers out. Cloned provers could draw the same bytes, and a mask that serves in two different proofs can leak the witness. As a hedge, each attempt at a proof hashes its bytes under a separate secret key, together with all else that it reads, including the circuit, the statement, the witness and the attempt's number. Hashing once need not leave the bytes uniform. Theorem 8 of [the page on unlinkable proofs](../zero-knowledge/unlinkable-reproofs.md) keeps them so by hashing twice, and proves the hedge for another prover. Drawing the 67 MB and hashing them twice [takes](../../code/systems/prime-measured-costs/native/times.out) 0.22 s on one core.

**The length of the proof's salts** is likewise part of the key. [The hiding theorem](../zero-knowledge/proof-cycle-node-hiding.md) bounds the advantage in distinguishing two witnesses, and Proposition B of [the page on the proof's coding](../short-proofs/self-verifying-proof-coding.md) extends that bound to the 128 kB variant. Both assume true randomness and three unproved hypotheses on the circuits and provers. When each salt is eight 64-bit words, the bound is approximately $2^{-116}$ for a single step and $2^{-96}$ for $2^{40}$ steps, since it grows with the square root of their number. Adding a ninth word cuts both by a factor of $2^{32}$, and adds to the verifier's hashing at each column it opens, for which the circuits must have room. Five circuits of the recursive design's 81 kB variant lack it, and [our circuit for payment steps](../../code/systems/prime-consensus-rules/builder/sizes.out) has 10 hash calls to spare.

## Where it stops

The results on this page are proved on paper. They start from the witnesses of accepted stamps, whoever made them, and [assume that these can be extracted](../../07-recursion.md) and that the circuits meet (X1)–(X4). They concern classical attackers and one chain under one set of steps, and the bound on the whole supply also needs the four duties of Tr. They do not cover forks, validators that prune or join late, signing devices, or the converse claim that honest payments go through.

[Lean proves](prime-lean-checks.md) supply integrity, single spending and spend authority for a ledger between the two designs, given witnesses, input ids that never recur and approvals that the Lean device accepts, and barring collisions, zeros, slips and forgeries (`PrimeDesign.dial`). It has this page's anchors, indexing steps and multiset test, unfused, but keeps the prime design's notes, which hash their txid. For that ledger it also proves a bound on collisions and slips of the same form as ours, with cruder constants (`Rare`). The kernel checks one run that meets the hypotheses of `PrimeDesign.dial` (`metBuilder`), with a toy hash and at small parameters: epochs of 4 blocks and lists of at most 64 places, where the design has 4,096 and 8,192. [The privacy theorem](../zero-knowledge/ideal-real-privacy-lifting.md) covers classical attackers and a simplified wallet, under assumptions of its own.

[Our circuits](../../code/systems/prime-consensus-rules/) for these steps run, with real proofs, on [a toy chain](../../code/systems/prime-consensus-rules/builder/chain.out) that follows Section 6, apart from the coinbase, signatures on transparent inputs and proofs of the stamps that fill its epochs. They [refuse](../../code/systems/prime-consensus-rules/builder/refused.out) the 142 false statements and blocks that we tried, and whatever they accept of about 40,000 edited witnesses is what the tables give. That tests the hypothesis of correct circuits, and does not prove it.

Store is the largest step. The bank alone takes 9,215 hash calls, eight for each of its 1,024 chunks and one for each of 1,023 nodes, which is more than the small circuits have room for. So the builders' circuits have [a size of their own](../../code/systems/prime-consensus-rules/builder/sizes.out), with room for two children and 16,384 words on each side of a test. On [a simulated epoch](../../code/systems/prime-consensus-rules/builder/epoch.out) at ten payments per second the builders make 34,576 steps, which [take](../../code/systems/prime-consensus-rules/hours.out) 6.2 core-hours on a Xeon 8375C. Stamps vary in size, so they flatten small parts into one before joining and halving, as shortcut (X3)(d) allows. Without those merges they make 49,003 steps, in 8.8 core-hours. These counts leave out the Stretches, which someone must also prove. Their parts [take](../../code/systems/prime-consensus-rules/hours.out) 2.6 core-hours per epoch, and keeping one current from the epoch's entry to each new block takes 4.6 more.

Every bank ends at the next epoch's entry, so part of the index must follow the epoch's last stamp: 4,095 halvings that carry its words down to the 4,096 banks, then the Stores and the Tree. That is at least 9,559 steps, or [1.8 core-hours](../../code/systems/prime-consensus-rules/hours.out). A note from before the new epoch needs the bank for its nullifier, by itself or out of the Tree. Until that bank is proved, the note can be spent only at an anchor of the closed epoch, which C3 allows for one more epoch, and not together with a note of the new one.

A Read descends eight levels of a Tree, enough for 65,536 banks, or 16 times this load. A fuller epoch takes TreeDown steps first.

Given a current Stretch, a payment from new notes takes three steps, against one in the prime design. A Read covers 43 epochs, so [payments from older notes](../../code/systems/prime-consensus-rules/builder/aged.out) take five steps for notes aged 2 and 26 epochs, nine for two notes aged a year, and 27 for one aged ten years, against two, six and twelve.
