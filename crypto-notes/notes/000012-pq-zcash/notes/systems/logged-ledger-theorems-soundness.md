# The four proof systems of the logged ledger, and why they are sound

This page continues [the theorems of the logged design](logged-ledger-theorems.md), which we call the main page. [That design](logged-design.md) is a shielded ledger on hash-based proofs. Like [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, it lets proofs be merged by *strangers*, who share no secret with the payers. It leaves a few digests of every proof on chain and validators derive the challenges from them, so no circuit computes a random oracle.

The main page proves the ledger safe from a few abstract properties of its proofs. Here we give four proof systems that have them.

- The *group proof* (S2) is made by the *host*, the user's untrusted computer. A transaction, or *bundle*, is a list of *actions*, each an input and an output, and this proof covers a group of two.
- The *merge proof* (S2) shows that the proofs in its *slots* pass. Each slot is sound whatever the others hold, and has room for the merge proof's own verifier.
- The *approval proof* (S3) is made by the *device* that holds the seed. In three rounds and 30 kB it proves knowledge of the spending key behind a commitment built from AES.
- The *block proof* (S4) covers a list of a block's checks, and its witness is extracted with no rewinding.

S1 collects the ledger's formats, and can be skipped on a first reading. S5 builds the random oracles from one-block BLAKE2b calls.

The results are for classical attackers and ideal oracles. We take as a hypothesis that the circuits are correct. Lemmas S2.1, S2.2, S2.4 and S4.2 and the relation of S3 reduce that hypothesis to finite facts about the circuits' tables, which a program can test and which we call *mechanical checks*. Each names its checks, and [programs](../../code/systems/logged-ledger-theorems-soundness/README.md) run them on the tables of [the prototype](../../code/systems/logged-design) where we say so, some of them only on sampled inputs.

## What the main page asks of its proofs

Bare section numbers refer to the main page, and so do clauses 1 to 6 of a group's relation, the rules V1 to V12 of the validator V, and Theorems M (extraction), A (safety) and B (privacy, a sketch). S6 to S8 are in [the supplement on pruning and wallets](logged-ledger-theorems-pruning.md), and S9 to S11 in [the one on stages and parameters](logged-ledger-theorems-stages.md). [The list of assumptions](logged-design-premises.md) applies throughout. Apart from the main page's notation, letters are local to each section.

**The ledger.** Circuits compute a fixed hash $H$, and a *call* is one run of its permutation. They never query the oracles $G$, $G'$ and $G''$, of which $G'$ serves block proofs and $G''$ gives constants. $T$ is the total work of all parties. The id $pid$ digests the choices made at genesis, a *branch* is the set of rules between two upgrades, and a proof's *type*, ty, digests its protocol and tables. Merge proofs are barred in the ledger's *first stage* and admitted in its *second*.

A spending key $ask$ has the image $vk=F(ask)$. The host and the device each prove an opening of $`rk=\mathrm{Com}(vk;k)=P(k)\oplus M\,vk`$, where $F$ and $P$ are AES on fixed blocks and $M$ is a public matrix. The host also proves that its inputs are unspent. The nullifiers of each closed epoch form a sorted Merkle tree, the *epoch tree*, and the host opens a path in it up to one of its public nodes, the *subroots*. A group type of *capacity* $K$ does so for up to $K$ epochs.

**The proofs.** The first three are compiled from interactive oracle proofs (IOPs) in which the prover commits to a table by columns, sends some messages in the clear, and opens a few columns. The digests of the rounds are the *stub*, which stays on chain, and the rest is the *body*. The verifier comes in two halves. *Derive* runs outside any circuit. It queries $G$ on the stub, tests that each answer's *grinding bits* are zero, and returns a *record* with the statement and the challenges. Each answer also gives a *link*, which goes into the next query. *Check* tests a body against a record and calls only $H$, so another proof can show that it passes.

A proof's *ports* are values that it shares off chain. A group proof's *head* is the small part of its body that holds its ports other than $rk$. *Open* tests the head against the stub, and *Tie* tests those ports against the bundle. A group's *content* is its record, together with that of its approval proof if it has one, and the test $\varphi$ says that the two proofs have the same $rk$.

A slot holds a content, another merge proof or nothing, as its *kind* says. A *top* is a proof that fills no slot. A block proof lists three sorts of *item*: full (Check, $\varphi$ and Tie of a content), head (Open and Tie), and top (Check of a merge proof).

**The properties.** Soundness goes round by round. Each challenge $\rho_i$ has a *bad set*, fixed by what came before it, and the set's density is the round's error. Sections 2 and 4 state the following properties exactly.

| Property | In words | Shown for |
| --- | --- | --- |
| (K) | Outside the bad sets, a witness can be decoded from enough accepted columns, even if some are not the committed ones | group proofs |
| (S) | Outside the bad sets, acceptance implies that a witness exists | approval proofs |
| (Z1) | Messages and opened columns can be simulated from statement, ports and challenges | group and approval proofs |
| (N) | Each slot is sound by itself, and the proof shows one true evaluation of its witness | merge proofs |
| (Se) | Bodies and heads that pass can be read off the log of queries to $G'$ | block proofs |

## S1. Formats and constants

This section completes the specification in Section 3, and is meant to be read beside it.

### Encodings and hash calls

- Integers are little-endian and, except for $vbal$, unsigned, so each range starts at 0. Lengths take the shortest LEB128 encoding. Every field has exactly its width, and is filled out only inside a hash call. A parser re-encodes what it has read, and refuses it unless the bytes are equal.
- $H$ is TurboSHAKE256, the sponge on twelve-round Keccak of [Bertoni et al.](https://eprint.iacr.org/2023/342) A call's number and tag stand in the last 7 bytes of the message, and some tags also take bits 40 to 50 of the number. Merge proofs hash under four domain bytes of their own, which we count as input.
- The tags vk, tx, en, fm, bn, rt and ms take longer inputs, as do first digests and columns. The tag st and the provers' random tapes give longer output. The tags en, ch and pd serve wallets (S7). A branch may assign an unused tag, once, but never pl, which the privacy argument reserves (S8).
- Numbers separate the uses of a tag. The tag bn takes $C$ for a ring's list of names, $2^{39}+g$ for $\psi_g$, and $2^{38}+\lfloor i/256\rfloor$ for mint $i$. The tags tx, vk and fm take the length, and fm adds $2^{38}$ when it hashes the expiry and the transparent part $tp$.
- The five calls that hash a group's plan into the digest $D_g$ (Section 3) are numbered 0, 1, 1, 2, 3. An approval proof's first digest is numbered $(g,1)$. Up to eight groups of a bundle, an *octet*, share one stub through a tree of depth 3, whose calls name the round and the height.
- An input of $G$ starts with a header, fixed by its role and arity, and any secrets come next. There are at most $2^{16}$ roles.

### Keys

- The fixed AES block $j$ has bit $i$ of $j$ in byte $4i$. $F$ takes the blocks $`j<3`$, and $P$ the blocks $`j<7`$. The entry $`M_{ji}`$ is element $i+j$ of $G''(pid)$. Sixteen bytes are read directly as a field element, in the basis given with the list of gates in S2.
- A key's id $kid$ is $G$ of a role and a name. A solo account has $vr=G(\text{seed},\cdot,pid,kid)$, and a seed serves this ledger only. The leaves of a policy rise strictly, in byte order.
- The *upgrade word* $\mathrm{uw}$ holds a place in the format for a later change of signature scheme. Conforming devices and honest hosts always set it to 64 zero bytes. The relation leaves it free, and V does not test it.
- The firmware id $bid$ is one whole hash of the firmware, tables and parameter set.

### Bundles, trees and blocks

- The 64-byte word $id$ is read off $tp$. It holds the first transparent input's txid, index and date. The date is the height of the transaction that made the coin, if that transaction took no coin, and is otherwise 0. Dates count block 0 as 1, so that the two cases differ. The word is injective, and is 0 exactly when no input is taken. The txid $m$ binds any further inputs.
- With no $tp$, $vbal=0$. A $tp$ fixes the number and length of its signatures, and has none without inputs. The hypothesis (Tr) on the transparent pool also bars strangers from making a second set of them. The expiry is 0 or at least the height $h$.
- The record $rec_f$ of an epoch tree lists $f$, the format, the subroots' height 19, their number, the root at height 28, and the subroots. With $E=2^{15}$, V10 keeps an epoch below $2^{29}$ names. At three to a leaf these need at most 342 subroots, and our group types give each read that many positions (S2). The empty tree has one leaf and one subroot.
- In each read of clause 2 with $f\ge\beta$, exactly one bit picks the subroot. The reads with $`f<\beta`$ or $f\ge e$, and no others, go to the empty tree. Honest dummies take $\beta=e$.
- The last position of a block's subtree of notes stays free.
- A block packs a bundle's $l\bmod 2^{15}$, fee, flags and small $n$ and $R$ into 9 bytes, but hashes take the expanded fields. A memo part has fewer than $2^{19}$ bytes. The pairs of V8 stand in the block.
- The header of block $h$ reads anchor $h+1$ by the rules of block $h+1$. It hashes the block by tagged columns, keeping apart the transparent parts, the mints, the last 20 bytes of each memo part, and the rest of each.
- A block burns the minimum fee of every bundle, and the price of 831 bytes for each mint past the first.
- A switch to another fork counts as adopted only once all of that fork has passed. A cache is keyed on all the bytes read, and a table of subroots on the $(e,hist_e)$ that its holder met. No verdict reads disk or process state.

### Proof types

- The capacities $K=128$, 256 and 512 last until years 10, 20 and 40, and any capacity has $`K<1{,}023`$. Unless a new branch starts earlier, payments stop when no capacity has $K\ge e$, or 100 blocks before epoch 1,023 or height $2^{25}$. In the first case mints are still appended, and wait for a larger capacity.
- V10's bounds on $h$ bind only blocks that hold bundles or list mints. Past those bounds the roots stand still, and $hist$ and $zid$ read $e$ as at most 1,023.
- A merge proof of a given capacity admits what fits: contents of that capacity or the one before, and merge proofs of no larger capacity. Its ty digests sizes, nonce cap, gates and layouts. It has one depth for all rounds.
- A merge proof and a block proof each have a field, *pay*, reserved for paying the prover. This design pays only miners, and the field must be null.
- Each sort of label has its own role. A group's label is $G(lk_7,g)$. With an approval proof, the label is $G$ of that value, the approval proof's last link and $g$. A merge proof's label is $G$ of its last link, ty and all its native values $nv$ (S2). A void slot has label 0 and the $nv$ computed on no record.
- V fixes a head's $p$ and its position $g\bmod 8$, through the item's type.
- A query ends on $d_i$ and a few more bytes, with links and a merge proof's evaluation $\omega$ (S2) standing before. The pointers of a log are canonical, and enter no query or id.
- A merge proof's nonces are logged without their six low bits, and V takes the least completion that passes the grinding test.
- Besides that test, Derive refuses a group proof only for challenges that are not plain (S2). It always refuses those that open a column at a root of the proof's random modulus, because the test of that column divides by the modulus's value there.

### Caps on a block

V10 allows 4 MB, $2^{13}$ groups, 64 block proofs, 256 more merge proofs than the block has groups, 128 slow items and 8 s of checking time. A block proof handles items in two ways (S4), *stacked* and *thin*, and the *slow* items are the tops and the thin full items.

Checking time is a sum of fixed charges over a block's groups, items and proofs, which Appendix A of [the design](logged-design.md) lists. The charges are constants of the rules, and they let $2^{13}$ groups fit as stacked items. So the 8 s is nominal. It prices repeated checks of proofs on a fast server core. V's other tests, the first use of a table and the closing of an epoch come on top, and a slower machine takes longer. That page compares the charges with measured times.

### What a branch can change

The *genesis items* are digested in $pid$ and never change. They are the network; the hashes, framing and tags; the widths of $cm$ and of names; keys, policies, notes, nullifiers, the ring, $id$ and $m$; the format of mints; the depth 15; $F$, Com, $\mathrm{alg}$ and the value of $\mathrm{uw}$; and the timing of the first branch.

The other rules go by branch, within the limits of S6.4. Timing, depth, room and the classes of leaves move only under its part (b). V7's sizes and the shape of epoch trees never move, and proof types and block proofs are chosen among the instances of S2 to S4. Wallet formats, the KEM, relay rules and who keeps shared roots lie outside consensus.

A branch's name, which screens show, is 4 bytes of a digest of its own start, parent, stage and rules, with types given by their tables. Four bytes guard only against accidents. Theorems A and B assume that within a run one name has one set of rules, since an approval proof can be replayed on a rival branch of the same name.

## S2. The group proof and the merge proof

Let $\mathbb{B}\subset\mathbb{K}$ be the fields with $2^{16}$ and $q=2^{128}$ elements.

### The group proof

The group proof is the IOP in Section 7 of [the random-modulus page](../short-proofs/random-modulus-rows.md). Its witness is a grid of *bit rows*, each about the size of a Keccak state. These are packed into polynomials over $\mathbb{B}$ of degree below $k=6{,}496$, whose values form the committed table $U$. The constraints are linear in *symbols* $S$, which are fixed polynomials of degree at most 4 in a bit row and a public row $c$. Equation $\iota$ joins up to 128 constraints on bits under independent weights in $\mathbb{K}$, and itself takes a random weight $`\lambda_{\iota}`$. A sumcheck over the grid's three axes reduces all the equations to a claim about one combination $v$ of the bit rows, and a last response ties $v$ to the table.

There are seven messages, each of fixed length, which bounds all degrees. After $U$ comes a *residue*, which the random-modulus page calls the answer. It is a combination of the polynomials modulo a random polynomial. Outside the first bad set it names at most one vector of fractions, whose polynomial parts are the only candidate witness. Then come the sumcheck polynomials $P_1,P_2,P_3$, answered by the challenges $r=(r_1,r_2,r_3)$, then $v$ with a mask $v_0$, and last the response $z$. With $\Gamma$ for the weighted coefficients of the equations, the tests are:

1. $`\sum P_1=\sum\lambda_{\iota}y_{\iota}`$, where the right sides $`y_{\iota}`$ are affine in the ports.
2. $`\sum P_i=P_{i-1}(r_{i-1})`$ for $i=2,3$.
3. $P_3(r_3)$ is $\langle\Gamma(r),S(v,c(r))\rangle$ plus a linear form in $v_0$.
4. A linear form in the bits of $z$ equals one in $v$ and $v_0$.
5. At each opened point $x$, $z(x)$ is a $\mathbb{B}$-linear form in $U(x)$, plus $\tau$ of a $\mathbb{K}$-linear form in $U(x)$ and the residue. Here $\tau:\mathbb{K}\to\mathbb{B}$ is a fixed $\mathbb{B}$-linear map.

The sumcheck is that of Theorem L of [the flat ledger](flat-ledger-theorems.md), in the seven-round form of S14 of [its quantum reduction](../quantum-proofs/quantum-ledger-reductions-set.md), whose Theorem S14.1 shows it sound for any fixed rows. In the letters of the random-modulus page, which we use in this paragraph and the next, we take $\mu=4$, $H=1{,}624$, $A=9{,}493$, $r=2{,}392$, $s=640$, $j_0=34$, $\mathsf{d}=256$ and $\epsilon'=2^{-122}$, and we split the $2^{16}$ columns into 64 equal *strata* and open one column in each of $t=40$ of them. Then $c=8$, $e=48$, $i_0=93\ge 2c$ and $A>k+2e$. So Theorem 2 and Lemma 3 there give (K) with $\bar{k}=k+2e+1=k+97$, the margin by which committed columns must outnumber the others. They also give (CK), the [column knowledge](ledger-theorem-no-oracle.md) that decodes from committed columns alone. The 24 strata left shut are drawn from 32-bit words. The bias of that draw costs a factor below $1+2^{-21}$, which the group's last error in S10 includes. In the first stage the response also carries the *read symbol*, an element read off $z$ that the quantum bound uses (S9).

(Z1) and completeness hold for *plain* challenges, by Lemma 4 of the random-modulus page and Theorem L. All challenges but a rare few are plain, and the prover recognizes those few and passes them over. The two results assume that $2s+t\le k$ and $t\le H-128$, that the lowest $t'$ entries of each bit row are masks with $\mu t'\ge t$ (we arrange this with $t'=20$), and that the packing polynomial maps the opened points to distinct values.

The logged ledger changes this proof in five small ways.

**Lemma S2.1 (five edits).** Given the mechanical checks named in the proof, all these properties hold, with the same errors, after the following edits.

1. The constraints are regrouped into equations, and $`\lambda_{\iota}`$ has degree 5.
2. The residue takes the polynomials in sets of at most eight, and weights each set other than the residue's masks by its own monomial in random seeds. The $a$-th of these monomials is now a seed's power with exponent $`a+1<256`$.
3. Polynomials that no constraint reads are dropped, except for the masks.
4. Forced zeros are tested rather than hashed, and the digests are chained as in Section 3.
5. Two symbols of degree 2 are added, and so are tables of public weights on linear symbols.

*Proof.* (1) The proofs cited above use two facts about the equations. Each constraint is an equation between bits, and the weights within an equation must be independent over $`\mathbb{F}_2`$, so that the equation holds on bits exactly when its constraints do. They still come from a basis of $\mathbb{K}$. And the $`\lambda_{\iota}`$ must be distinct nonconstant monomials of degree at most 8 in independent uniform challenges. Then a failed equation makes the defect in test (1) a nonconstant polynomial of that degree, which vanishes with probability at most $8/q$. For the regrouped tables both facts are mechanical checks. The steps of (Z1) depend only on degrees and masks, and in the second stage the masks also cover the entry that the read symbol leaves idle.

(2) Lemma 1 of the random-modulus page asks for distinct nonconstant monomials of degree at most $\mathsf{d}=256$. The masks keep their place as that page's group 0, with no monomial, which is all that its Lemma 4 uses. (3) That page allows any list of polynomials with distinct labels. The mechanical check is that each has one position and one multiplier. (4) The IOP is the same, and a hashed string still fixes its column or message. (5) Degrees stay at most 4, so the sumcheck keeps its errors. The mechanical check is that no masked entry is read. ∎

So the proof yields bits that meet the equations, and we need those bits to be a witness of the relation. Most of the circuit is the flat ledger's, and we use the gadgets Gate, Add, Less and Age from S1 of [its supplement](flat-ledger-theorems-details.md). Each is a product of 64-bit words, taken bit by bit, whose factors are fixed by linear equations. The new pieces are sums that wrap, a way to choose one value from many, and the S-box of AES. Between bits or words, $+$ is XOR, and $`\mathrm{pre}\,\mathsf{z}`$ holds at each position the XOR of the bits of $\mathsf{z}$ below it.

The mechanical check is that the tables hold exactly the following equations, each alone at its address. From here to the end of the proof, the letters are those of the relation in Section 3.

- **Calls.** Consecutive rows of a call meet. Every bit of a call's input is a constant of the type or a sum of named values, in the format of Section 3 and S1, and a later call of a sponge takes all 1,600 bits of the output before it. A named value is the same bits wherever it is read. Every bit that is read is a witness bit, a public bit, or the one target of an equation on earlier cells, and the other equations are tests. A step of a Merkle path swaps the child and a free sibling by a selector bit.
- **Public words.** These are $pid$, $id$, $l$, $rt_l$, $e$, $p$, $\psi_g$, the $`cm'_j`$, the numbers $n+2^{12}g$ and $n+2^{12}g'$, the bits $[g=0]$ and $[g\ge R]$, and the fee and the positive and negative parts of $vbal$, which are 0 if $g>0$. Let $`S_{\varnothing}`$ be the subroot of the empty epoch tree and $`S_{\mathrm{pad}}`$ the node at height 19 over pad leaves. The read of epoch $f$ has $N_s$ positions, at least as many as any epoch has subroots, and position $x$ has the public word $`S_{f,x}+S_{\varnothing}`$. Here $`S_{f,x}`$ is subroot $x$ of $rec_f$, or $`S_{\mathrm{pad}}`$ past the last one, and for $f\ge e$ the record is the empty tree's.
- **Inputs.** The calls under ak, nk, pk, ow and cm compute $cm$ on $kd$. Those under k1 and k2 follow, and 40 path calls start from $\mathrm{wd}(cm,\beta)$, with 12 bits for $\beta$. The two nullifier calls hash a free 32-byte word $s'$ with $pid$ and the word $\text{real}\cdot cw$, under the numbers $e$ and $e+1$ and the tag nf or dm as the bit *real* is 1 or 0. Their outputs give $y^0$ and, times $p$, $y^1$. Gates say that real times the path's top plus $rt_l$ is 0, that real times $s'+mk$ is 0, and that $(1+\text{real})v=0$. In the first stage also $(1+\text{real})(\beta+e)=0$.
- **Reads.** For each input and $`f<K`$, a call under nf takes the words of the $y^0$ call and the number $f$, and a call under nm gives its name. A leaf call has four free entries, two selectors with product 0 pick a pair of neighbors, and two Less gadgets put the name between them. A path of 19 calls climbs from the leaf. Free bits $`\mathsf{e}\in\{0,1\}^{N_s}`$ have $`\mathsf{e}\cdot\mathrm{pre}\,\mathsf{e}=0`$ and the parity $lv_f$, the Age of $(f,\beta)$. The path's top is $`S_{\varnothing}`$ plus the sum of the public words under $\mathsf{e}$.
- **Values.** Zero fill limits $v,v',w$ to 51 bits, and $cap$, $`l_{\mathrm{max}}`$ and three free words $\ast$ to 56. Chains of Add on 64 bits say that $`v_0+v_1+vbal^{-}+\sigma'=v'_1+w+vbal^{+}+\sigma`$, $`v'_0+\mathrm{fee}=w`$, $\mathrm{fee}+\ast=cap$, $cap+\ast=w$ and $`l+\ast=l_{\mathrm{max}}`$, with $+$ the sum of integers modulo $2^{64}$. Output $j$'s call under cm has the public $`cm'_j`$ as its first 62 bytes.
- **Ring.** The five calls of $D_g$ read $`[g=0]\,ow_0`$, $`w\Vert cap\Vert l_{\mathrm{max}}`$, $id$, each $\text{real}\cdot cw$ and $kd$. The calls of clause 4 give the ports $B$ and $B'$, with $`D^{*}`$ free.
- **Seat.** The call under po gives $kd$, with bit 0 of $tm$ fixed to 1 and 15 free bits. Another free word $\mathsf{e}$, of 16 bits, has $`\mathsf{e}\cdot\mathrm{pre}\,\mathsf{e}=0`$ and parity $\pi$. The calls under vk and kd give the leaf of a free word $\mathrm{uw}$ and of the $vk$ that $rk$ reads, and the key's path is four calls under pn that climb from it. Its four selectors are the bits of $`\sum_uu\,\mathsf{e}_u`$, and $\pi$ times the path's top plus $rt'$ is 0. The state $(acc_0,rem_0)$ is $`(acc',rem')+[g=0]\,(acc',rem'+tm)`$. Then $\mathsf{e}\cdot acc_0=0$, $acc=acc_0+\mathsf{e}$, $`rem=rem_0+\pi\,(rem_0+\lfloor rem_0/2\rfloor)`$, $`[g=0]\,rem'=0`$ and $`[g\ge R]\,\pi=0`$.
- **Commitment.** The affine steps of AES-256 and its key schedule are those of FIPS 197, on the blocks of S1. Each S-box, with input byte $\mathsf{x}$, has a byte $\mathsf{y}$ under its affine layer, and the two new symbols say $\mathsf{x}^2\mathsf{y}=\mathsf{x}$ and $\mathsf{x}\mathsf{y}^2=\mathsf{y}$. The port $rk$ is $P(k)$ plus $`M\,vk`$, for the $M$ that $G''(pid)$ gives.
- **Encrypted witness**, in the first stage. The call under st on $(ke,\nu;1)$ and its squeezes give a stream. Its first 64 bytes are $tg$, and the rest plus the fields of $sw$, in the order of S9, is $ce$.

**Lemma S2.2 (the constraints express the relation).** Suppose that the tables pass this check, that the statement passes V1 and has $`l<2^{56}`$, and that the public words are those that V computes from it. Then bits that meet all the equations give a witness of clauses 1 to 5, or 1 to 6 in the first stage. Conversely, take a witness whose reads end at subroots of the $rec_f$, on ports with $y_j^1=0$ if $p=0$, as Tie requires. It gives such bits, in one shape for all witnesses, once each dummy input takes $\beta=e$.

V2 and V10 give $`l<2^{25}`$ in every block that V accepts.

*Proof.* On bits, the steps of a Keccak round are bijections. So the rows of a call are the run of the permutation from its input, and every named output is the value of $H$ that Section 3 gives. The proof of Lemma R in the flat ledger's supplement shows that Less compares 256-bit integers and that $lv_f=[f\ge\beta]$. Three more facts serve for the new pieces.

- *Sums.* Add has $`\mathsf{z}=(\mathsf{u}+\mathrm{pre}\,\mathsf{z})(\mathsf{u}'+\mathrm{pre}\,\mathsf{z})`$. The bits $`\mathsf{c}_i`$ of $`\mathrm{pre}\,\mathsf{z}`$ start from 0 and have $`\mathsf{c}_{i+1}=\mathsf{c}_i+(\mathsf{u}_i+\mathsf{c}_i)(\mathsf{u}'_i+\mathsf{c}_i)`$, the majority of $`\mathsf{u}_i,\mathsf{u}'_i,\mathsf{c}_i`$. So they are the carries, and the result is the sum modulo $2^{64}$ for any operands.
- *One of many.* The constraint $`\mathsf{e}\cdot\mathrm{pre}\,\mathsf{e}=0`$ holds exactly when $\mathsf{e}$ has at most one 1, because a second-lowest 1 has exactly one 1 below it. So the parity of $\mathsf{e}$ says whether anything is chosen.
- *S-boxes.* The two symbols have degree 2 in the bits, since squaring is linear. They hold exactly when both bytes are 0 or their product is 1, that is, when $\mathsf{y}=\mathsf{x}^{254}$. This pair of equations is known, and [the page on inversion gates](../short-proofs/inversion-gates.md) gives its source.

*Clause 1.* If real is 1, the gates give the path from $\mathrm{wd}(cm,\beta)$ to $rt_l$ and $s'=mk$, so $`y^i=y_{e+i}`$ for $i\le p$. If real is 0, then $v=0$. The word that the nullifier calls and $D_g$ read is 0, which we take as $cw$, and $s=s'$.

*Clause 2.* Take a real input and $`\beta\le f<e`$, so that $`f<K`$ by V1. The read computes $nf_f$, and its name lies strictly between neighbors of the leaf. Since $lv_f=1$, exactly one position $x$ is chosen, and the path ends at $`S_{f,x}`$. That is a subroot of $rec_f$ or, past the last one, $`S_{\mathrm{pad}}`$, and clause 2 admits both. A leaf with a gap climbs to $`S_{\mathrm{pad}}`$ only through a collision of $H$, which step (i) of the proof of Theorem A takes up.

*Clause 3.* The first chain is the running sum. The left sides of the other four are below $2^{57}$, by the zero fill, V1's range for the fee and the bound on $l$. So they hold in the integers, and give $`v'_0=w-\mathrm{fee}`$, $\mathrm{fee}\le cap\le w$ and $`l\le l_{\mathrm{max}}`$.

*Clauses 4 and 6* are read off the calls, with $`ow^{*}=[g=0]\,ow_0`$.

*Clause 5.* The state $(acc_0,rem_0)$ is $(0,tm)$ in group 0, where also $rem'=0$, and $(acc',rem')$ elsewhere. If $\pi=0$, then $\mathsf{e}=0$ and the group copies the state. If $\pi=1$, then $\mathsf{e}$ has its one 1 at a seat $ps$, the path leads from the leaf of $vk$ and $\mathrm{uw}$ at that seat to $rt'$, and $`g<R`$. Bit $ps$ of $acc_0$ was 0 and is now 1, and $rem=\lfloor rem_0/2\rfloor$. The S-boxes and the affine steps give $rk=\mathrm{Com}(vk;k)$.

The *off* action, which fills out a bundle with an odd number of actions, has no constraint of its own. It is input 1 and output 1 of the last group, on the public values that V fills in.

*Converse.* Run every call on its honest input, and give every target the value that its equation defines. The three free words $\ast$ are differences below $2^{56}$. If $p=0$, the call for $y^1$ is idle and its port is 0. A read with $`\beta\le f<e`$ belongs to a real input, and clause 2 gives its leaf, its path and the position of its subroot. Every other read climbs the empty tree, whose first gap holds every name. It takes $\mathsf{e}=0$ if $`f<\beta`$. Otherwise $f\ge e$, and it takes position 0, whose word is 0. A group that takes no seat has $\mathsf{e}=0$ and an idle path. ∎

Pad leaves contain no gap, so a witness that an honest host reads from the chain meets the condition on reads. In the off action, the witness uses a dummy with $s=0$ and the output $ow=v'=0$, which lead to V's values.

[Programs](../../code/systems/logged-ledger-theorems-soundness/tables/run.sh) test the prototype's tables, for both stages at $K=128$, 256 and 512. They confirm the checks of Lemma S2.1, with 376 to 1,469 polynomials and exponents up to 192. They also confirm that the free bits fix every other bit that is read, and that the affine maps are those of FIPS 197. The other equations are read off the tables in the first stage only, at $K=64$ and 256, by [the validator in Lean](lean-validator-trust.md). It looks for the equations of clauses 1 to 5, and Lean proves that bits on tables that pass give a witness of these clauses as it states them (`rowsWhole`). A further test finds no equation outside its list, and then a witness gives such bits (`rowsFill`). Both tests run as compiled code. Elsewhere this part of the check is sampled, and stays a hypothesis: [the chain's suite](../../code/systems/logged-design/chain/suite_relation.py) runs the prover on true and false inputs, clause by clause, and compares the verdicts with the relation.

### The merge proof

We start from the merge proof in Section 4 of [merging and cutting proofs](../recursion/merging-cutting-proofs.md), the *merging page*, and from its four-slot form in Theorem S5 of [its Keccak instance](../recursion/merging-cutting-proofs-instance.md), the *instance page*. Property (N) makes two demands of it.

The first comes from *cutting*, which lets anyone drop what a slot holds with no new proof. The verifier reads the records in slot $c$ only through one field element, the *native value* $nv_c$, which V computes outside any circuit. Once the slot is cut, its records are gone and V must take $nv_c$ as given. So each slot has to be sound even if all the other native values are lies.

The second comes from the extractor, which recovers the witness by rerunning the prover. The bodies in the slots are packed into a matrix $\Omega$ over $\mathbb{K}$, the *word*, with a $k_1\times k_2$ block $\Omega_c$ for each slot. Each run must show one true evaluation $\omega=a\Omega a'$ at random vectors $a,a'$.

The merging page shows one evaluation per slot, and checks it along with that slot's equations. Here a single $\omega$ serves all slots, cut ones included, and so it gets a chain of tests of its own that reads no native value.

**Equations.** The merge proof has its own row length $k$. Its *gates* $`S_1,\ldots,S_{\bar{m}}`$ are fixed polynomials of degree at most 4 on $\mathbb{K}^k$, one of them the constant 1. There are $\bar{c}$ slots, and slot $c$ lays a row $`\mathbf{r}_{\pi}^c`$ on each cell $\pi$ of a grid $\Pi_1\times\Pi_2$, where $|\Pi_1|=k_1$. A row is a bit row or a *wide row*, the sum of 128 bit rows against a basis of $\mathbb{K}$. Each of the slot's equations has the form

```math
\sum_{\pi}\big(\langle\Gamma_{\pi},S(\mathbf{r}_{\pi}^c)\rangle+\langle U_{\pi},\mathbf{r}_{\pi}^c\rangle\big)=0.
```

Only the gate weights $\Gamma$ depend on the slot's kind and records. The layout and the weights $U$ are fixed. The block $\Omega_c$ packs bits of the cells over a subset $\Pi'\subset\Pi_2$, in the same way for all kinds.

A sumcheck over the grid leaves one inner product $\langle\Gamma,S\rangle$ for each slot. Testing it directly would take $\bar{m}$ weights that depend on the records, and we may read only one. So the prover sends a product of two polynomials that has the inner product as its middle coefficient. With two gates, $(\Gamma_1Z+\Gamma_2)(S_1+S_2Z)$ has $\Gamma_1S_1+\Gamma_2S_2$ as its coefficient of $Z$. Testing the product at a random point takes just one value of the first factor, and that is the native value.

**Rounds.** With four slots there are eight rounds. Fix distinct points $z_c\in\mathbb{K}$ and a degree $\bar{r}\ge 64$, and put $\Theta=k+3\bar{r}-1$. The message formats bound every degree.

1. The prover packs the bit rows by sixteens into polynomials over $\mathbb{B}$, and commits to their columns of values at $\ell$ points. The challenge is a multiplier of degree $\bar{r}$ for each polynomial, drawn as on the merging page.
2. It sends the resulting combination $\mathsf{g}$. The challenge is $(a,a')$ and the equations' weights $\lambda$, which are distinct monomials of degree at most 3 in uniform elements. Let $\Gamma$, $U$ and $\mathbf{r}^c$ now interpolate the weighted coefficients and the rows over the grid, and put $\Phi^c=\langle\Gamma,S(\mathbf{r}^c)\rangle+\langle U,\mathbf{r}^c\rangle$. Put $\Phi'=\sum_c\langle U^{\prime c},\mathbf{r}^c\rangle$, with $U^{\prime c}$ interpolated on $\Pi'$ so that $`\sum_{\Pi'}\Phi'(\pi_1,\cdot)=(\Omega a')_{\pi_1}`$.
3. It sends each $`P_1^c=\sum_{\Pi_2}\Phi^c(Z,\cdot)`$, then $`P'=\sum_{\Pi'}\Phi'(Z,\cdot)`$ and $\omega$. The challenge is $\xi_1$.
4. It sends each $P_2^c=\Phi^c(\xi_1,Z)$, and $`P'_2=\Phi'(\xi_1,Z)`$. The challenge is $\xi_2$, and we put $\xi=(\xi_1,\xi_2)$.
5. It sends each product $J^c=\hat{\Gamma}^c(Z)\hat{S}(Z;\mathbf{r}^c(\xi))$, where $`\hat{\Gamma}^c=\sum_j\Gamma(\xi)_jZ^{\bar{m}-j}`$ and $\hat{S}=\sum_jZ^{j-1}S_j$. From this round on, the form $\langle U(\xi),\cdot\rangle$ counts as the last gate, with weight 1. The challenge is $\xi_4$, in the numbering of the instance page.
6. Let the curves $v(Z)$ and $U'(Z)$ interpolate $\mathbf{r}^c(\xi)$ and $U^{\prime c}(\xi_2)$ at the $z_c$. The prover sends $J'=\hat{S}(\xi_4;v(Z))$ and $J''=\langle U'(Z),v(Z)\rangle$. The challenge is $\xi_5$.
7. It sends one row for all slots, $v=v(\xi_5)$. The challenge is $\theta$. It is refused if it lies in $`\mathbb{F}_{2^{64}}`$, and the prover then tries later nonces.
8. It sends $\mathsf{g}'$, the combination of the committed polynomials from which one reads the value at $\theta$ of the row $v$, taken as a polynomial. The $\ell$ points are split into 64 equal strata, and the challenge picks $t$ of them and a point in each, all uniformly.

The tests form two chains. The left one is that of the instance page, and the right one is new. The correct native value is $nv_c=\hat{\Gamma}^c(\xi_4)$.

| Round | Equations of slot $c$ | Evaluation |
| --- | --- | --- |
| 3 | $`\sum_{\Pi_1}P_1^c=0`$ | $`\sum a_{\pi_1}P'(\pi_1)=\omega`$ |
| 4 | $`\sum_{\Pi_2}P_2^c=P_1^c(\xi_1)`$ | $`\sum_{\Pi'}P'_2=P'(\xi_1)`$ |
| 5 | the middle coefficient of $J^c$ is $P_2^c(\xi_2)$ | |
| 6 | $J^c(\xi_4)=nv_cJ'(z_c)$ | $`\sum_cJ''(z_c)=P'_2(\xi_2)`$ |
| 7 | $\hat{S}(\xi_4;v)=J'(\xi_5)$ | $J''(\xi_5)=\langle U'(\xi_5),v\rangle$ |

Both chains end at $v$, and two last tests tie $v$ to the commitment. The value read from $\mathsf{g}'$ must be that of $v$ at $\theta$, and the opened columns must fit $\mathsf{g}$ and $\mathsf{g}'$.

A merge proof with one slot takes the six rounds of Theorem 2 of the merging page. It too has $\bar{r}\ge 64$ and our draw of points, and its last message has one more degree than there.

**Theorem S2.3 (one evaluation).** Fix a slot $c$ and its records. There are bad sets for all rounds, outside which the following holds. If the verifier accepts with the correct $nv_c$ and any other native values, then rows fixed before $\rho_2$ solve the equations of slot $c$, and $\omega=a\Omega a'$ for their word. With four slots the errors are those of Theorem S5 of the instance page: $\varepsilon_1$ as there, then

```math
\frac{3}{q},\quad\frac{5(k_1-1)}{q},\quad\frac{5(|\Pi_2|-1)}{q},\quad\frac{2\bar{m}-2}{q},\quad\frac{4(\bar{c}-1)}{q},\quad\frac{k+16\bar{r}-1}{q-2^{64}}
```

in rounds 2 to 7. With one slot the first five are those of Theorem 2 of the merging page. In both cases the last error is $(\Theta/\ell)^t$.

*Proof.* Take four slots, and begin as on the merging page. Suppose that more than $\Theta$ columns fit $\mathsf{g}$. Outside the first bad set, Theorem 1G on [polynomial multipliers](../short-proofs/reed-solomon-polynomial-multipliers.md) says that they are the values of unique fractions $`\hat{f}_i/D`$, with $\deg D\le\bar{r}$. We take as the rows the polynomial parts of their binary components, modulo $X^k$, and otherwise zero rows. So the table, the first challenge and $\mathsf{g}$ fix the rows of all slots, and with them whether slot $c$ fails. Call a message *false* if it is not the honest one for these rows. If at most $\Theta$ columns fit both $\mathsf{g}$ and $\mathsf{g}'$, the bad last challenges are those that fall inside these columns, and Lemma 3 of the random-modulus page bounds their density. So let more columns fit.

*A false $v$ is caught.* It differs from the fraction $u$ that combines the components as the honest $v$ combines the rows, since the honest $v$ is the polynomial part of $u$. Let $`\hat{\psi}_i`$ be the weights in $\mathsf{g}'$, of degree below 128, so that the format allows $\deg\mathsf{g}'\le k+127$. Both $D\mathsf{g}'$ and $`\sum\hat{\psi}_i\hat{f}_i`$ have degree at most $k+\bar{r}+127\le\Theta$ and agree on the columns that fit, so they are equal. The product $\tilde{D}$ of the 16 conjugates of $D$ is binary, and $\tilde{D}(v-u)$ is a nonzero polynomial of degree below $k+16\bar{r}$. Multiply the identity by $\tilde{D}/D$ and read both sides at $\theta$. The test on $\mathsf{g}'$ then makes $\theta$ a root of $\tilde{D}(v-u)$. These roots are the seventh bad set.

In the other rounds, a challenge is bad if a false polynomial meets the honest one there.

*Suppose that slot $c$ fails.* Its weighted defect is a nonzero polynomial of degree at most 3 in the variables of $\lambda$, whose roots are the second bad set. Going down the left chain, $P_1^c$, $P_2^c$, $J^c$, $J'$ and $v$ are then false in turn. The first four have degrees at most $5(k_1-1)$, $5(|\Pi_2|-1)$, $2\bar{m}-2$ and $4(\bar{c}-1)$. The step from $J^c$ to $J'$ uses that the honest $J^c(\xi_4)$ is $nv_c$ times the honest $J'(z_c)$, and no other native value is read.

*Suppose instead that slot $c$ holds and $\omega$ is false.* Going down the right chain, $P'$, $`P'_2`$, $J''$ and $v$ are false in turn. The first three have degrees at most $k_1-1$, $|\Pi_2|+|\Pi'|-2$ and $2(\bar{c}-1)$, within what the first case pays in the same rounds. This uses no native value at all. Whether slot $c$ fails is settled before $\rho_2$, so the two cases' errors do not add.

With one slot, the proof of Theorem 2 of the merging page stands with our last bad set, since $\bar{r}\ge 64$ keeps the same two degrees at most $\Theta$. ∎

With our parameters, every round of the four-slot proof has error below $2^{-114}$ before grinding. S10 lists the values, which allow for a slight bias in the draw of points.

**Packing.** Our four-slot type packs 32 bit rows $`b_{jp}`$ into each polynomial, rather than 16. It commits to $`\sum\beta_jX^pb_{jp}(\varsigma)`$, where $\varsigma=X^2+X$, $(\beta_j)$ is a basis of $\mathbb{B}$ and $`p<2`$. The multipliers lie over $`\mathbb{F}_{2^{32}}`$, with $\bar{r}\ge 128$, $\Theta=2k+3\bar{r}-1$ and $`\deg\mathsf{g}'<2k+256`$. The response $\mathsf{g}'$ is read by the map in Section 4 of the random-modulus page that sends $\varsigma$ to $\theta$.

The proof stands, with Theorem 1G at length $2k$ and the same error in round 7. The $\beta_jX^p$ are a basis of $\mathbb{B}(X)$ over $`\mathbb{F}_2(\varsigma)`$, so fractions over $D$ still have binary components. In place of $\tilde{D}$, take the characteristic polynomial of $\varsigma$ on $\mathbb{B}[X]/D$, as a space over $`\mathbb{F}_2`$. It is binary and has degree at most $16\bar{r}$. By Cayley–Hamilton its value at $\varsigma$ is a multiple of $D$, so it clears each fraction to a polynomial of degree below $2k+32\bar{r}$ in $X$, whose components have degree below $k+16\bar{r}$. The weights $`\hat{\psi}_i`$ have degree below 256, so both sides of the identity have degree below $2k+\bar{r}+256\le\Theta+1$. Finally, the reading map is linear over $`\mathbb{F}_2[\varsigma]`$.

### Putting Check in a slot

It remains to write Check as the equations of a slot. The records may enter only through the weights $\Gamma$, so Check must be linear in the gates. This is less to ask than it seems. Once the challenges are known, most tests are linear relations among the strings that get hashed and their hashes. A step of a Merkle path says that a hash is the left or the right half of the next input, and the challenge says which, through weights 0 and 1.

Read the strings as *16-bit symbols*, the elements of $\mathbb{B}$. As in Section 4 of the merging page, a test is *hash-linear* if each of its conditions is one of the following, with weights computed from the record and, for a content, from $g$:

- (a) an affine relation among 16-bit symbols of the hashed strings and their hashes;
- (b) the same with weights on single bits, a *form on bits*;
- (c) the same plus a combination of gates, applied to a vector whose entries are such forms.

The test *fits* a grid that has cells for all its calls, with their first rows over $\Pi'$, a wide row for the vector, and 2,048 spare bits for each form on bits. The spare bits hold *hints*, auxiliary values that the prover supplies and the equations verify. The gates *hold* a permutation if a call can be laid on bit rows, by equations that read no record, whose solutions are its runs. The first row must give the input, and each 16-bit symbol of the rate and each 128-bit pack of the capacity, of both input and output, must be a gate.

The group proof's one test of higher degree is (3), so the gates must be able to express its symbols. We admit a group type to a slot only on this condition:

**(Al)** For all records, the combination of nonlinear symbols in test (3) lies in the $\mathbb{K}$-span of the gates, as a formal polynomial in $v$ and in four entries tied to $c(r)$. The gates that it uses read neither a hint nor the two entries of the product gate below. Test (1) weighs whole 16-bit symbols, and $\tau(1)=1$.

Agreement on bits alone would not do, because the entries of $v$ lie in $\mathbb{K}$.

**Lemma S2.4 (Check is hash-linear).** Assume (Al), and let one gate be the product of two further entries. Then Check is hash-linear for group proofs, for approval proofs together with $\varphi$, and for merge proofs on these gates. A slot needs one shared vector and at most two forms on bits. Suppose also that the gates hold the permutation of $H$, and that one layout and one $U$ serve all kinds. Then, with slots laid out as in Theorem 3(i) of the merging page, the merge proof has (N) and is complete for each kind that fits.

*Proof.* The hashing is all (a), with weights 0, 1 or constants. This covers columns, paths, the subroot of the column tree that a challenge names, the chains of digests, their *climbs* to a root that several proofs may share (laid out to depth 8, with unused steps switched off), truncation to 60 bytes and the formats. So is $\varphi$. As on the merging page, the hashing needs free data to fill whole 16-bit symbols, which hold no tag or padding. A group's nonce does so, since it is the low 32 bits of its call's number (Appendix A of [the design](logged-design.md)) and Check does not test its range.

In a group proof, tests (1), (2) and (5) are (a). So are the linear terms of (3), which include the subroots of the epoch trees. The rest of (3) is (c), and (4) is (b). Test (5) may also be written as one equation with a hint in $\ker\tau$.

In an approval proof (S3), tests T3 and T4 are (a). Test T1 puts weights $\zeta$ on terms $\sigma^j(y)$, where $\sigma$ is squaring. Since $\zeta\sigma^j(y)=\sigma^j(\sigma^{-j}(\zeta)y)$, it is (b). Test T2 is the product gate on the two further entries.

A merge proof encodes its messages as in Theorem 3(ii) of the merging page. Field elements fill whole 16-bit symbols, and the digests hash prefixes of one string, so the calls that they share are laid out once. With one slot, that theorem covers the tests. With four, Theorem S5 of the instance page covers the old tests, and the new chain is (a). Hints and idle siblings are free data of the word.

Theorem 3(i) of the merging page now gives equations for the slot. The block $\Omega_c$ of every solution in bits holds bodies that pass Check and $\varphi$, and bodies that pass extend to a solution. The second fact gives completeness. The first gives (N), since Theorem S2.3 supplies a solution and a true evaluation. ∎

**Instance.** We take $k=1{,}640$, $\bar{m}=244$ and $k_1=64$. One number $j$ sets the size of a slot: $k_2=13j$, $|\Pi_2|=4j+3$ and $|\Pi'|=j$, which leaves room for $64j$ calls of four rows each.

A slot with $j=31$ has space for 1,984 calls, and Check of a four-slot merge proof of that size uses 1,965, so a slot is large enough for its own verifier. The corresponding figures at $j=35$ are 2,240 and 2,069. Check of a group with its approval proof uses 1,553, 1,764 and 2,227 calls at the capacities $K=128$, 256 and 512, and we accordingly choose $j=31$ for the first two capacities and $j=35$ for the third. We [took these counts from the prototype's layouts](../../code/systems/logged-ledger-theorems-soundness/slots/run.out).

Sizes aside, there are five kinds of slot: void, a group with or without an approval proof, and a merge proof with one slot or four. The merging page gives each kind a layout of its own, whereas ours share one. So the mechanical checks are (Al), the shared layout, the basis used for packing, that each equation of a slot has its own monomial, that every entry of the shared vector is tied, and that one $U$ serves the hints of both forms on bits. An entry that a gate reads and no equation fixes would let a prover solve for it under a false native value. So idle entries and idle hints are tied to 0, and the product gate's two entries are tied to the approval proof's forms, to a child merge proof's $v$, or else to 0. [A program](../../code/systems/logged-ledger-theorems-soundness/slots/slots.py) runs these checks on the prototype's merge proofs at all three capacities.

Two of them read no record. The packing is a fixed map, which the program tests at random points. For (Al), the tables name 21 symbols, each packed into a vector $\mathsf{y}\in\mathbb{K}^{64}$, and test (3) reads such a vector only as $`\sum_{e<4}\gamma_e\cdot(\text{quarter }e\text{ of }\mathsf{y})`$ times a scalar, with quarters as in the list of gates below. The record sets the $\gamma_e$ and the scalars, and nothing else. So the first part of (Al) holds for all records once each quarter is a gate or a constant multiple of one. These are identities between polynomials of degree at most 4, and the program tests them at a random point over $\mathbb{K}$, where a false one survives with probability at most $4/q$. The gates in question are 144 to 232 and 234 to 241, which read no hint and neither entry of the product gate. Test (1) weighs whole elements of $\mathbb{K}$, and $\tau$ reads the coefficient of $\beta_0=1$ in the basis $`(\beta_{16i})`$ of $\mathbb{K}$ over $\mathbb{B}$.

The other checks concern weights that depend on the record, and the program runs them on one record of each kind. It reads each slot's equations off the prover, matches them to the calls and tests of Check one by one, and finds the cells and monomials of the tables that Lean proves correct for all records (see the end of this page). For groups, whose columns have other lengths than in Lean's instance, it compares with the rule of Lean's layout. That the prototype computes these tables on every record is only sampled in this way, and stays part of the hypothesis on circuits.

A 16-bit symbol that a format fills with 0 has an equation of its own, so the other equations may give it any weight. The choice changes no solution, but it enters $\Gamma$ and so $nv_c$, and provers and validators must make the same one. It arises in the last message of a four-slot merge proof, which holds the 3,536 coefficients of $\mathsf{g}'$. Counting symbols from 0, the odd coefficients stand at places 1,600 to 3,367, zeros at the next 24 places, and the even coefficients before and after. In a slot over such a proof, [the tests of the opened columns](../../code/systems/logged-design/chain/validator/proofs/merge_slot.h) give each of these zeros the weight of the same place in the second message, $\mathsf{g}$. The form on bits that reads $\mathsf{g}'$ at $\theta$ treats them as 24 more odd coefficients.

### The list of gates

Let $`\beta_0,\ldots,\beta_{127}`$ be a basis of $\mathbb{K}$ as in Section 4 of the merging page, chosen so that $\beta_0,\ldots,\beta_7$ is the polynomial basis of the byte field of AES and $`\beta_{8i+u}=\beta_{8i}\beta_u`$. The first 1,600 entries of a row $v\in\mathbb{K}^{1640}$ form a Keccak state, with *lanes* $`x_a[z]=v_{64a+z}`$ for $`a<25`$ and $`z<64`$. Entries 1,600 to 1,603 select the rounds, entries 1,620 to 1,623 are the factors in gates 220 to 227, 232 and 233, and entries 1,604 to 1,619 and 1,624 to 1,639 are hints.

Let $\mathcal{L}$ be the linear layer of a Keccak round, read $\mathbb{K}$-linearly, and let $`\mathsf{RC}_i`$ be the constant of round $`i<12`$ of $H$'s permutation, which is round $12+i$ of Keccak-f. We read it as a state that is zero outside lane 0. Lane numbers step cyclically inside $5\lfloor a/5\rfloor,\ldots,5\lfloor a/5\rfloor+4$. Put

```math
\chi(x)_a=x_a+(x_{a+1}+1)x_{a+2},\qquad\mathrm{Iv}_a=x_a+(x_{a+1}+1)\chi(x)_{a+2},\qquad\mathrm{Bk}=\mathcal{L}^{-1}\mathrm{Iv},
```

```math
\kappa_n=\sum_{i<4}v_{1600+i}\mathsf{RC}_{3i+n},\qquad\mathrm{Fw}=\chi\mathcal{L}(\chi\mathcal{L}(x+\kappa_0)+\kappa_1)+\kappa_2.
```

A row holds a state just after $\chi$, and on bits Iv is $\chi^{-1}$. So Bk goes one round back, at degree 3, and Fw goes two rounds forward, at degree 4. That is how four rows cover twelve rounds.

For a state $y$, write $`[y]_a^b=\sum_{a\le n\le b}\beta_{n\bmod 8}\,y_n\in\mathbb{K}^{64}`$. Products of such vectors are taken entry by entry, and *quarter* $`e<4`$ of $\mathsf{y}\in\mathbb{K}^{64}$ is $`\sum_{i<16}\beta_{8i}\mathsf{y}[16e+i]`$. We number the gates from 0. The first 144 hold the permutation, and most of the others are there to meet (Al).

| Gates | Definition |
| --- | --- |
| 0–71 | of Fw, the 68 symbols of the rate (each 16 entries against $`\beta_0,\ldots,\beta_{15}`$), then the 4 packs of the capacity |
| 72–143 | the same of Bk |
| 144–159 | the quarters of $`[y]_0^7,[y]_8^{15},[y]_{16}^{23},[y]_{24}^{24}`$, in this order, for $`y=\mathcal{L}\,\mathrm{Fw}`$ |
| 160–187 | the quarters of $`[y]_0^1,[y]_2^3,[y]_4^7,[y]_8^{15},[y]_{16}^{16},[y]_{17}^{23},[y]_{24}^{24}`$ for $y=\mathrm{Fw}$ |
| 188–203 | as 144–159, for $y=\mathrm{Iv}$ |
| 204–219 | as 144–159, for $y=\mathrm{Bk}$ |
| 220–223 | the quarters of $`v_{1620}\sum_{u<8}\beta_u(\mathrm{Bk}_u+\mathrm{Bk}_{8+u})`$ |
| 224–227 | the quarters of $`v_{1621}\sum_{u<8}\beta_u(\mathrm{Bk}_u+\mathrm{Bk}_{4+u})`$ |
| 228–231 | the quarters of $`\sum_{u<8}\beta_ux_ux_{8+u}`$ |
| 232 | $`v_{1620}v_{1621}`$ |
| 233 | $`v_{1622}v_{1623}`$, the product gate of Lemma S2.4 |
| 234–237 | the quarters of $\mathsf{x}'\mathsf{y}+\mathsf{x}$, where $`\mathsf{x}=[x]_0^7`$, $`\mathsf{y}=[x]_8^{15}`$, and a prime puts $\beta_u^2$ for $\beta_u$ |
| 238–241 | the quarters of $\mathsf{y}'\mathsf{x}+\mathsf{y}$ |
| 242 | 1 |
| 243 | $\langle U(\xi),v\rangle$, with four slots only |

Gate $n$ is $`S_{n+1}`$, and takes the power $Z^n$ in $\hat{S}$. Gate 243 is the form of round 5. All degrees are at most 4, and only gate 243 reads a hint.

## S3. The approval proof

The device must prove that it knows AES-256 keys $z,k'$ with $rk=\mathrm{Com}(F(z);k')$, and reveal nothing more. AES is affine apart from its S-boxes, and each S-box can be written as one product $XB=C$. Interpolating over all the S-boxes turns the relation into one identity of polynomials, which the verifier tests at $s$ random points of a larger field. This is how Banquet, by [Baum et al.](https://eprint.iacr.org/2021/068), checks its S-boxes. The prover commits to its witness in a table, and ties the values at those points to the table by opening a few columns. The table's rows are so short that soundness follows from counting sets of columns.

There is one complication. The three sides of a product are affine in the witness's *bits*, whereas the table proves claims that are linear in its *symbols*, the field elements that hold those bits. Squaring bridges the two. In $`\mathbb{F}_4`$, the high bit of $\mathsf{t}$ is $\mathsf{t}+\mathsf{t}^2$. So a weighted sum of high bits is $`\sum c_i\mathsf{t}_i+(\sum\sqrt{c_i}\,\mathsf{t}_i)^2`$, and two linear claims determine it.

As in S2, $\mathbb{B}\subset\mathbb{K}$ have $2^{16}$ and $q=2^{128}$ elements. Our symbols lie in $\mathbb{B}=\mathbb{A}+\mathbb{A}\iota$, where $\mathbb{A}$ is the byte field of AES, so each holds two bytes. Let $\sigma(y)=y^2$, and let Tr be the trace from $\mathbb{K}$ to $\mathbb{B}$. Every additive map on $\mathbb{B}$ has the form $`\sum_{j<16}\gamma_j\mathsf{t}^{2^j}`$. So an $`\mathbb{F}_2`$-affine map from symbols to $\mathbb{K}$ is $`\sum_{j<16}\sigma^j(p_j)`$, where its *parts* $p_j$ are affine forms over $\mathbb{K}$. A map that is $\mathbb{A}$-affine in the bytes needs only $j=0$ and $j=8$.

### The protocol

**Relation.** $F$ and $P$ have $n=669+1{,}443$ S-boxes, once we share those with identical inputs and drop the one under the last byte of $F$, which is set to 0. The *variables* are the bytes of $z$ and $k'$, and the output $v_u$ of each S-box $u$, less its constant. The input $x_u$ is $\mathbb{A}$-affine in the variables, and so are the seven 128-bit words $cl_j$ of $\mathrm{Com}(F(z);k')$. The preimage $y_u$ of $v_u$ under the S-box's linear layer is additive in $v_u$. That these maps are those of FIPS 197 is a mechanical check, which [a program](../../code/systems/logged-ledger-theorems-soundness/tables/approval_tables.py) runs on the prototype's tables. The relation asks that $y_u=x_u^{254}$ and $cl_j=rk_j$.

Each S-box becomes a *gate*

```math
X=x,\qquad B=y^{128}+\iota y^2,\qquad C=x^{128}+\iota y.
```

On bytes, $XB=C$ says that $x^2y=x$ and $xy^2=y$, which is $y=x^{254}$. The three sides have 2, 16 and 16 parts. Each of the 34 has a *part index* $\varkappa$, with exponent $j(\varkappa)$.

The prover will reveal parts, so we add $8s$ *pad gates* to hide them. Each has 34 symbols $`a_{\varkappa}`$ of its own, and each of its sides is the sum of $`\sigma^{j(\varkappa)}(a_{\varkappa})`$ over that side's indices. From here on, $`X,B,C\in\mathbb{B}[Y]_{<n_1}`$ interpolate all the gates on $n_1=n+8s$ points of $\mathbb{B}$, whose vanishing polynomial is $Z$. The gates hold exactly when $XB+C=ZQ$ for some $`Q\in\mathbb{B}[Y]_{<n_1}`$.

**Table.** A row is a polynomial over $\mathbb{B}$ of degree at most $d'=k_0+l-1$, where $l$ is the number of columns opened. It is committed at $\ell$ points, split into equal strata. Its *cells* are its values at $k_0$ other points, whose vanishing polynomial is $Z_0$. The cells hold the variables, the pads and the $n_1$ coordinates of $Q$. Further rows hide the responses: $\eta$ *masks*, and $M_0$ and $M_1$, each of eight rows read as one over $\mathbb{K}$. Put $A=d'+k_0+1$.

An honest prover takes $Q=(XB+C)/Z$, and draws everything else uniformly, subject to two conditions. The cells of $M_0$ sum to 0, and each pad gate meets $XB=C$, which it solves for the symbol of $C$ with $j=0$.

**Round 1.** The prover commits to the $\ell$ columns. The challenge is a uniform Hankel matrix $\Gamma$ over $\mathbb{B}$, and points $r_1,\ldots,r_s\in\mathbb{K}$ that are uniform given that three fixed bits of $`\mathrm{Tr}\,r_i`$ spell $i$.

**Round 2.** The prover sends $R$, the masks plus $\Gamma$ times the other rows, as $\eta$ polynomials of degree at most $d'$. For each $r=r_i$ it sends the values $`p_{i\varkappa}`$ of the 34 parts of

```math
X(r),\qquad B(r),\qquad(C+ZQ)(r)+Z(r)^2\sum_jr^jcl_j.
```

Summed under the $\sigma^j$, the parts give three claimed values $`e'_i,f'_i,v'_i`$. The prover also sends $e_i$ and $f_i$, honestly copies of $`e'_i`$ and $`f'_i`$. Let $\hat{e}$ and $\hat{f}$ interpolate these at fixed distinct points $o_i$. Last it sends $\hat{h}$ of degree at most $2s-2$, honestly $\hat{e}\hat{f}$. The challenge is $\vartheta_i$, $`\beta_{\varkappa}`$, $\xi$ and $3s$ weights $\zeta$, all uniform in $\mathbb{K}$.

**Round 3.** The weights $`\delta_{i\varkappa}=\beta_{\varkappa}\sigma^{-j(\varkappa)}(\vartheta_i)`$ merge all the parts into one affine form in the cells. Let $c_0$ be its constant, and let $`w_{\mathrm{row}}`$, of degree below $k_0$, interpolate its weights on a row's cells. The prover sends

```math
V=M_0+Z_0M_1+\sum w_{\mathrm{row}}\cdot\mathrm{row},
```

of degree below $A$. The challenge picks $l$ distinct strata and a point in each.

Check tests the digests and the following.

- **T1.** The $\zeta$-weighted sum of the *brackets* $`e_i+e'_i`$, $`f_i+f'_i`$ and $`\hat{h}(o_i)+v'_i+Z(r_i)^2\sum_jr_i^jrk_j`$ is 0.
- **T2.** $\hat{e}(\xi)\hat{f}(\xi)=\hat{h}(\xi)$.
- **T3.** $V$ sums over the $k_0$ points to $`c_0+\sum\delta_{i\varkappa}p_{i\varkappa}`$.
- **T4.** Each opened column *fits* $R$ and $V$: it gives their values at its point.

On $V$, T3 and T4 are the test of linear constraints in Ligero, by [Ames, Hazay, Ishai and Venkitasubramaniam](https://eprint.iacr.org/2022/1608) (Section 4.2, masked in Section 4.6.2). Only T2 has a product, and no weight depends on a message. That is what Lemma S2.4 needs to put Check in a slot.

The proof travels in a *wire form*, which omits whatever is determined by zero brackets, $\hat{h}=\hat{e}\hat{f}$, T3 and T4. All parties unpack it and run Check, and a block proof's constraints also require the body to have this shape.

### Soundness by counting

A cheater's columns need not come from polynomials at all. Call a choice of one polynomial of degree at most $d'$ for each row a *tuple*, and say that a column *lies on* a tuple if it holds the tuple's values. Any $d'+2$ columns that lie on no tuple are unlikely to fit any $R$, and with short rows we can afford a union bound over all such sets. [Feneuil and Rivain](https://eprint.iacr.org/2025/1085) take this bound in Theorem 1 of SmallWood. The next lemma gains a further factor because a cheater needs many such sets at once.

**Lemma S3.1 (counting).** Fix the columns. (a) Call $\Gamma$ bad if some $R$ of degree at most $d'$ fits $A$ or more columns that lie on no one tuple. The bad $\Gamma$ have density at most $`\varepsilon_{\Gamma}`$. (b) At most $L$ tuples have $A$ or more columns lying on them. Here

```math
\varepsilon_{\Gamma}=(d'+2)\binom{\ell}{d'+2}|\mathbb{B}|^{-\eta}\Big/\binom{A}{d'+1},\qquad L=\binom{\ell}{d'+1}\Big/\binom{A}{d'+1}.
```

*Proof.* (a) Call a set of $d'+2$ columns *false* if some row other than a mask has degree above $d'$ on it. The parity check for degree $d'$ then gives a vector $\mathsf{v}\ne 0$ on these rows. Some $R$ fits the columns exactly when $\Gamma\mathsf{v}$ equals the masks' check. Going by the last nonzero entry of $\mathsf{v}$, the vector $\Gamma\mathsf{v}$ is a triangular image of $\eta$ distinct entries of the Hankel matrix. So it is uniform, and the set passes with probability $|\mathbb{B}|^{-\eta}$. If $\Gamma$ is bad, the interpolant of any $d'+1$ of the fitting columns misses another of them. These $d'+2$ columns are a false set, since otherwise the masks, which are $R$ plus $\Gamma$ times the other rows, would have degree at most $d'$ there too. So at least $\binom{A}{d'+1}/(d'+2)$ false sets pass, and Markov's inequality gives the bound. (b) Two tuples share no $d'+1$ columns, and each of those counted has $\binom{A}{d'+1}$ such sets. ∎

[Note 000005](../../../000005-pq-voprf/writeup/app/nizk.tex) counts more sharply, in Lean, and [Jo](https://eprint.iacr.org/2026/1432) reaches its count in another setting: at least $\binom{A-1}{d'+1}$ of the sets are false. That lowers $`\varepsilon_{\Gamma}`$ by the factor $(d'+2)(A-d'-1)/A$, which is about 22 in the instance below. Our figures use the lemma as stated.

Let $\mathrm{cov}(j)$ be the largest probability that all the opened columns fall in a given set of at most $j$.

**Theorem S3.2 (the approval proof).** Let $2\le s\le 7$, and put

```math
\varepsilon_1=\varepsilon_{\Gamma}+L\Big(\frac{8(2n_1+6)}{q}\Big)^s,\qquad\varepsilon_2=\frac{2s-2}{q},\qquad\varepsilon_3=\mathrm{cov}(A-1).
```

Outside bad sets of densities at most $\varepsilon_1$ and $\varepsilon_2$ in rounds 1 and 2, the following holds for every set of columns. If the accepted last challenges that fall inside the set have density above $\varepsilon_3$, then interpolating those of its columns that fit $R$ and $V$ gives a witness. This is column knowledge (CK), and (S) follows. Completeness and (Z1) hold for all challenges, and for every $rk$ the simulated views pass in wire form.

*Proof.* For a tuple, put

```math
\Delta=XB+C+ZQ+Z^2\sum_jY^j(cl_j+rk_j).
```

The first three terms have degree below that of $Z^2$. So if $\Delta=0$, then $cl_j=rk_j$ and all gates hold, and the tuple is a witness. For any tuple, sum its true $V$ over the $k_0$ points. The term $Z_0M_1$ vanishes there, so the sum is that of $M_0$'s cells, plus $c_0$, plus the $\delta$-weighted sum of the true parts. An honest prover has $\Delta=0$, so its brackets vanish, and its cells of $M_0$ sum to 0. It therefore passes every test.

*Round 1.* The challenge is bad if $\Gamma$ is, or if one of the $L$ tuples has a nonzero $\Delta$ that vanishes at every $r_i$. The degree of $\Delta$ is at most $2n_1+6$, and the $r_i$ are independent and uniform on sets of size $q/8$.

*Round 2.* If $R$ fits $A$ or more columns, then all the columns that it fits lie on one tuple, which is among the $L$. Otherwise the bad set is empty. Suppose that the tuple is no witness. If a bracket is nonzero, the bad challenges are those that pass T1, of density $1/q$. Otherwise, if $\hat{h}\ne\hat{e}\hat{f}$, they are those that pass T2.

In the remaining case the parts sent make $`e'_if'_i+v'_i+Z(r_i)^2\sum_jr_i^jrk_j`$ zero. Its true value $\Delta(r_i)$ is nonzero for some $i$, so a part of some index $\varkappa$ is false. The bad challenges are those at which the tuple's true $V$ passes T3, that is, the $\delta$-weighted error equals the sum of $M_0$'s cells. The errors of index $\varkappa$, under the uniform weights $\sigma^{-j(\varkappa)}(\vartheta_i)$, cancel with probability $1/q$. If they do not, $`\beta_{\varkappa}`$ makes the whole error uniform. So the density is at most $2/q$.

*Round 3.* A density above $\varepsilon_3$ inside a set gives $A$ columns there that fit $R$ and $V$. As $V$ has degree below $A$, it is the tuple's true $V$. It passes T3, so by round 2 the tuple is a witness, and any $d'+1$ fitting columns give it. For (S), let the last bad set be all the accepted challenges, whenever their density is at most $\varepsilon_3$.

*Simulation.* The traces of the $r_i$ are nonzero and distinct, and Tr vanishes on $`\mathbb{F}_{2^{64}}`$, which holds every proper subfield of $\mathbb{K}$. So the $r_i$ have $8s$ distinct conjugates over $\mathbb{B}$, none of them in $\mathbb{B}$. A $\mathbb{B}$-combination of the pad gates' Lagrange polynomials is a divisor of $Z$ times a polynomial over $\mathbb{B}$ of degree below $8s$, so it vanishes at every $r_i$ only if it is 0. Hence the $8s$ pads of one index map bijectively onto $\mathbb{K}^s$, also through the twists $\sigma^{\pm j}$. The coordinates of $Q$ and the pads that the prover solves for enter only the part of the third value with $j=0$. The parts of the other 33 indices depend only on variables and on free pads of their own, so these $33s$ parts are uniform. Zero brackets and $\hat{h}=\hat{e}\hat{f}$ fix the rest.

The rows with cells have $l$ free coefficients, so they are uniform at the $l$ opened points, given all cells. The masks make $R$ uniform. Every polynomial of degree below $A$ is $M_0+Z_0M_1$ for some pair of degree at most $d'$, by division, so $V$ is uniform subject to T3. Given $V$, the row $M_1$ is uniform at the opened points, because adding $Z_0e$ to $M_0$ and $e$ to $M_1$, with $`\deg e<l`$, preserves $V$ and the cells of $M_0$. T4 gives the rest of each opened column. The simulator samples in this order, and needs no witness. Its view meets every equation from which the wire form recovers what it omits. ∎

**Instance.** We take $\ell=1{,}024$ points in 64 strata, $l=37$, $k_0=32$, $\eta=26$ and $s=4$, with no grinding. There are 177 rows of degree at most 68, and $A=101$. [We compute](../../code/systems/logged-ledger-theorems-soundness/approval_errors.py) errors of $2^{-133.2}$, $2^{-125.4}$ and $2^{-125.8}$. The bound $L$ is enormous, about $2^{273}$, but a false tuple survives four points with probability below $2^{-451}$.

For cov we spread the 100 columns as evenly as possible over the strata, and allow for the slight bias of the draw. That is the worst case, because elementary symmetric polynomials are Schur-concave. The simpler bound $(100/\ell)^l$ gives $2^{-124.1}$.

In [the prototype](../../code/systems/logged-design/chain/approval), Check [takes](../../code/systems/logged-design/chain/approval/test.out) 351 calls. The wire form has 30,410 bytes, three quarters of them in the opened columns and their paths.

## S4. The block proof

The bodies behind 910 unmerged payments come to about 170 MB, and a block keeps a block proof of about 90 kB in their place (S10). Checking those bodies is mostly hashing. How can one short proof cover more than a million hash calls?

The block prover commits to a single Keccak state from the middle of each call. Running the permutation backward and forward from any such state gives a true call. So it remains to show that the calls are wired together properly and pass the items' other tests. Sumcheck rounds reduce all these constraints to one linear claim on the calls' inputs and outputs, and then carry it through the permutation to the committed states. A polynomial commitment opens that last claim. The design is close to that in Section S2 of [the flat ledger's supplement](flat-ledger-theorems-details.md), and the commitment is that of [the flat block proof](../short-proofs/flat-block-proof.md).

No circuit ever verifies a block proof, so its Merkle trees can be built from the oracle $G'$. Barring a collision or a lucky guess, every column that a prover can open then stands in the log of queries to $G'$. A *reader* decodes the states from that log, with no rewinding.

Below, $\mathsf{p}$ is the permutation of $H$, and $q=|\mathbb{K}|$. With $\beta$ running over the bits of an index, put $`\mathrm{eq}(r,i)=\prod(1+r_{\beta}+i_{\beta})`$ and $`\vartheta^j=\prod\vartheta_{\beta}^{j_{\beta}}`$. The multilinear extension of $f$ is $\tilde{f}(r)=\sum_i\mathrm{eq}(r,i)f(i)$. A round of *degree* $d$ lets a false claim survive with probability at most $d/q$ (Lemma S4.1).

### Constraints and table

**Constraints.** V fixes an *item type* from the sort of item, the capacity $K$ and the record. The type lists calls $\mathrm{Out}=\mathsf{p}(\mathrm{In})$, wires, and constraints, each of which says that a wire is 0. A *wire* is one of these:

- the constant 1, or a *public word*, an element of $\mathbb{K}$ computed from the record and other public data;
- a *view*, an $`\mathbb{F}_2`$-linear map from bits of In and Out to $\mathbb{K}$;
- a *sum*, with fixed coefficients, of earlier wires and products of two.

For example, a step of a Merkle path takes constraints $`y+x_0+c\,(x_0+x_1)=0`$. The view $y$ is 128 bits of a hash, the views $x_0,x_1$ are the matching bits in the two halves of the next input, and the public word $c$ is a bit of the position.

A list is sorted into *classes* $a=0,1,\ldots$ of distinct types, in a fixed order, with $N_a\ge 1$ records each. A class of more than two full items is *stacked*. One sumcheck runs over all its records, so its public words are wires, of depth 0 like the views. Any other class is *thin*. Its records are taken one by one, and a wire that reads no view is a constant of the record. So our example has a product if it is stacked, and is linear if it is thin. Heads have no product on either reading.

A product of two wires that are not constants is deeper than its factors, a sum is at least as deep as its terms, and no depth exceeds 4. Certain wires are fixed as *pivots*, so that each product is $`s\,u\,u'`$ for a pivot $u$ and a wire $u'$, both of lower depth, and a constant $s$ (of the record, in a thin class).

We ask two things of an item type.

**(EQ)** At all challenges that V accepts in a record, a fixed program reads a body, in linear time, from the In and Out of the item's calls and what step 0 below hashes of the item. If these calls meet the constraints, the body passes the item's tests. Conversely, the calls that the tests make on a passing body, together with any calls that hold only hints whose values the constraints fix, meet the constraints.

**(Bind)** Public words are functions of the bytes hashed at step 0, and not of $G$. Those added by regrouping in step 1 may also depend on that step's challenges.

**Table.** A branch has one *table of shapes*. Each *entry* of it is a number of sites $J$, a multiple of 16, with parameters for the commitment, and a list takes the first entry with enough sites. Put $l=\lceil\log_2J\rceil$. Each call of each record owns a *site* $`c<J`$, fixed by the counts $N_a$, and the other sites below $2^l$ are idle. The list *fits* if there is such an entry ($J\le 2^{21}$), and if it has at most 64 classes, $2^{13}$ records, 128 thin records with products, 8 tables of subroots of capped length, degree 32 in step 1 and 1,000 rounds.

Part 9 of [the instance page](../recursion/merging-cutting-proofs-instance.md#9-the-final-proof) runs the twelve rounds outward from a middle state, two forward and one backward at a time. With the vectors of that page's lemma on two stages (Lemma S10 there) padded by zeros, it proves the following.

**(Gt)** A middle state $`w\in\mathbb{F}_2^{1600}`$ gives In bijectively. It determines states $f^D,h^D$ with $f^0=h^0=w$, $h^4=\mathrm{In}$, and $f^4=\mathrm{Out}$ up to a constant. On bits, a form $\langle U,f^{D+1}\rangle+\langle U',h^{D+1}\rangle$ unfolds in two *stages* to such a form in $f^D,h^D$ and constants. Each stage is an inner product $\langle A,B\rangle$ of length $2^{11}$, whose entries are affine in the stage's wires.

The *table* holds a state $w_c$ for each site $`c<2^l`$, with $w_c=0$ from $J$ on, so every site holds a true call. A 128-bit *word* packs one byte from each of 16 sites on a basis of $\mathbb{K}$. The entry lays the words injectively as coefficients of rows over $\mathbb{K}$, and the other coefficients are *spare*.

**Tower.** The commitment is a tower of *levels*, each of which hands a claim to a smaller one. Level 0 holds the table. A level commits to rows $\Theta$ over $\mathbb{K}$ by a Merkle tree over $\ell$ columns, at points of $`\mathbb{F}_{2^{32}}`$. It then answers random *samples*. At each, a level before the last sends the value of the multilinear extension of $\Theta$'s coefficients, and its slope in the first variable to be folded. The last level sends the value of a random combination of its rows.

Later the level receives a linear claim, with any public weights, on the contents of its words. Rounds of degree 1 *switch* this to a $\mathbb{K}$-linear claim on $\Theta$. Sumcheck rounds *fold* the rows together, and the result is reduced to a polynomial, which the next level commits to or the last level sends. The columns at $t$ random points test it.

We take the following from Lemmas 1 to 3 and Theorem R of the flat block proof. Only columns found in the log count. Let each level meet the inequalities of Lemma 2 there, or Lemma 3 for the last, at agreement $`a^{*}`$, the number of columns called $A$ there. Then its rounds have bad sets of the densities stated in Theorem R, which are determined by columns, messages and earlier challenges, and:

- *Uniqueness.* Outside the samples' bad set, and whatever the claim, at most one $\Theta$ has the values and slopes sent and fits as many columns as Lemma 2 asks. At the last level the values single out at most one table of rational functions. There $\Theta$ is its polynomial part, and need not fit the columns.
- *Descent.* Count two roots of each sumcheck round of a level as bad while the claim on $\Theta$ is false. If the verifier accepts on found columns with no bad challenge, then every level has a $\Theta$ whose claim is true, the one that Uniqueness names, and a reader returns it.

### The rounds

The verifier keeps a running claim $v$. We write "→ $y$ [$`d`$]" for uniform challenges $y$, drawn in a round of degree $d$. In most rounds $v$ is a linear form in a quadratic polynomial $P$:

| Round | The claim $v$ is |
| --- | --- |
| *sum* | $P(0)+P(1)$ |
| *eq*, on bit $\beta$ of a sum weighted by $\mathrm{eq}(r,\cdot)$ | $`(1+r_{\beta})P(0)+r_{\beta}P(1)`$ |
| *cross*, on $\langle A,B\rangle+\Lambda$ with the vectors cut in halves | the middle coefficient of $P=\langle A'+ZA'',ZB'+B''\rangle+Z\Lambda$ |

The prover sends two coefficients, and $v$ fixes the third. Then → $y$ and $v:=P(y)$, and an eq round also sets $`r_{\beta}:=y`$. So a cross round halves the vectors and multiplies the rest of the claim, $\Lambda$, by $y$.

A query to $G'$ holds a tag and at most three 32-byte digests, and the rounds chain a state. Each round has a nonce below $2^{b+8}$, which makes $b$ grinding bits vanish and the challenges valid. Nonces are coded as in the flat block proof, within its limits on $b$ and on the challenges per round. We take $b=10$ in step 1, 7 in cross rounds, 6 in eq and sum rounds and in the closings of step 2, and 5 in the other rounds of degree 1. The levels take $b$ from their entry.

**Step 0: commit.** The state starts from:

- digests of $pid$, the branch, $M$, and all ty, programs, weights, entries and rules;
- the counts by type, the entry and the lengths;
- V's own tables of subroots, one for each $(e,hist_e)$, which full items name by number;
- the field reserved for the prover's pay, which is null (S1);
- all the records, as bytes. A full item gives its stubs, its challenges and what the constraints read of its statement. A head gives $d_1$, $nx$, $p$, $g\bmod 8$ and the names. A top gives what Check reads of its record, its type and its label.

A long string is hashed as a tree, whose lengths and *places* (sort, height and index) these data fix. V itself queries and logs the last state. The prover then sends the root of level 0, which is sampled like a later level, or like the last if it is the only one.

**Step 1: weigh the constraints.** → vectors $\vartheta,\eta,r$ [degree at most 32], each with one entry for each bit of its index. Each class takes its own copy $r_a$ of the first $\lceil\log_2N_a\rceil$ entries of $r$. Constraint $j$ of record $i$ in class $a$ gets the weight $\eta^a\mathrm{eq}(r_a,i)\vartheta^j$, and $v=0$. From here the claim keeps the form

```math
\text{(I)}\qquad v=\sum_{a\text{ stacked}}\ \sum_{i<N_a}\mathrm{eq}(r_a,i)\Phi_a(i)+\sum_{a\text{ thin}}\ \sum_{i<N_a}\Phi_{a,i}.
```

Each $\Phi$ is a weighted sum of wires and products, and in a stacked class the weights do not depend on $i$. Terms may be regrouped under new public words, which in a stacked class must not depend on $r$.

**Step 2: remove the products.** For each depth $D=4,\ldots,1$:

1. Class by class, expand the sums of depth $D$. Constants move into $v$, those of a stacked class times $`\sum_{i<N_a}\mathrm{eq}(r_a,i)`$. A stacked class with products of this depth runs eq rounds [2] on $i$. Each such product enters $P$ as the product of its factors' multilinear extensions, and the class's other terms, lower products included, as the extension of one table over $i$. Records past $N_a$ count as 0, and all other classes as a constant of $P$.
2. Collect those products in one inner product, so that the claim is $\langle A,B\rangle+\Lambda$. Each pivot gives an entry of $A$, and its weighted cofactors the matching entry of $B$. A stacked class gives both folded at $r_a$, and a thin class gives a pair for each record. The entries have fixed distinct positions, with 0 elsewhere.
3. Run cross rounds [3], reading a challenge 0 as 1, until at most four terms $A_kB_k$ are left, or one at depth 1 of a list with a stacked class. Let $\varpi$ be the product of their challenges.
4. *Close.* The prover sends $\alpha_k$, honestly $A_k$, then → $\gamma_k$ [1]. The new $v:=(v+\sum\gamma_k\alpha_k)/\varpi$ claims to be $\Lambda+\sum(\alpha_kB_k+\gamma_kA_k)/\varpi$, which is linear in the $A_k$ and $B_k$.

**Step 3: sum over the sites.** Move constants and public words into $v$. What is left is $`\sum_c\langle Y_c,(\mathrm{In}_c,\mathrm{Out}_c)\rangle`$, with public weights $Y_c$ that are 0 at idle sites. Then $l$ sum rounds [2], with challenges $\varrho$, leave $\langle U',\widetilde{\mathrm{In}}(\varrho)\rangle+\langle U,\widetilde{\mathrm{Out}}(\varrho)\rangle$, where $(U',U)=\tilde{Y}(\varrho)$.

**Step 4: pass through the permutation.** Run the eight stages of (Gt), under a fixed field isomorphism, moving constants into $v$. Each takes $l$ eq rounds [2], nine sum rounds [2] on $\langle A,B\rangle$, and a closing with $\varpi=1$. What is left is $\langle U+U',\tilde{w}(\varrho)\rangle$.

**Step 5: open.** Run the tower on this claim. Bit $z$ of site $c$ weighs $`\mathrm{eq}(\varrho,c)(U+U')_z`$, and spare words weigh 0.

### Soundness

Once a table is fixed, every claim has a true value. Its *defect* is the claimed value plus the true one. A broken constraint starts a nonzero defect, and each round is unlikely to lose it.

**Lemma S4.1 (defects persist).** Fix a table. In steps 1 to 4, a round's new defect is the value at its challenges of a polynomial of degree at most $d$, fixed before they are drawn. This is the zero polynomial only if the old defect is 0 or, in step 1, if all constraints hold. A cross round evaluates it at the challenge as read, and has at most 3 bad challenges. Honest messages keep a defect of 0 at all challenges.

*Proof.* The table, the records and step 1's challenges fix all wires. In step 1, the coefficient of $\eta^a\vartheta^j$ is the multilinear extension of constraint $j$ over class $a$. Regrouping and expanding are identities.

In a quadratic round the polynomial is the sent $P$ plus the true one, and the old defect is the round's linear form in it. An eq round leaves constants unchanged. After a class's eq rounds, the factors and the table of other terms are multilinear extensions over $i$ at the new $r_a$, so the form (I) returns with the closing. A cross round has at most two roots, one of which may be 1 and so come from two challenges, and $\varpi\ne 0$. A closing turns a defect $\delta$ into $\big(\delta+\sum(\alpha_k+A_k)(B_k+\gamma_k)\big)/\varpi$.

In step 4, give the stages' wires their true values. By (Gt) the claim is $\sum_c\mathrm{eq}(\varrho,c)\Phi_c$, for one quadratic form whose weights do not depend on $c$. All $2^l$ sites hold calls, so constants weigh $\sum_c\mathrm{eq}(\varrho,c)=1$, and affine maps commute with folding. ∎

Next we show how to write an item's tests as constraints. Call a sum of public words times views, plus a public word, a *form*. Take the body $b$ unpacked, and count the equations that unpack a wire form among the tests. Suppose that the tests have the following shape, at every record that V accepts.

- **(F1)** They make a fixed list of calls. Each 128-bit piece of a call's input is a sum of public words times fixed $`\mathbb{F}_2`$-linear images of $b$ and of earlier outputs, plus a public word.
- **(F2)** Every bit of $b$ enters some call, and forms $\mathrm{Rd}$ give the pieces of $b$ back from the In and Out of its calls. Their public coefficients are bits.
- **(F3)** Each other test says that $\sum_mc_mQ_m=0$, for public words $c_m$ and fixed polynomials $Q_m$ in views of In and Out, given by circuits of product depth at most 3.

The *type of these tests* has the same calls as the tests. Its constraints are the equations of (F1), with $b$ replaced by $\mathrm{Rd}(\mathrm{In},\mathrm{Out})$ and each product of two public words treated as a single public word, together with the equations of (F3).

**Lemma S4.2 (the constraints express the tests).** (i) The type of such tests meets (EQ), and has depth at most 3 when thin and 4 when stacked. It meets (Bind) if its public words are computed from what step 0 hashes. (ii) The tests of heads, full items and tops have this shape. Heads have one type for each $p$ and $g\bmod 8$, and no product. A group and its approval proof form one type, so no approval proof stands alone. (iii) Let a test be hash-linear (S2), with calls that meet (F1) and (F2) and gates of product depth at most 4. Then it has thin constraints that meet (EQ).

*Proof.* (i) A linear map commutes with coefficients that are bits, so the equations of (F1) are forms. Let calls with $\mathrm{Out}=\mathsf{p}(\mathrm{In})$ meet the constraints, and put $b=\mathrm{Rd}(\mathrm{In},\mathrm{Out})$. By induction along the list, each input is the one that (F1) prescribes for $b$ and the earlier outputs. So the calls are those that the tests make on $b$, and the views have the values that the tests read. The other constraints are then the tests themselves. Conversely, on the calls of a passing body, Rd returns that body by (F2), and all constraints hold. A form has depth 0 when thin and 1 when stacked, and a term $c_mQ_m$ is one level deeper than $Q_m$ when stacked. In each product we take the public word, or else the first factor, as the pivot.

(ii) In every item, tags, numbers, lengths, padding, fill and the capacity of a first call are constants, and $nx$, $m$ and the digests are public words. A later call of a sponge takes the output before it plus a block, and Rd reads the block as their sum. So the messages, columns, salts, ports and nonces are views at fixed places. A step of a path with position bit $c$ puts the child in one half of the input and a sibling in the other, and Rd reads the sibling as $(1+c)x_1+cx_0$. The subroot that a challenge names is a sum of the 64 subroots under public bits, of which one is 1. That gives (F1) and (F2). The other tests read no sibling, and we go through them.

*Heads.* Open reads the head unpacked, so what its wire form leaves out (siblings of absent groups, and $B'$ in a ring of one group) is free here. The type fixes the lengths and the positions of the climb. The tests are the truncation to $d_1$, the names, whose bit 0 is affine in the hash, and $y^1=0$ if $p=0$. Public words enter only as summands.

*Group proofs.* Tests (1), (2) and (4) of S2 are forms, and so are Tie and the truncations. So is test (5), since $\tau$ of a weight times a symbol of $\mathbb{B}$ is $\tau(\text{weight})$ times that symbol, and $\tau(\lambda u)=\sum_j\lambda_j\tau(\kappa_ju)$ for $u\in\mathbb{K}$ and $\lambda=\sum\lambda_j\kappa_j$ over a $\mathbb{B}$-basis. Its weights divide by the modulus at the opened point, which Derive has found nonzero (S1). In test (3), the entries of $c(r)$ join the weights. What remains of each symbol is Fw, an inverse round, a selector times a window of the input, or a product of two lanes or bytes, all of product depth at most 3.

*Approval proofs.* T1, T3 and T4 are forms, because each $\sigma^j$ is $`\mathbb{F}_2`$-linear. T2 and $\hat{h}=\hat{e}\hat{f}$ are sums of public words times products $`e_if_{i'}`$, and the zero brackets are forms. Each proof hashes its own copy of $rk$ into the root $cr$ of its columns, and seven constraints equate the two copies, which is $\varphi$.

*Tops.* A type of merge proof gives four item types, which lay out 0, 2, 4 or 8 steps of each climb. V takes the least that covers the root's depth. We count the steps past that depth among the calls of the tests. Each hashes the output before it with 0 for a sibling, which a public bit enforces, and public bits pick the level that is compared with the root. So these calls exist for every body, and no verdict depends on them. All tests are forms, the native values being public words, except $\hat{S}(\xi_4;v)=J'(\xi_5)$ or its counterpart with one slot. There the $Q_m$ are the gates of S2, of product depth at most 3.

(iii) Take the equations of (F1), as in (i), and the test's conditions. In a thin class the weights are constants of the record. So conditions (a) and (b) of S2 are forms of depth 0, and (c) applies the gates to such forms, at depth at most 4. The argument of (i) then gives (EQ). ∎

So (EQ), (Bind) and the depth come down to a mechanical check: that the tables of a type are these constraints, or an equivalent version of them, such as a regrouping or test (5) of S2 written with hints that its constraints fix, and that its public words read only what step 0 hashes. The prototype's types are tested on real bodies. On [762 full items](../../code/systems/logged-design/chain/seal/test_items.out), 216 of them false, the constraints hold exactly when Check and Tie pass. On [68 tops and 92 heads](../../code/systems/logged-design/chain/seal/test_tops.out) they hold, and 6,560 versions with a flipped bit of the body or the record are refused by the constraints and by the items' tests alike. So are 144 tops whose digests fit and which fail one test of Check, each by that test's constraint alone. At $K=64$, each of the [15,631 constraints](../../code/systems/logged-design/chain/seal/test_rows.out) of a group with its approval proof (15,545 in the second stage) is the only one to refuse some forged item. For heads and tops, the constraints fix every bit of In once the body is given. For full items, a program matches the bits of In that no constraint fixes against the bits of the unpacked body, siblings of absent groups included.

**Theorem S4.3 (the block proof).** Let all item types meet (EQ) and (Bind), and all levels meet Lemma 2 or 3 of the flat block proof. Give the rounds the errors of those lemmas, and also $d/q$ in steps 1 to 4 and in switches, $2/q$ in each sum round of the tower (added to the lemma's error at a fold), and $`((a^{*}-1)(1/\ell+2^{-64}))^t+1/q`$ at a level's points. Let $`\varepsilon_{\mathrm{s}}`$ be the largest of $2^{-b}$ times a round's error, and let $Q'$ count the queries to $G'$.

- (a) If V refuses lists that do not fit, (Se) holds. That is, for any $G$, the reader returns passing bodies and heads for all accepted block proofs, except with probability $`\varepsilon_{\mathrm{s}}\mathbb{E}Q'+2(T+1)^22^{-256}`$.
- (b) Lists that fit and pass have block proofs, except with probability $Q'2^{-369}$.
- (c) With idle sites and spare words 0, least nonces and honest messages, a block proof is a function of step 0's data, the bodies and $G'$.
- (d) The round-by-round property (RB), which Section 3 of [the quantum reductions](../quantum-proofs/quantum-ledger-reductions.md) asks of a block proof, holds, and its reading of a proof makes at most $2^{13}$ lookups per place. For this, the reading must give $\bot$ on lists that do not fit, and tags must hold places as in (Pl) of that section. A state's place is its number, a tree node's is its level, height and index, and a column's is its level, index and link in its chain. Records of groups and of approval proofs are two sorts.

*Proof.* (a) With probability below $4j2^{-256}$, the $j$-th query returns a digest that was returned before or that stands in a query so far, and $Q'\le T$. Call a run *clean* if this never happens. In a clean run, when a round is first queried, its records, messages and roots, and all the columns that will ever be opened under them, are in the log and unique. So define each query's bad set from the log before it, where by (Bind) the log fixes the weights. The grinding bits and challenges are fresh, so each query meets a bad challenge with probability at most $`\varepsilon_{\mathrm{s}}`$. We sum over the queries.

Outside the samples' bad set, at most one $\Theta$ is fixed before step 1. Every element of $\mathbb{K}$ is a word, so $\Theta$ names a table, and by (Gt) each of its sites holds a true call. The bad sets are the tower's and, if this table breaks a constraint, the zeros of the polynomials of Lemma S4.1 and of the switch. They are empty after a bad challenge, a missing column, or the failure of a test that V makes directly. Take an accepted proof in a clean run with no bad challenge. If the table broke a constraint, the defect would stay nonzero through step 4 and the switch, and the claim on $\Theta$ would be false, against *Descent*. The reader recovers the words, then the $w_c$, then In, and (EQ) gives the bodies.

(b) By (EQ) the honest table has defect 0. Honest messages keep it so by Lemma S4.1, and pass the tower by Theorem R. So only the search for a nonce can fail. A round's $2^{b+8}$ nonces are distinct queries, each of which draws the challenges anew and succeeds with probability at least $2^{-b}(1-2^{-50})$. All fail with probability below $2^{-369}$, since $e^{-256}=2^{-369.3}$. (c) The prover has no other choices.

(d) Define the bad sets as in (a), from the reading in place of the log. It finds at most one column at each place, so *Uniqueness* and *Descent* apply to what it finds. The counts and the entry fix sites, heights, lengths and order, so places do not depend on the data. Records, tables and programs share their places by sort, and a list that fits has at most $2^{13}$ objects of a sort. ∎

**Instance.** Our table of shapes has 105 entries, of one to three levels. [We compute](../../code/systems/logged-design/seal-shapes/certify.py) $`\varepsilon_{\mathrm{s}}=2^{-133}`$ on each, from the formulas for the rounds' errors. A stacked full item takes the calls of Check and Tie and four calls of hints, rounded up to a multiple of 64 sites: 1,792 at $K=256$ (1,856 in the first stage) and 2,240 at $K=512$. So the largest entry, with $2^{21}$ sites, holds 1,170 groups with approval proofs at $K=256$ (1,129 in the first stage), or 936 at $K=512$ (910 in the first stage, at 2,304 sites each). A longer bundle is spread over several lists. The reader decodes each level once, within the unique-decoding radius, so its time depends only on the entry. A full chain has at most $2^{31}$ block proofs, and [we estimate](../../code/systems/approval-count-bounds/honest_work.py) that reading them all takes $2^{67.4}$ field products, which count in $T$.

Block proofs are not unique, since the prover is free in the idle sites, spare words and nonces.

The twelve rounds at each site are checked by sumcheck and never committed. [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) attack Fiat–Shamir for proofs of this shape, with a circuit that computes the challenge hash. Our circuits are fixed and do not compute $G'$, but replacing $G'$ by a real hash is still a heuristic (Section 2 of the main page).

## S5. Oracles from one-block calls

Our oracles take long inputs and give long answers. How much of the ledger's bound survives if we idealize only a block cipher? The usual tool is indifferentiability, in which a simulator imitates the cipher from the oracles. The catch is time. The main page's reductions are *finders*, which rerun the attacker to find a collision of $H$, and its bounds divide their time by a *work factor*, the assumed cost of a collision. Every rerun now includes the simulator.

So we call BLAKE2b on one block at a time, and chain the calls in a way that is cheap to simulate. A rerun becomes at most four times as long, which costs up to two bits in the figures of S10.

**From the cipher to a call.** [Luykx, Mennink and Neves](https://eprint.iacr.org/2016/827) model BLAKE2b's block cipher $\Pi$ as *weakly ideal*, meaning random apart from one known symmetry. By their Theorem 1, the compression function is then indifferentiable from a random function $R$, within $\delta_1(q)=\binom{q}{2}(2^{-1024}+2^{-512})+q2^{-256}$ for $q$ queries. Their simulator $`\mathsf{S}_1`$ keeps one table of cipher calls, and answers each from at most one query to $R$ or by drawing a random value, an unused one on the inputs that the symmetry concerns. By their equation (11), an unkeyed hash of one 128-byte block is one compression, and in this section that is a *call*. The block is the cipher's key, and all calls start from one fixed state.

**Framing.** A call holds a header, a 40-byte *cell* and 80 bytes of data. The header is the oracle's letter $a$, the flags *first* and *last*, a length $r$, a zero byte and a 32-bit number.

Take an input of $r+80j$ bytes, with $1\le r\le 80$, or $r=0$ for the empty input. Call 0 has the input's role in the cell, and the first $r$ bytes, padded with zeros. Call $i>0$ has 0 in place of $r$, and the next 80 bytes. Its cell holds a *chaining value*, the first 40 bytes of the previous output. An inner call is numbered $i$. The last call is numbered by the block of the answer that it gives, so a long answer repeats only that call. Only calls of these shapes are *well formed*.

All the blocks of one answer count as one query, whose grinding bits are drawn when it is first touched. Grinding bits, link and challenges are disjoint bytes. The letters 1 to 3 name $G$, $G'$ and $G''$, and 4 serves the round queries of $G$. Block proofs do not use the framing. They make single calls whose first byte is 32 to 62, and these disjoint inputs form a separate oracle. So $G'$ has two independent parts: the single calls, which are the $G'$ of S4, and the letter 2, which serves $zid$. The links that $zid$ passes along are read from whole answers, and are not chaining values.

One call gives a round of a block proof its next state, its grinding bits and one element of $\mathbb{K}$. A round that needs more repeats the call, with the same state, message and nonce, under a block number in the tag, and these calls too count as the blocks of one answer.

Each use of an oracle is chained or single, never both. Honest parties never show, pass on or accept a chaining value.

**Lemma S5.1 (from a call to an oracle).** Let $R$ be a random function from 128 bytes to 40 or more, and let depths and block numbers be below $2^{32}$. The framing is indifferentiable from a random function $O(a,\text{role},\text{input},\text{block})$ within $\delta_2(q)=3(q+1)^22^{-320}$. Here $q$ counts the distinct calls of $R$, including those that queries to the construction induce. For each call, beyond its record of calls and answers, the simulator $`\mathsf{S}_2`$ takes at most two steps: a lookup of the cell, and then a store or one query to $O$.

*Proof.* $`\mathsf{S}_2`$ maps each letter and chaining value to the prefix of an input that it stands for. A new well-formed call is *rooted* if it is first, or if its cell is mapped and, for an inner call, its number is its depth. A rooted last call gets $O$'s answer. Any other call gets a uniform $z$, and if it is rooted and its chaining value is new, $`\mathsf{S}_2`$ maps that value to the longer prefix.

So a finished chain returns $O$'s answer unless a chaining value repeats or is guessed. Lemma B of [the flat design's oracles](../quantum-proofs/chained-blake2b-oracles.md) has the same framing and simulator, and its proof, which uses only 40 bytes of an inner call's output, bounds the advantage by $3(q+1)^22^{-320}$. ∎

An event is *decided in the run* if one execution shows whether it happened, with no extractor and no log of queries. The events of Theorem A are of this kind.

**Theorem S5.2 (transfer).** Let $\Pi$ be weakly ideal and independent of $H$, and let the adversary, a single program that keeps its state, call it in both directions. Suppose that no circuit, Check, Tie, KEM or signer calls $\Pi$, that seeds reach it only through $G$, that no other scheme uses our strings, and that honest parties call it only in single calls and whole chains, within the limits of Lemma S5.1. Let $T$ bound the total work of all parties, precomputation and readers included, and count every call of $\Pi$. Any other use of $\Pi$ on public data, such as mining by Equihash, counts among the adversary's calls. Then an event decided in the run has probability at most $`\delta_{\Pi}`$ plus its bound for ideal oracles at $T$ queries and time $sT$, where

```math
\delta_{\Pi}=\delta_1(T)+\delta_2(T)+2T^22^{-320}+T2^{-1023}+T^42^{-768}.
```

Here $s=4$, or $s=3$ if an entry of $`\mathsf{S}_1`$'s table with its two indexes counts as one unit. At $T=2^{124}$ the terms in $2^{-320}$ add up to $5\cdot 2^{-72}$, the first term is about $2^{-132}$ and the last two are below $2^{-270}$. So $`\delta_{\Pi}<2^{-69}`$ for $T\le 2^{124}$.

*Proof.* *Two hops.* The whole run, with its test for the event, is one distinguisher, with at most $T$ queries to the cipher and the compression function. Replace these by $`\mathsf{S}_1`$ and $R$, at a cost of $\delta_1(T)$. Single calls and framed calls have different first bytes, so $R$ splits into two independent functions. The part on single calls is already the block proofs' oracle, and the adversary's calls there are passed on to it. On the other part, an honest chain is a query to the construction of Lemma S5.1, since its chaining values stay unseen. Each call of $R$ comes from a call of $\Pi$ by someone, so $q\le T$, and replacing the framing by $O$ and $`\mathsf{S}_2`$ costs $\delta_2(T)$. Different letters are different inputs of $O$, so the oracles are independent. We now have the ideal game, against the adversary composed with $`\mathsf{S}_1`$ and $`\mathsf{S}_2`$. Distinct queries have distinct last calls, so there are at most $T$ of them.

*The program.* A finder runs this game itself, with a table for $O$. One call of the adversary can complete a long input, so the table must find an input in one step. We therefore draw the uniform $z$ of each prefix once, and name the prefix by its chaining value. An input of $O$ is then the name of a prefix and one block. An honest query walks down its chain and lays down the names that are missing, at one step for each call that the chain took in the real run. The adversary sees a name only when its own rooted call asks for it. This program acts as the ideal game does, until it stops in one of three cases.

- A new chaining value equals an earlier one or the cell of an earlier call, or the adversary puts an unseen one in a cell. Each pair of calls meets in this way with probability at most $4\cdot 2^{-320}$, which gives $2T^22^{-320}$.
- An inverse call is answered with the fixed state from which our calls start. The answer is uniform on more than $2^{1023}$ states.
- $`\mathsf{S}_1`$ draws a used value three times in a row. A draw is from at least $2^{256}$ values, of which at most $T$ are used.

*Time.* A call that $`\mathsf{S}_1`$ answers from $R$ costs four table accesses: its entry, stored in both directions, and the two steps of $`\mathsf{S}_2`$, or one query if it is a single call. A call answered by a draw costs at most three tries, each a store under one index if that is free, and a store under the other. All other work is as in the real run. So every run takes time at most $sT$. ∎

So we pay $`\delta_{\Pi}`$ once, before any other step of a proof, and everything else happens in the ideal game. The queries that the simulators pass to the oracles are queries of the main line. The readers find those to $G'$ in its log, Theorem M's rule (Pg) on programming counts them as sampled, and a programmed answer reaches the adversary as the end of its chain. A finder reruns the composed program with its tables, and a fork redraws a whole answer, of which no block had been shown. $T$ becomes $sT$ where it stands over a work factor or is the time of a game, and counts of queries stay as they are. This carries over Theorem A, and the parts of S6 and S7.1 to S7.4 that are proved in full. The sketch of Theorem B carries over with $`\delta_{\Pi}`$, a further $2T^22^{-320}$ at each hop, and $`\mathsf{S}_1`$ and $`\mathsf{S}_2`$ run over its simulator.

Statements about a log of the real calls do not carry over, nor does Theorem B's clause on the views before a halt. Indifferentiability alone gives neither knowledge soundness nor zero knowledge ([Chiesa and Orrù](https://eprint.iacr.org/2025/536), Section 2.3), and is guaranteed to compose only in single-stage games ([Ristenpart, Shacham and Shrimpton](https://eprint.iacr.org/2011/339)). A transfer for quantum queries, which would carry over the quantum bound of S9, is an open problem.

## Lean

[Lean](../../lean/systems/logged-ledger-theorems) checks much of S2 to S4, for uniform challenges and without running times.

**S2.** It checks Theorem S2.3 for four slots (`wide_node_sound`), and draws (N) for both merge proofs, given that a slot's equations imply Check of what it holds (`node_four`, `node_one`). Given (Al), and that a group's calls fit, it builds the tables of Lemma S2.4 on one shared layout for the five kinds of slot, at $j=31$ and $35$. Each table asks for Check and $\varphi$ and for nothing more, whatever weights it puts on symbols that are fixed to 0 (`lists_tabled`, `mixed_tabled`). At the sizes of S10 it checks the errors listed there, to within a bit in round 1 and to the decimal listed in the other rounds (`built_ok`, with `draw_covers` for the last round). [The random-modulus folder](../../lean/short-proofs/random-modulus-rows) checks edits 2, 3 and 5 of Lemma S2.1, given tables of the stated form: knowledge in `modulus_row_knowledge_b16`, and (Z1) on plain challenges in `plain_coins_sim` and `sim_exists`.

**S3.** It checks Lemma S3.1 (`bad_hash_rare`, `short_list`), and knowledge and completeness in Theorem S3.2, given that the tables compute $F$ and $P$ (`Lay.knows`, `Lay.complete`). For fixed challenges whose points $r_i$ have $8s$ distinct conjugates over $\mathbb{B}$ and that open $l$ columns, at points other than the cells', the view of an honest prover with true randomness is uniform over the set of views that pass the tests. These tests are linear equations and one product for each point $r_i$, and they read no witness (`Lay.hides`). The protocol's challenges all do, and `Plan.hides` proves the simulation for them.

**S4.** It checks that the stages of (Gt) compute a permutation of Keccak's form (`seal_gates`), the round errors of Lemma S4.1 given that weighing and regrouping are identities (`seal_steps`), and the levels of all 105 entries (`seal_entries`).

For Lemma S4.2 it defines the item types of heads, full items and tops, thin or stacked, each with its constraints and its map Rd. A head makes six name calls, or four in the type for $p=0$, and a top lays out from 0 to 8 steps of each climb. Lean's constraints hold exactly when the calls chain and the item's tests hold on them, at depth 3 when thin and 4 when stacked (`seal_shape`). Calls that meet the constraints give data that pass. A well-formed body that passes has such calls (for a top, if no root is deeper than its climbs), Rd returns it wherever the tests read, and heads have no product (`seal_heads`, `seal_lows` for $p=0$, `seal_full`, `seal_tops`). For full items and tops this starts from a hash-linear form of the verifier's last tests, which Lean derives for the merge and approval proofs, and for the group proof from (Al). A top runs on a table that asks for Check and nothing more, as those of S2 do.

Two steps from these types to ours are mechanical checks. A type may serve only some records, as ours for one $p$ and $g\bmod 8$ or one range of depths do. V refuses any other record under it, so its constraints have to imply the tests on those records alone. Lean's own constraints read the positions of a climb from the record. That the tables of our types satisfy this is the mechanical check of S4. Further, Lean's step 0 hashes whole records, which leaves (Bind) for the shorter data of our step 0.

Theorem S4.3(a) is then one statement about these types (`seal_reader`). After any program of at most $T$ calls, the log holds an accepted block proof with an item whose data, read by Rd from the committed table, fail their tests with probability at most $2^{-133}\mathbb{E}Q'+2(T+1)^22^{-256}$. Given the proof's messages and challenges, the columns under the first root name at most one table (`seal_one_table`), and its decoding is a function of the log, not a program.

Instances at these sizes meet the hypotheses on the proof types (`kit_works`, over the fields and tables that `full_low` constructs), and with idle parties those on block proofs (`read_met` in [the assumptions folder](../../lean/systems/logged-design-premises)). With merging, that block proof has the eight types of top at $j=31$, with the prototype's $1901+8c$ and $953+6c$ calls for $c=0,2,4,8$ steps. It accepts a top under the one-slot type with no climb, whose roots have depth 0, and a head under a type with four names. Since the ports there have four words and no $y^1$, that head has 10 calls; with six words a head has the prototype's 11 or 13 (`head_calls`). The instances' group relation has one bit, and their circuit for approval proofs has the size of ours but is not AES.

Lemma S2.2 as stated here and S5 have paper proofs.
