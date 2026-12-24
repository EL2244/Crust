# The ledger rules of the prime design

What exactly must a ledger check if it is to keep the layout of [Tachyon](../../01-tachyon.md), Zcash's proposed next protocol, with hashes in place of curves? Our [prime design](prime-design.md) moves a payment's sums and signatures inside a hash-based recursive proof. This page gives its ledger rules, each under a label that proofs can cite. The rules for [signing devices](prime-device-spec.md) and for [transparent coins](prime-transparent-spec.md), the public ones, have pages of their own.

One idea organizes the rules. The shielded part of a transaction, its *bundle*, consists of *actions*, each of which spends or creates a *note*, a hidden coin. A bundle with one spend and one output makes six claims: the spend is valid, the output is valid, the values balance, and the spend, the output and a cap on the fee were each approved. A validator hashes each claim from public data, and then hashes the six results to one *bundle word*. The prover must reach the same word by a fixed set of *steps*, and a step adds a claim's hash only after testing a witness for it.

So a proof's statement is short. It is the digest of a list of bundle words, together with an *anchor*, a digest of the chain so far. A proof with the values that it covers is a *stamp*, and anyone can merge stamps or drop bundles from them.

Double spends are caught in two ways. Each action publishes two values, its *tachygrams*. For a spend they are *nullifiers*, which mark the note as spent and change with every *epoch* of 4,096 blocks. Validators look for repeats only in the current epoch and the one before, the *window*. They sort each closed epoch into a Merkle tree, and a spender proves that the note's earlier nullifiers are absent from those trees.

Most of the rules are also modeled in Lean, in whole or in part, with a simplified txid and transparent pool. There we prove that the shielded pool creates no value and no note is spent twice, given the witnesses of accepted proofs and coins whose ids never recur (Section 10). Section 5 proves one more thing, on paper: a list of shortcuts for circuits yields no acceptable stamp beyond those of the plain steps. Both results assume that the hash shows no collision and no output of zero. The rules stop short of a byte-level standard. They leave open the framing of hash inputs, the layout of a transaction outside its bundle, and the clock for time locks.

## 1. Words and hashes

- **W1.** A *word* is 32 bytes. Unless a rule says otherwise, integers are unsigned and have 64 bits. The net value $\mathsf{vBal}$ that a bundle takes out of the shielded pool, apart from its fee, is signed. The running sum $\mathsf{net}$ of Section 4 is taken modulo $2^{72}$.
- **W2.** $`H_{\mathsf{tag}}`$ is one hash function, with a tag for each use. Each tag has one arity, and lists carry their lengths. We do not fix how a call is framed in bytes, here or for the tags of devices and options.
- **W2a.** The tags are those on this page, those of the PRFs, and those reserved for two options, mints (T5) and a simulation trapdoor (N9). No step uses any other.
- **W3.** We assume that nobody finds an output of 0, or a collision within or across the tags and the hash $\mathsf{B2}$ below. We also assume that $H$ is a PRF when keyed by a secret word, in whichever argument the word stands and jointly over the tags that read it.
- **W4.** $\mathsf{B2}$ is BLAKE2b with 32-byte outputs, so a transaction's id (*txid*), a coin's id and the sighash are words. The largest value is a constant $`\mathsf{MAX}<2^{51}`$, in base units. Heights have 32 bits and an epoch has $E=4096$ blocks, so the largest epoch is $\mathsf{ELAST}=\lfloor(2^{32}-1)/E\rfloor=2^{20}-1$.
- **W4a.** Each use of $\mathsf{B2}$ is tagged, and hashes the kinds and lengths of its inputs.
- **W5.** The *sighash* $m$ is the digest of a transaction that signatures cover. It hashes the *branch* (the set of consensus rules in force), the kind, amount and owner of each transparent input, and the bundle's *effecting data*. These are $\mathsf{vBal}$, the memo, and the words $\mathsf{rk}$ and $\mathsf{fcw}$ of K7 and K8. It also hashes the txid (K5), and so fixes it.

## 2. Keys and notes

With curves, a spend shows a rerandomized key $\mathsf{rk}$ and a signature under it. Here $\mathsf{rk}$ is a hash that commits to the action and to whoever must approve it, and the signature stays inside the proof. An untrusted computer, the *host*, lays out the payment as a *plan* and does the proving. A *device* holds the seed, shows the plan on its screen, and signs on the user's *approval*.

- **K1.** An account is the word $`\mathsf{avk}=H_{\mathsf{pol}}(\mathsf{alg},t,\mathsf{kr},\mathsf{hv})`$. It fixes a signature scheme $\mathsf{alg}$ and the number $t$ of keys that must sign, with $1\le t\le 16$. The keys occupy *seats*, the leaves of an $`H_{\mathsf{kn}}`$ tree of depth 4 with root $\mathsf{kr}$. A leaf is 0 or $`H_{\mathsf{kl}}(\mathsf{key},\mathsf{uw})`$, where $\mathsf{key}$ is a digest and the *upgrade word* $\mathsf{uw}$ is reserved for a later change of signature scheme. Last, $`\mathsf{hv}=H_{\mathsf{hv}}(\mathsf{vr})`$ for the account's secret *viewing root* $\mathsf{vr}$.
- **K2.** An address takes $`(\beta,\mathsf{nk})=\mathsf{PRF}_{\mathsf{vr}}(\mathsf{index})`$, and has keys $`\mathsf{ak}=H_{\mathsf{ak}}(\mathsf{avk},\beta)`$ and $`\mathsf{pk}=H_{\mathsf{pk}}(\mathsf{ak},\mathsf{nk})`$. The device rules fix how $\mathsf{vr}$, $\beta$ and $\mathsf{nk}$ arise. A shared account's $\mathsf{vr}$ comes from data of which each member keeps a copy.
- **K3.** Of the steps in Section 4, only AuthSign opens $\mathsf{avk}$, and none opens $\mathsf{hv}$.
- **K4.** A note has an owner $\mathsf{pk}$, a value $v$, randomness $\mathsf{rcm}$ and a word $\psi$. The output that creates it publishes the commitment $`\mathsf{cm}=H_{\mathsf{cm}}(\mathsf{rcm},\mathsf{pk},v,\psi)`$ and the word $`\mathsf{pad}=H_{\mathsf{pad}}(\mathsf{rcm},\mathsf{pk},v,\mathsf{rk})`$.
- **K5 (the txid rule).** A new note's $\psi$ is $\mathsf{tx}$, the txid of the transaction that creates it. This is how notes are made unique (P2). The txid hashes the transaction's format number, network, branch, lock and expiry, the id of every transparent input, the transparent outputs, and a commitment to the effecting data (Section 7). It hashes no new $\mathsf{cm}$, $\mathsf{pad}$ or $\psi$, so the rule is not circular. The sighash $m$ fixes $\mathsf{tx}$.
- **K6.** A note's nullifier for epoch $e$ is $`\mathsf{nf}_e=H_{\mathsf{nf}}(\mathsf{mk},e)`$, where $`\mathsf{mk}=H_{\mathsf{mk}}(\mathsf{rcm},\mathsf{nk},\mathsf{cm})`$.
- **K7.** An action shows $`\mathsf{rk}=H_{\mathsf{rk}}(\alpha,\mathsf{au})`$. For a spend, $`\alpha=H_{\mathsf{sp}}(\theta,\mathsf{cm})`$ with a blinding word $\theta$, and the approver $\mathsf{au}$ is the note's $\mathsf{ak}$. For an output, $`\alpha=H_{\mathsf{ou}}(\theta,\mathsf{rcm},\mathsf{pk},v)`$ and $\mathsf{au}$ is any word $`H_{\mathsf{ak}}(\mathsf{avk},\beta)`$ of the approving account.
- **K8.** Each bundle has a *fee note* of value $w$, which pays the fee and returns the rest to $\mathsf{pk}$ as *fee change*. It may hold the payment's change too. The *fee-cap word* $`\mathsf{fcw}=H_{\mathsf{fcw}}(H_{\mathsf{fm}}(w,\mathsf{feemax},\mathsf{emax},H_{\mathsf{fb}}(\mathsf{pk},\mathsf{rcm})),\mathsf{au})`$ commits to this note, to a cap $\mathsf{feemax}$ on the fee, and to a *last epoch* $\mathsf{emax}$ for the anchor.

The hash of a claim is called a *root*. Below, $e$ is the epoch of the stamp's anchor.

- **K9.** An action has the root $`d=H_{\mathsf{dg}}(\mathsf{rk},\mathsf{tx},\mathsf{tg},\mathsf{tg}')`$. Its pair of tachygrams $(\mathsf{tg},\mathsf{tg}')$ is $`(\mathsf{nf}_e,\mathsf{nf}_{e+1})`$ for a spend and $(\mathsf{cm},\mathsf{pad})$ for an output. Provers may hash a pair in either order, and it parses in either order. Validators hash it in ascending byte order.
- **K10.** The balance and the fee have the root $`f=H_{\mathsf{fee}}(\mathsf{fcw},\mathsf{fee},\mathsf{cm}_{\mathsf{chg}},\mathsf{vBal},e,\mathsf{tx})`$, where $`\mathsf{cm}_{\mathsf{chg}}=H_{\mathsf{cm}}(H_{\mathsf{cg}}(\mathsf{rcm},e),\mathsf{pk},w-\mathsf{fee},\mathsf{tx})`$ commits to the fee change.
- **K11.** The *approval roots* are $`H_{\mathsf{au}}(\mathsf{rk},m)`$ for each action, and $`H_{\mathsf{af}}(\mathsf{fcw},m)`$.
- **K12.** The bundle word is $`H_{\mathsf{wd}}(A)`$, where $A=L(\mathsf{act};\text{roots})$ is the digest (A2) of the bundle's $d$, $f$ and approval roots.
- **K13.** An account signs $`M=H_{\mathsf{msg}}(m,c,\mathsf{avk})`$, where $c$ ends a chain of the words that it approves: $`c_0=H_{\mathsf{c0}}()`$ and $`c_i=H_{\mathsf{c}}(c_{i-1},\mathsf{kind}_i,l_i)`$. Each *link* $l_i$ is an $\mathsf{rk}$ or an $\mathsf{fcw}$, as $`\mathsf{kind}_i`$ says.

$M$ depends on no anchor, pair or fee. So one approval serves every *version* of a transaction, that is, every proved instance with its own anchor and fee, within the cap, the last epoch and the expiry.

## 3. Lists, anchors and epoch trees

In place of a commitment to a set we use the Merkle hash of a list, which we call its *name*.

- **A1.** A name is $`H_{\mathsf{list}}(\mathsf{kind},\mathsf{depth},\mathsf{root})`$. The kind is $\mathsf{tg}$ for tachygrams, $\mathsf{act}$ for roots or $\mathsf{wd}$ for bundle words. The word $\mathsf{root}$ tops a full $`H_{\mathsf{nd}}`$ tree of depth at most 9, whose leaves are $`H_{\mathsf{ch}}`$ hashes of *chunks* of 16 words. The *members* of a name $A$, written $`\mathsf{mem}\,A`$, are the multiset of nonzero words in its list.
- **A2.** The *canonical* name $L(\mathsf{kind};\text{words})$ lists the words in strictly ascending byte order, then zeros, at the least depth that fits. It refuses zeros and repeats among the words. The canonical name of no words, of whichever kind is needed, is $\mathsf{eps}$.
- **A3.** A name is opened *whole* if every preimage under it is in the witness. A word $x\ne 0$ is in it *by path* if the witness has the preimages down the full depth to $x$.
- **A4.** A proof's statement, its *header*, is hashed with its type by $`H_{\mathsf{hd}}`$. The chain $s(e;x_1,\dots,x_k)$ is $s_k$, where $`s_0=H_{\mathsf{s0}}(e)`$ and $`s_i=H_{\mathsf{sq}}(s_{i-1},x_i)`$.

The anchor is a running hash. It starts epoch $e$ as $\mathsf{entry}(e)$, and advances after each stamp, after each block with stamps, and when the epoch closes.

- **A5.** A stamp in a block of epoch $e$ advances the anchor $a$ to $`H_{\mathsf{st}}(a,e,\mathsf{cT})`$. Here $\mathsf{cT}=L(\mathsf{tg};\text{tachygrams})$ names the stamp's tachygrams, and travels with it (X1).
- **A6.** After a block with stamps, the anchor becomes $`b=H_{\mathsf{zb}}(T)`$, where $T$ tops an $`H_{\mathsf{ys}}`$ tree of depth 20. Its leaves are the epoch's anchors so far, in chain order: the entry, the anchor after each stamp, and each earlier $b$. An empty subtree is $`H_{\mathsf{em}}()`$.
- **A7.** The *epoch tree* $\mathsf{File}(e)$ holds the tachygrams of the blocks of epoch $e$, sorted as little-endian integers, with 0 before them and the all-ones word after. Its leaves are $`H_{\mathsf{yl}}(g,g')`$ for neighbors $g$ and $g'$, its nodes are $`H_{\mathsf{yf}}`$, and an empty subtree is $`H_{\mathsf{em}}()`$. It has the least depth that fits, and no other shape is allowed.
- **A8.** Let $\mathsf{final}(e)$ be the epoch's last $b$, or $\mathsf{entry}(e)$ if it has none. Then $`\mathsf{shut}(e)=H_{\mathsf{ez}}(\mathsf{final}(e),e,\mathsf{File}(e),\mathsf{entry}(e))`$ and $`\mathsf{entry}(e+1)=H_{\mathsf{ep}}(\mathsf{shut}(e),e+1)`$. The anchor at genesis is $`\mathsf{entry}(0)=H_{\mathsf{ep}}(0,0)`$.

If an epoch published 17, 42 and 85, then the leaf $(42,85)$ shows that 50 is absent, and also that 42 is present. So one kind of tree proves both that an old note exists and that it is unspent.

- **A9.** A *gap* is a witness that holds an epoch $`e<\mathsf{ELAST}`$, words $\mathsf{fin}$ and $\mathsf{lo}$, and a leaf $(g,g')$ with a path of at most 64 nodes to a word $\mathsf{root}$. The test $\mathsf{Abs}(x)$ is $`g<x<g'`$, in the order of A7, and the test $\mathsf{Mem}(x)$ is $x=g\ne 0$. Both give $(e,\mathsf{lo},\mathsf{hi})$, where $`\mathsf{hi}=H_{\mathsf{ep}}(H_{\mathsf{ez}}(\mathsf{fin},e,\mathsf{root},\mathsf{lo}),e+1)`$.

A prover can make up any tree for a gap, and it is $\mathsf{hi}$ that ties the gap to the chain. If $\mathsf{hi}$ is the real $\mathsf{entry}(e+1)$ then, barring collisions, $\mathsf{root}=\mathsf{File}(e)$ and $\mathsf{lo}=\mathsf{entry}(e)$.

## 4. Steps

A step takes a witness and up to two earlier *objects*, its children, and outputs a new one. An object is a typed header. Once its anchor is tied to the chain, it has the following meaning.

| Object | Meaning |
|-|-|
| $\mathsf{Seg}(\mathsf{as},\mathsf{es},\mathsf{en},\mathsf{an},s)$ | The words chained in $s$ are absent, one from each of the epochs $\mathsf{es}$ to $\mathsf{en}-1$, which run from anchor $\mathsf{as}$ to $\mathsf{an}$ |
| $\mathsf{Range}(\mathsf{root})$ | A Merkle tree of Segs |
| $\mathsf{Secret}(\mathsf{cm},\mathsf{pk},v,\mathsf{mk})$ | An opened note |
| $\mathsf{Clear}(\mathsf{cm},\mathsf{as},\mathsf{es},\mathsf{en},\mathsf{an})$ | A Seg whose words are the nullifiers of $\mathsf{cm}$ |
| $\mathsf{Live}(\mathsf{cm},e,a)$ | At anchor $a$ the note is published, and it was unspent before epoch $e$ |
| $\mathsf{SpH}$, $\mathsf{OuH}$ | One spend, one output |
| $\mathsf{Act}(a,\mathsf{net},A)$ | A set of actions, with their net value and their roots |
| $\mathsf{Bun}(a,\mathsf{last},A)$ | A balanced bundle that is collecting approval roots |
| $\mathsf{Auths}(s,o,A)$ | An account's approval, checked as far as the state $s$ says |
| $\mathsf{Stamp}(a,Y)$ | A list of bundle words |

Take the bundle with one spend and one output. Say that the note was published in epoch 5, and is spent at an anchor of epoch 7. NoteStart opens it. ClearOpen and Bind show that $`\mathsf{nf}_5`$ is absent from the tree of epoch 5, and OldLiveOpen finds $\mathsf{cm}$ in that tree. LiveExtend adds a second Clear, for epoch 6, and Lift moves the result to a recent anchor. SpendAttach then computes $`\mathsf{nf}_7`$ and $`\mathsf{nf}_8`$. The stamp can be mined only in epoch 7 or 8 (C3), and either way the window covers every block that the proof does not.

SpendRoot and OutputRoot each make an Act with one root, and ActSum adds the two. FeeJoin checks the balance and adds $f$. AuthSign checks the signature, AuthWalk turns it into three approval roots, and AuthJoin adds them. Finally Close hashes the six roots to the bundle word.

- **S0.** A step has exactly the children shown, in that order, and their fields are named as above. Subscripts $L$ and $R$ mark the left and right child, and a lone child is the left. Besides its own conditions, a step makes the following checks and no others.
  - Every epoch in a child, the witness or the output is at most $\mathsf{ELAST}$. Values, $\mathsf{place}+1$ and $\mathsf{left}$ have 64 bits, $`\mathsf{alg}<256`$, and bits are 0 or 1. Equations on $\mathsf{net}$ hold modulo $2^{72}$.
  - Words that Section 2 defines are computed by its formulas, from the witness and the children's headers.
  - Both nullifiers are nonzero in S12 and S13, $\mathsf{cm}$ and $\mathsf{pad}$ in OutputRoot, and $`\mathsf{cm}_{\mathsf{chg}}`$ in S16 and S17.
  - The name $A$ has kind $\mathsf{act}$, $Y$ and $D$ have kind $\mathsf{wd}$, and $\mathsf{cT}$ has kind $\mathsf{tg}$. In an equation on members, every list is opened whole, and a root of 0 fails.
- **S0a.** No step opens a bundle word, gives a Stamp another type or tests the order of a list. Anyone may run FeeStart and Close. An Act, Bun or Stamp carries no $\mathsf{cT}$. LiveOpen ties a note to its epoch by the $e$ under $`H_{\mathsf{st}}`$, and OldLiveOpen by the triple that its gap gives.
- **S0b.** No step indexes history, since validators do that (A6–A8). The design's [builder variant](prime-consensus-rules.md) has such steps and objects.

The first steps prove a note's history. S1–S5 need no secret, so a *sync service* that holds no keys can run them for a wallet. Witnesses are in parentheses, apart from gaps, paths and the openings of lists.

| Rule | Step | Children | Conditions | Output |
|-|-|-|-|-|
| S1 | ClearOpen $(x)$ | | $\mathsf{Abs}(x)$ | $\mathsf{Seg}(\mathsf{lo},e,e+1,\mathsf{hi},s(e;x))$ |
| S2 | ClearExtend $(x)$ | Seg | $\mathsf{Abs}(x)$, $\mathsf{an}=\mathsf{lo}$, $\mathsf{en}=e$ | $`\mathsf{Seg}(\mathsf{as},\mathsf{es},\mathsf{en}+1,\mathsf{hi},H_{\mathsf{sq}}(s,x))`$ |
| S3 | ClearJoin (a list $\ell$) | Seg, Seg | $`\mathsf{an}_L=\mathsf{as}_R`$, $`\mathsf{en}_L=\mathsf{es}_R`$; $\ell$ has $`\mathsf{en}_R-\mathsf{es}_R`$ words; $`s_R=s(\mathsf{es}_R;\ell)`$ | $`\mathsf{Seg}(\mathsf{as}_L,\mathsf{es}_L,\mathsf{en}_R,\mathsf{an}_R,s')`$, where $s'$ is $s_L$ extended by $\ell$ |
| S4 | RangeStart | Seg | | $`\mathsf{Range}(H_{\mathsf{rl}}(\text{type},\text{all fields}))`$ |
| S4 | RangeJoin | Range, Range | | $`\mathsf{Range}(H_{\mathsf{rn}}(\mathsf{root}_L,\mathsf{root}_R))`$ |
| S4 | RangeEmpty | | | $\mathsf{Range}(0)$ |
| S5 | RangeSub $(l,r,\text{a bit})$ | Range | $`\mathsf{root}=H_{\mathsf{rn}}(l,r)`$ | $\mathsf{Range}(l)$ or $\mathsf{Range}(r)$, by the bit |
| S5 | RangeOpen (a Seg) | Range | At most 40 $`H_{\mathsf{rn}}`$ nodes lead from the Seg's $`H_{\mathsf{rl}}`$ word to $\mathsf{root}$ | That Seg |
| S6 | NoteStart $(v,\psi,\mathsf{rcm},\mathsf{ak},\mathsf{nk})$ | | $v\le\mathsf{MAX}$ | $\mathsf{Secret}(\mathsf{cm},\mathsf{pk},v,\mathsf{mk})$ |
| S7 | Bind | Seg, Secret | $`s=s(\mathsf{es};\mathsf{nf}_{\mathsf{es}},\dots,\mathsf{nf}_{\mathsf{en}-1})`$, the list being empty if $\mathsf{en}\le\mathsf{es}$ | $\mathsf{Clear}(\mathsf{cm},\mathsf{as},\mathsf{es},\mathsf{en},\mathsf{an})$ |
| S8 | LiveOpen $(a',e,\mathsf{cT})$ | Secret | $\mathsf{cm}$ is in $\mathsf{cT}$ by path | $`\mathsf{Live}(\mathsf{cm},e,H_{\mathsf{st}}(a',e,\mathsf{cT}))`$ |
| S9 | OldLiveOpen | Clear | $\mathsf{Mem}(\mathsf{cm})$ gives $(\mathsf{es},\mathsf{as},\mathsf{an})$; $\mathsf{en}=\mathsf{es}+1$ | $\mathsf{Live}(\mathsf{cm},\mathsf{en},\mathsf{an})$ |
| S10 | LiveExtend | Live, Clear | Equal $\mathsf{cm}$; $\mathsf{es}=e$, $\mathsf{as}=a$ | $\mathsf{Live}(\mathsf{cm},\mathsf{en},\mathsf{an})$ |
| S10 | LiveCross | Live, Clear | Equal $\mathsf{cm}$; $\mathsf{es}=e$, $\mathsf{en}=\mathsf{es}+1$, $`\mathsf{an}=H_{\mathsf{ep}}(a,\mathsf{en})`$ | $\mathsf{Live}(\mathsf{cm},\mathsf{en},\mathsf{an})$ |
| S11 | Lift | Live, Act, Bun or Stamp | $`a\ne H_{\mathsf{em}}()`$ lies exactly 20 $`H_{\mathsf{ys}}`$ nodes under some $T$, and $`a'=H_{\mathsf{zb}}(T)`$; or, in the *Shut* form, $`a'=H_{\mathsf{ez}}(a,\cdot,\cdot,\cdot)`$ with any epoch and words | The same object, at anchor $a'$ |

A note from the current epoch is in no epoch tree yet, so LiveOpen finds it in its stamp's list. Later, a Lift to $\mathsf{final}(e)$, a second Lift in the Shut form, and LiveCross carry that object over the end of the epoch.

The next steps make the roots $d$ and $f$, and add up the values.

| Rule | Step | Children | Conditions | Output |
|-|-|-|-|-|
| S12 | SpendAttach | Live, Secret | Equal $\mathsf{cm}$; $v\le\mathsf{MAX}$, $`e<\mathsf{ELAST}`$ | $`\mathsf{SpH}(\mathsf{cm},\mathsf{nf}_e,\mathsf{nf}_{e+1},a,\mathsf{pk},v)`$ |
| S13 | SpendRoot $(\theta,\mathsf{ak},\mathsf{nk},\mathsf{tx})$ | SpH | $`\mathsf{pk}=H_{\mathsf{pk}}(\mathsf{ak},\mathsf{nk})`$ | $\mathsf{Act}(a,+v,L(\mathsf{act};d))$ |
| S14 | OutputAttach $(\mathsf{rcm},\mathsf{pk},v)$ | | $v\le\mathsf{MAX}$ | $\mathsf{OuH}(\mathsf{rcm},\mathsf{pk},v)$ |
| S14 | OutputRoot $(\theta,\mathsf{au},a,\mathsf{tx})$ | OuH | $\psi=\mathsf{tx}$ | $\mathsf{Act}(a,-v,L(\mathsf{act};d))$ |
| S15 | ActSum $(A)$ | Act, Act | Equal $a$; $`\mathsf{mem}\,A=\mathsf{mem}\,A_L+\mathsf{mem}\,A_R`$ | $`\mathsf{Act}(a,\mathsf{net}_L+\mathsf{net}_R,A)`$ |
| S16 | FeeJoin $(\mathsf{pk},\mathsf{rcm},w,\mathsf{feemax},\mathsf{emax},\mathsf{au},\mathsf{fee},\mathsf{vBal},e,\mathsf{tx},A)$ | Act | $e\le\mathsf{emax}\le\mathsf{ELAST}$; $\mathsf{fee}\le\mathsf{feemax}\le w\le\mathsf{MAX}$; $\vert\mathsf{vBal}\vert\le\mathsf{MAX}$; $\mathsf{net}=\mathsf{vBal}+w$; $`\mathsf{mem}\,A=\mathsf{mem}\,A_L+\lbrace f\rbrace`$ | $\mathsf{Bun}(a,0,A)$ |
| S17 | FeeStart $(\mathsf{pk},\mathsf{rcm},\mathsf{emax},\mathsf{au},a,e,\mathsf{tx})$, for a bundle with no action | | $w=\mathsf{feemax}=\mathsf{fee}=\mathsf{vBal}=0$; $e\le\mathsf{emax}\le\mathsf{ELAST}$ | $\mathsf{Bun}(a,0,L(\mathsf{act};f))$ |

The witness $\mathsf{tx}$ is free wherever it appears, as is $e$ in S16 and S17. That is safe because the roots hash them. The validator computes the same roots from the real txid and epoch, so a wrong value leads to a different bundle word.

Three steps turn $t$ signatures into approval roots.

- **S18 (AuthSign).** The witness is $(\mathsf{alg},t,\mathsf{kr},\mathsf{hv},m,c,\mathsf{key},\mathsf{uw})$ with a path and a signature, and a child Auths is optional. With no child, $\mathsf{place}=-1$, $\mathsf{left}=t$, $A=\mathsf{eps}$ and $`o=H_{\mathsf{on}}(\mathsf{avk},m)`$. A child must have $`s=H_{\mathsf{as}}(\mathsf{avk},m,c,\mathsf{place},\mathsf{left})`$, which records the last seat that signed and the number of signatures still needed. The step tests that $\mathsf{left}\ge 1$ and $t\le 16$, and that the key's leaf lies four nodes under $\mathsf{kr}$, at a seat $\mathsf{place}'$ with $`\mathsf{place}<\mathsf{place}'\le 15`$. It verifies the signature on $M$ under $\mathsf{alg}$ and $\mathsf{key}$, and fails if the scheme is not admitted. The output is $`\mathsf{Auths}(H_{\mathsf{as}}(\mathsf{avk},m,c,\mathsf{place}',\mathsf{left}-1),o,A)`$.
- **S19 (AuthWalk).** The child is an Auths that has all its signatures, so that $`s=H_{\mathsf{as}}(\mathsf{avk},m,c_i,\cdot,0)`$, or one from an earlier walk, with $`s=H_{\mathsf{aw}}(\mathsf{avk},m,c_i)`$. The step unwinds one or more links, from $c_i$ down to $c_j$. Each must open as $`H_{\mathsf{rk}}(\cdot,\mathsf{au})`$ or $`H_{\mathsf{fcw}}(\cdot,\mathsf{au})`$, by its kind, with $`\mathsf{au}=H_{\mathsf{ak}}(\mathsf{avk},\beta)`$ for some $\beta$. For the new name $A$, it tests that $`\mathsf{mem}\,A`$ is $`\mathsf{mem}\,A_L`$ plus the approval roots of these links. The output is $\mathsf{Auths}(s',o,A)$, where $s'=0$ if $c_j=c_0$, and otherwise $`s'=H_{\mathsf{aw}}(\mathsf{avk},m,c_j)`$.
- **S20 (AuthJoin).** The children are a Bun, and an Auths with $s=0$ and $o>\mathsf{last}$, compared as whole words in little-endian order. The output is $\mathsf{Bun}(a,o,A)$, where $`\mathsf{mem}\,A=\mathsf{mem}\,A_L+\mathsf{mem}\,A_R`$. Since $o$ must rise, an account can join a bundle only once for each $m$.

The last steps close a bundle and regroup stamps.

| Rule | Step | Children | Conditions | Output |
|-|-|-|-|-|
| S21 | Close | Bun | | $`\mathsf{Stamp}(a,L(\mathsf{wd};H_{\mathsf{wd}}(A)))`$ |
| S22 | Gather $(Y,D)$ | One or two Stamps | Equal $a$; $`\mathsf{mem}\,Y+\mathsf{mem}\,D=\mathsf{mem}\,Y_L+\mathsf{mem}\,Y_R`$, with $Y_R=\mathsf{eps}$ if there is one child | $\mathsf{Stamp}(a,Y)$ |
| S23 | Keep $(x)$ | Stamp | $x$ is in $Y$ by path | $\mathsf{Stamp}(a,L(\mathsf{wd};x))$ |
| S24 | Id | Stamp, Bun, Act, Auths or Range | | The same object |

Close needs no condition: a bundle that lacks an approval root closes to a word that no validator will compute. Gather both merges and *cuts*, since the list $D$ of dropped words is free.

## 5. Circuits and releases

In one *recursive step*, a circuit verifies its children's proofs and carries out one or more of the steps above. To *release* an object is to hand it to strangers, so its proof is first *masked*, or randomized to hide its witness.

- **N1.** A *derivation* is any finite directed acyclic graph of steps, so an object may serve many parents. Provers check their children.
- **N2.** Equations on members are tested exactly, by switching networks and with no challenge. Both sides are lists, whose lengths the circuits cap. Each switch is tested to be a bit, and zeros are tested as whole words.
- **N3.** One such test may cover several steps whose lists have the same kind and form a tree. Outside Gather it drops no words.
- **N4.** A list may also grow by Graft (below), which fills an empty subtree. The step fixes the kind, and ties the depth in the new name to the filled tree.
- **N5.** A circuit may fuse steps, using private types of its own. C5, the wrap, Id and RangeStart refuse any private type.
- **N6.** Three operations keep an object's type: masking, an *import* between *shapes* (sizes of circuit), and the *wrap*, which turns a mergeable proof into a *block proof* for the chain. That is never a child.
- **N7.** Every Stamp, Bun, Act or Auths that leaves a party, and every input to the wrap, ends in a fresh masked recursive step of one circuit, Rel. Rel has one child, so merges come before it, as do cuts that keep more than one word.
- **N7a.** Rel can close a Bun, either directly or after AuthSign (with $t=1$), AuthWalk and AuthJoin. It can prove a payment's actions and fee, and then sign and close in that way, on no child, an Act, a Live, or an Auths that lacks only its last signer. It can run Keep, without testing that the list is ordered or canonical. And it can lift or pass a Stamp, Bun or Act, pass an Auths or Range, or mask a Seg.
- **N8.** A Seg or Range leaves a party masked, by any circuit of the small shape (that of `p` in N12). All shapes share one table of constraint matrices.
- **N9.** By default there is no [simulation trapdoor](../../08-zero-knowledge.md). In this technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010), an extra step accepts any statement given a preimage of a public constant. With an honestly chosen constant nobody would generate a secret, but whoever found a preimage, or planted one when picking the constant, could forge proofs. It is the design's option 2, and only the first proof key (N10) can include it. Every proof key retains Keep or Close under a masked last step. That is where the simulator of [our privacy proof](../zero-knowledge/ideal-real-privacy-lifting.md) uses a hash collision, which it finds by brute force, in place of a witness (P6).
- **N10.** A *proof key* is the digest of the circuits and their options. It does not hash the branch, so branches may share one.
- **N11.** A new proof key voids the objects that parties hold. Proofs under earlier keys are never imported.
- **N12.** There are 13 circuits. `p` runs steps of up to two children, `sg` checks a signature, `sync` reads epoch trees, `wk` makes long walks, `ga` adds long lists, and `wr` and `wc` gather many stamps. `im`, `imp` and `dn` import, `wrap` wraps, and `null` stands for an absent child. `r` is Rel, which proves a small payment in one recursive step, with one signature and up to four actions of either kind (Appendix F of [the design](prime-design.md) gives the conditions).

[Our prover](../../code/systems/prime-measured-costs/README.md) implements these circuits, using [the design's default signature](../signing/recursive-hash-signer.md) and the Shut form of Lift for Live only. Its costs are reported on [a separate page](prime-measured-costs.md).

### Fused steps

Taken one at a time, the steps do needless hashing. In our example, SpendRoot, OutputRoot, ActSum and FeeJoin name four lists: $(d)$, $(d')$, $(d,d')$ and $(d,d',f)$. If all four run inside one proof, nobody ever sees the first three. So a circuit carries the roots along unhashed, and names the list once at the end. It can also add to a long list without opening it, by filling an empty subtree. We want to know that these shortcuts let no new stamp past a validator, so that proofs about the ledger need consider only S1–S24.

Call S1–S24 the *basic steps*, and their output types the *basic types*. A *loose* object $X\langle P\rangle$ is an Act, Bun, Auths or Stamp whose name is replaced by a finite list $P$ of *parts*, each a word or a name. Its kind is $\mathsf{wd}$ for a Stamp, and otherwise $\mathsf{act}$. Loose objects are private in the sense of N5: they live inside one proof, and no basic step takes one.

To name a list cheaply we need a Merkle root for its parts. Let $\mathsf{void}(k)$ be the root of the depth-$`k`$ tree of zero chunks. A *depth-$`k`$ root* for a list of words is the root over $2^k$ witnessed chunks whose nonzero words are those words, in any order. For a single name $`H_{\mathsf{list}}(\mathsf{kind},j,r_0)`$, it is the root of the same tree, padded or trimmed. If $j\le k$, it is $r_0$ raised by the right siblings $\mathsf{void}(j),\dots,\mathsf{void}(k-1)$. Otherwise it is a word that gives $r_0$ when raised by $\mathsf{void}(k),\dots,\mathsf{void}(j-1)$. Other lists of parts have no such root.

The *private steps* are these. Each also makes the checks of S0 that apply to the basic steps for which it stands, and below these count among a step's conditions.

- **Soft** runs SpendRoot, OutputRoot, FeeStart, Close or Keep, with the children and conditions of the basic step. The output is loose, and its one part is the word that the basic step would have listed.
- **Loosen** takes a basic Act, Bun, Auths or Stamp, and makes its name the one part. **Spill** instead opens the name whole, and makes its members the parts.
- **Loose steps** are ActSum, AuthJoin and two-child Gather on two loose children, FeeJoin and AuthWalk on one, and Lift on a loose Stamp. Each tests every condition of the basic step that reads no list, and updates the other fields as that step does. The parts are the children's, followed by the roots that the step adds.
- **Tie** takes $X\langle P\rangle$ and names $A,D_1,\dots,D_n$. These and all names in $P$ are opened whole and have the kind of $X$. It tests that $`\mathsf{mem}\,A+\sum_i\mathsf{mem}\,D_i=\mathsf{mem}\,P`$, where $`\mathsf{mem}\,P`$ sums the nonzero word parts and the members of the name parts. The $D_i$ have no member unless $X$ is a Stamp. The output is $X$ with the name $A$.
- **Pack** takes $X\langle P\rangle$, and outputs $X$ with the name $`H_{\mathsf{list}}(\mathsf{kind},k,r)`$, where $k\le 9$ and $r$ is a depth-$`k`$ root for $P$.
- **Graft** takes $X\langle u,P\rangle$. A depth-$`k`$ root for the first part $u$, with $k\le 9$, must equal the top of an $`H_{\mathsf{nd}}`$ path of $k-k'$ nodes over $\mathsf{void}(k')$. The output is $X$ with the name $`H_{\mathsf{list}}(\mathsf{kind},k,r)`$, where $r$ tops the same path, with the same siblings, over a depth-$`k'`$ root for $P$.
- **Own** takes a Secret and an epoch $e$, and tests that $`\mathsf{Abs}(\mathsf{nf}_e)`$ gives $(e,\mathsf{lo},\mathsf{hi})$. The output is $\mathsf{Clear}(\mathsf{cm},\mathsf{lo},e,e+1,\mathsf{hi})$.
- **Last** makes the tests of S18 on the account, key, path and signature, with $\mathsf{left}=1$. Either it has no child and $t=1$, or its child is an Auths with $`s=H_{\mathsf{as}}(\mathsf{avk},m,c,\mathsf{place},1)`$ and $`\mathsf{place}<\mathsf{place}'`$. The word $c$ must chain one or more links from $c_0$, each opening as in S19. The output is a loose Auths with $s=0$ and $`o=H_{\mathsf{on}}(\mathsf{avk},m)`$, whose parts are the links' approval roots.

A *fused step* is a finite derivation by basic and private steps inside one proof, from its children's headers to an output of basic type.

Fused steps can in fact make something new. Soft FeeStart and then Tie can put $f$ second in an otherwise empty list. Barring collisions and zeros, no basic derivation holds that Bun, because FeeStart gives the canonical name, and lists from FeeJoin and AuthJoin have at least two members. So call a word $`H_{\mathsf{wd}}(A)`$ *stray* if $A$ has exactly one member $x$ and $A\ne L(\mathsf{act};x)$. Validators never compute such a word.

**Lemma (expansion of fused steps).** Let $G$ be a finite derivation by basic and private steps. There is an algorithm, of time polynomial in the size of $G$ (its steps, witnesses and hash calls), that does one of two things. Either it finds, among the calls of $G$ and its own, two distinct calls with one output or a call with output 0. Or it returns a derivation $G'$ by basic steps only, with lists of depth at most 9 and no circuit caps, which tests no signature that $G$ does not test. For each object of basic type in $G$, this $G'$ holds the following.

- (a) For a Seg, Range, Secret, Clear, Live, SpH or OuH: the same object.
- (b) For an Act or Auths: an object with the same other fields, and a name with the same members.
- (c) For a Bun: the same object or, only if its list has a single member $f$ and $\mathsf{last}=0$, the object $\mathsf{Bun}(a,0,L(\mathsf{act};f))$ at the same anchor.
- (d) For $\mathsf{Stamp}(a,Y)$: the object $\mathsf{Stamp}(a,L(\mathsf{wd};x))$ for each member $x$ that is not stray, and $\mathsf{Stamp}(a,Y)$ itself if $Y$ has a member and none is stray.

Now add to these calls the validator's calls for the list $Y$ of C5 and for its words. If there is still no collision and no zero, then $Y$ has a member and none is stray. So a stamp that C5 names and $G$ derives is derived in $G'$.

*Proof.* The idea is that the steps which combine lists read only their members, so we may give each loose object any name with the right members. Suppose that no collision and no zero occurs. Then each word has at most one preimage among the calls, and roots and bundle words are nonzero. We go through $G$ from its leaves.

*Every name opens.* We claim that each name in an Act, Bun, Auths or Stamp of $G$, and so each name part, has a whole opening of its kind by calls of $G$. A name fixes its kind, depth and root, so two openings agree node by node, as does a path of that depth. Hence members are a function of the name. The claim is clear for a step that computes a canonical name, opens the list whole or passes on a child's name. That leaves Pack and Graft.

A depth-$`k`$ root for $P$ opens to depth $k$ with the members of $P$, since padding adds zero chunks, and trimming drops right halves that equal some $\mathsf{void}(j)$ and so hold only zeros. In Graft, the path runs down the opened tree of $u$ to a subtree that equals $\mathsf{void}(k')$. So the siblings keep all members of $u$, and the new list opens with the members of $u$ and of $P$. In all, Loosen and Spill keep members and loose steps add them. Pack, Graft and, for kind $\mathsf{act}$, Tie give a list of at most 8,192 words with exactly the members of the parts.

*Part (a).* Steps that output these types have children of these types, and are copied. Own becomes ClearOpen on $`x=\mathsf{nf}_e`$ with the same gap, and then Bind, whose test holds because $`s=s(e;\mathsf{nf}_e)`$.

*Part (b).* Call an object of kind $\mathsf{act}$ *small* if it has at most 8,192 members. Those of basic type are small. So are the children of kind $\mathsf{act}$ of a small object, because the child of Last is basic, and elsewhere members only grow. We give each small object a *twin* in $G'$, a basic object with the same other fields and the same members.

SpendRoot, OutputRoot and FeeStart, soft or not, run as basic steps. Loosen, Spill, Tie, Pack and Graft take their child's twin. ActSum, FeeJoin, AuthWalk and AuthJoin, loose or not, run as basic steps on the twins, with any list of the output's members as the new name. One exists at depth at most 9, as no step tests order or repeats (A1, S0a), and these steps read only a list's members. AuthSign, Lift and Id pass the name on.

Last with no child becomes AuthSign at $\mathsf{place}=-1$ and $\mathsf{left}=t=1$, and then one AuthWalk down to $c_0$, which gives $s=0$. For Last with a child, we use that in a basic derivation an Auths with $`s=H_{\mathsf{as}}(\mathsf{avk},m,\dots)`$ has $`o=H_{\mathsf{on}}(\mathsf{avk},m)`$ and no member. This holds at a first AuthSign, a later AuthSign or an Id preserves it, and AuthWalk outputs only the state 0 or an $`H_{\mathsf{aw}}`$ word. So AuthSign on the child's twin, and the same AuthWalk, give the twin.

*Part (c).* The twin of $\mathsf{Bun}(a,\mathsf{last},A)$ comes, through Lift and Id, from a FeeJoin, an AuthJoin or a FeeStart. In the first two cases any name with the right members will do, so we run that step again with the name $A$, and repeat the lifts. In the third, the twin is $\mathsf{Bun}(a,0,L(\mathsf{act};f))$, and $f$ is the only member of $A$.

*Part (d).* For each Stamp at anchor $a$, loose or not, we first derive $\mathsf{Stamp}(a,L(\mathsf{wd};x))$ for each member $x$ that is not stray. At Close, soft or not, if $`x=H_{\mathsf{wd}}(A)`$ is not stray then (c) gives the child itself, and Close applies. At Lift, we lift each such object by the same witness. Every other step keeps $a$, and outputs only members of its children. From these objects, two-child Gathers with $D=\mathsf{eps}$ add the members of $Y$ one at a time, repeats included (N1), and a one-child Gather takes the name $Y$. There are at most as many distinct members as Close steps, and each repeated run of lifts is no longer than $G$, so the size is polynomial.

Finally, in C5 the validator's openings agree with those of $G$, a stamp covers at least one bundle, and a bundle's list is canonical. ∎

The lemma covers no private type but loose objects, and no test of sets by random challenges. Claims about circuits, as opposed to derivations, also rest on extracting witnesses (Section 10) and on the next assumption. A circuit has *slots* for the steps that it might run, and leaves the unneeded ones idle.

**Assumption (slots).** Take a finite list of satisfying assignments to circuits of N12 that chain by their $`H_{\mathsf{hd}}`$ words, with no collision and no zero among its calls. Delete the idle slots, and let S18 verify the signature scheme that the circuits check. Then each assignment is a fused step over its children's headers, or passes a header unchanged (N6, N7a, N8), or stands for an absent child.

## 6. Wire format

- **X1.** A bundle's *body* holds $\mathsf{vBal}$, the number $n$ of actions, their $\mathsf{rk}$ in ascending byte order, $\mathsf{fcw}$ and the memo, and then the pairs, the fee and $`\mathsf{cm}_{\mathsf{chg}}`$. It has no signatures. A *stamp part* holds the anchor, $\mathsf{cT}$, the txids of the other transactions that the stamp covers (its *guests*), and the proof.
- **X2.** The *auth digest*, a second digest beside the txid, covers the pairs, the fee, $`\mathsf{cm}_{\mathsf{chg}}`$, the stamp part, and the *records* that authorize transparent inputs. The proof enters it by its $\mathsf{B2}$ digest.
- **X3.** The header of block $h$ carries the anchor after block $h-\mathsf{HOLD}$ (see C3a), or 0 if there is no such block. The anchor is taken in that block's own epoch, so after the last block of epoch $e$ it is $\mathsf{final}(e)$. The header also carries two Merkle roots, of the block's txids and of their auth digests, both in block order.

## 7. Consensus

These rules apply to the block at height $h$, in epoch $y=\lfloor h/E\rfloor$.

- **C1.** A transaction parses and is in range, as "Formats and checks" sets out below. Its format number, network and branch are the chain's at $h$. Its input amounts and their sum are at most $\mathsf{MAX}$. Its tachygrams are nonzero, and if $n=0$ then $\mathsf{vBal}=0$. Its 32-bit expiry is 0 or at least $h$. Its lock, a height or a time, has passed, and the least height in each input's policy (T0) is at most $h$. Locks always bind, and the clock for time locks is a parameter of the chain.
- **C1a.** A transaction with an action or a transparent output has a transparent input, or has $\mathsf{vBal}+\mathsf{fee}>0$. So it uses up something that its txid names, an input's id or a note. This is the only test that a transaction is not empty. Validators and mergers make it, and hosts and devices never do.
- **C2.** A block meets the cover rule below, has distinct txids, and has at most 254 stamps, which keeps an epoch's anchors within the tree of A6. Its serialization, including the count, is within a byte cap, which we price at 2 MB. A bundle of 4,095 actions takes 393 kB, at 96 bytes per action, and [its stamp part](prime-measured-costs.md) 108 kB. That leaves [1.5 MB](../../code/systems/prime-design-rules/bytes.out), or 366 bytes per action, for its memo and transparent part.
- **C2a.** A block has at most 131,071 tachygrams, because the circuits hash 29 levels of an epoch tree. More would need a new proof key, but the trees would stay. A block of 2 MB [holds](../../code/systems/prime-design-rules/bytes.out) at most 32,698.
- **C3.** A stamp's anchor is $\mathsf{entry}(y-1)$, $\mathsf{entry}(y)$, or the $b$ of an earlier block of either epoch.
- **C3a.** Anchors of epoch $y$, including $\mathsf{entry}(y)$, are allowed only from height $yE+\mathsf{HOLD}$, which gives validators time to sort. $\mathsf{HOLD}=10$, and a branch may raise it at an epoch boundary, keeping it below $E$.
- **C4.** If a stamp covers $N$ actions in $B$ bundles, then $2N+B\le 8191$. Among them no $\mathsf{rk}$, no pair $(\mathsf{fcw},\mathsf{fee})$ and no tachygram repeats. Its $\mathsf{cT}$ is the canonical name of the tachygrams.
- **C5.** The validator computes each covered bundle's word from its body, $m$, $\mathsf{tx}$ and the anchor's epoch, and sets $Y=L(\mathsf{wd};\text{these words})$. The branch's proof key accepts the block proof of $\mathsf{Stamp}(\text{anchor},Y)$.
- **C6.** Each tachygram in turn is looked up in epochs $y$ and $y-1$, in any exact set, such as the whole words or the epoch tree. A hit refuses the block, and nothing of it is kept. Otherwise the word joins the set of epoch $y$ before the next is looked up. Undoing a block drops its words and anchors, and restores the earlier state.
- **C7.** Anchors advance by A5–A8, with stamps in block order. The anchor becomes $\mathsf{entry}(e+1)$ after the last block of epoch $e$, even if the epoch had no stamp. Validators test X3.
- **C8.** A bundle adds $\mathsf{vBal}+\mathsf{fee}$ to its transaction's balance, and takes as much from the *pool counter*, the total shielded value. The counter is nonnegative after each block.
- **C8a.** Miners claim a transaction's total balance, and mempools rank by it, never by the fee field.
- **C9.** Upgrades are trusted. A branch can change anything not listed here, such as steps, C4, C5, parsing or the code for txids, and none of our proofs covers that. The following are fixed for life.
  - The hash $H$ and its tags, with those of W2a's options out of the steps' reach; W4, W4a and W5; and Sections 2 and 3, except for $`H_{\mathsf{wd}}`$.
  - S11, $\psi=\mathsf{tx}$ in S14, S16, the test of $\mathsf{emax}$ in S17, and the test of order in S20.
  - X3, C1 apart from parsing, C1a, C8, the window, the range in C3, the 254 of C2, and $\mathsf{DEEP}$ (U0).
  - T1 and T2 below, and rules T1, T2 and T4 of [the transparent rules](prime-transparent-spec.md), with the nonnegative balance of their T6.
  - Branch ids never recur. Circuit caps and $\mathsf{HOLD}$ may only rise, and signature schemes may only be added.
  - Every form of txid binds each $\mathsf{rk}$, $\mathsf{fcw}$, $\mathsf{vBal}$, the memo, expiry, branch, input ids and outputs. Any unsigned field later added to the body enters $`H_{\mathsf{cg}}`$.
  - Options that touch Sections 2 and 3 or the window are chosen at genesis. Of the options, a later branch may add only mints (T5), signature schemes, a longer hold, and options for devices and wallets.

### Formats and checks

These rules complete K5, X1, X2, C1 and C2, and bind with them. [Our validator](../../code/systems/prime-design-rules/) implements Sections 6 to 9, with one choice of the bytes that they leave open.

**Parsing and ranges.**

- Integers on the wire are little-endian. Counts and lengths use the shortest compactSize encoding. After its header, a block is a count and that many transactions, and nothing trails. There are no point or field tests, and only the verifier fixes a proof's length.
- A flag byte opens the bundle part of a transaction: 0 for no bundle, 1 for *stamped*, and 2 for *stripped* of its stamp. Other values are refused. With flag 0 there is no body, stamp part or tachygram, and $n=\mathsf{vBal}=\mathsf{fee}=0$.
- Flags 1 and 2 carry the body, in the order of X1. $\mathsf{vBal}$ takes 8 bytes, signed, with $\vert\mathsf{vBal}\vert\le\mathsf{MAX}$. The $n$ words $\mathsf{rk}$ ascend strictly in byte order, the memo is a length and bytes, and there are exactly $n$ pairs. The fee takes 8 bytes, and is at most $\mathsf{MAX}$. If $n=0$ then $\mathsf{vBal}=0$.
- The bundle's tachygrams are the $2n$ words of its pairs, and $`\mathsf{cm}_{\mathsf{chg}}`$. They are nonzero and distinct, and $2n+1\le 8191$.
- Only flag 1 adds the stamp part, in the order of X1. Its guests are a count $k$ and $k$ txids that ascend strictly in byte order, with $2n+k+1\le 8191$. The proof is a length and bytes.

**Digests.** The txid covers the effecting data through the *bundle commitment*

```math
\mathsf{B2}\big(\mathsf{B2}(\mathsf{rk}_1,\dots,\mathsf{rk}_n),\ \mathsf{vBal},\ \mathsf{fcw},\ \mathsf{B2}(\text{memo})\big).
```

With no bundle, it is $\mathsf{B2}$ of the empty list under the same tag. It reads no pair, fee, $`\mathsf{cm}_{\mathsf{chg}}`$ or stamp part, and does not tell flag 1 from flag 2. So proving again, merging and stripping all keep the txid and $m$. We do not fix how the auth digest or the roots of X3 are nested, but barring a collision each must fix all that it covers, and a root must also fix the number of its leaves. No step reads the auth digest. Validators compute it only to test X3, so that a host (G6 of the device rules) and a validator that joins late (U3) can rely on it.

**Cover rule.** The guest lists of a block, put together, are the txids of its stripped transactions in some order. A stamp *covers* the bundle that carries it and the bundles that it lists. Txids in a block are distinct (C2), so exactly one stamp covers each bundle.

## 8. Duties of validators and mempools

- **U0.** $\mathsf{DEEP}=100$ blocks, less than an epoch, is the depth of reorganization that validators allow for, and the age at which a coinbase matures. At that depth a block, or the cancellation of a payment, is *final*. Readers of headers alone wait $\mathsf{DEEP}+\mathsf{HOLD}=110$ blocks, and wallets take the depth that their standard gives.
- **U1.** To depth $\mathsf{DEEP}$, a validator keeps its mergeable proofs and, for undoing blocks, epoch $y-2$. A stripped body is no evidence of approval. A pruned validator keeps no txids.
- **U2.** A validator caches epoch trees by $\mathsf{final}(e)$. It keeps the whole words of epoch $y-1$ until their tree is built and the epoch is final. It replays or refuses deeper forks.
- **U3.** A validator that joins late replays the coins and the pool counter, since no block header commits to them. The replay must run from genesis to its tip, with each header naming the one before, and each replayed block must match both Merkle roots in its header (X3). The lists that it is given for the window must be canonical (A2), and must lead to the anchor of every block there, as the later header that carries it states. So it joins at least $\mathsf{HOLD}$ blocks below the newest header, on headers that it trusts, and validates the later blocks in full.
- **U4.** An anchor's depth counts from the block header that carries it, and epoch trees are checked against headers. The tree of epoch $y-1$ is not due before height $yE+\mathsf{HOLD}$.
- **U5.** Mempools and mergers check the mergeable proof for the $Y$ of C5, and also C1, C1a, C3, C3a, C4, C6, ids, balance and records, as for the next block, and again when the tip changes. An upload meets the cover rule, and is either one transaction with no bundle or one stamp with exactly the transactions that it covers. Transactions conflict if they share a txid, an input's id, a tachygram, an $\mathsf{rk}$ or a pair $(\mathsf{fcw},\mathsf{fee})$.
- **U6.** No fee rule is fixed. Our prices assume $`\max(2,\ n-2,\ \lceil\text{memo bytes}/1300\rceil)`$ fee units with ML-KEM-768, and 1,800 in place of 1,300 with ML-KEM-1024. The record of a transparent input adds 5 units. Proofs and unmerged stamps are not charged for.

## 9. The transparent pool

The shielded pool leans on the transparent one. An output's note is unique because its txid is, and a transaction that only shields a coin has a fresh txid because that coin's id is used once. A validator without T1 and T2 would accept one payment twice, and [so does a node](../../code/systems/prime-design-rules/attacks.out) that joins without replaying the coins (U3).

- **T0.** [The transparent rules](prime-transparent-spec.md) give an instance. Their Section 1 governs coins (ids, nonnegative balances, the coinbase and the pool counter). Their own rules T1 to T10 bind as well as those below, and define a coin's *owner word* and the spending *policy* that it hashes. In the device rules, V7 says which coins are an account's own, and the annex Keys governs approvals for coins of several keys.
- **T1.** An input's id is used only once, and ids are tested to be distinct within a transaction and a block. Every input but the coinbase's is a coin held before the block. Its owner signs $(m,\mathsf{id})$, and validators check the signature outside the circuit. Schemes that are not admitted fail.
- **T1a.** The scheme is SLH-DSA-SHA2-128f, as in Appendix A, §15.1 of [the recursive design's specification](recursive-design-specification.md). An input then takes 17.2 kB, and nothing enforces the limit of $2^{64}$ signatures per key. The transparent rules price other schemes, among them ML-DSA-44, -65 and -87 at 3.8, 5.3 and 7.3 kB.
- **T2.** A block has exactly one coinbase, which comes first. Its only input has no amount, and an id given by the height, which the txid covers. The coinbase may carry only a bundle with no action.
- **T3.** There is one transaction format. Every transparent output, the coinbase's too, pays at least 1 to an owner word. There are no notes made by validators, shielded coinbases, data outputs or scripts.
- **T4.** A plan states the amount and owner of each input, and consensus checks them.
- **T5.** A later branch may add *mints*, as an exception to C9, T3 and the transparent rules' T8. These are notes that validators make in the clear, under a tag of their own, for outputs of a transaction or the coinbase, as the recursive design does. A mint's id hashes its source output, and $1\le v\le\mathsf{MAX}$. The pool counter gains minted value last, and a rule of maturity applies. Minted words advance the anchor and enter the epoch tree, and that one extra advance per block can just fill the tree of A6.
- **T6.** Our theorems assume four things of the transparent pool. Ids never recur (for the instance, see P2). Outputs are at most inputs plus what bundles add. Owners approve $(m,\mathsf{id})$. And issuance by the coinbase is exact.

## 10. Intended properties and limits

We state the properties given witnesses: each accepted stamp's derivation is taken as handed over. We assume that an extractor supplies it, [as is usual for recursive proofs](../../07-recursion.md). The extractor must work at any depth, while devices are signing and without their seeds ([the assumption in full](prime-lean-checks.md#the-idea-keep-a-log)). The properties concern classical attackers, and assume no hash collision, no zero output and, in P3 to P3b, no forged signature. Names in parentheses are statements in Lean.

An account is *honest* if fewer than $t$ of its seats hold a compromised key. No step tests that seats hold different keys (device rule V3 does), so a key counts once for each seat that it fills. A [mirror](../signing/recursive-hash-signer.md#mirror-keys) of a member's key, to which that member's signatures convert, counts as compromised.

- **P1 (supply integrity).** The values that a Bun's $d$ and $f$ roots fix sum to 0 modulo $2^{72}$, counting spends as positive, and outputs, $\mathsf{vBal}$ and $w$ as negative. In an accepted bundle they do so over the integers. Each note is published once (P2) and distinct spends consume distinct published notes, so the pool counter is the value of the unspent ones. (`Funds.pagesOk`, `Funds.once`, `Funds.pool`, `Funds.sup`.)
- **P2 (single spending).** No note is spent twice, and no $\mathsf{cm}$ is published twice. Only a txid with no action, input or output can recur. It can do so even within an epoch, so it serves as no id. Theorem (ids and single spend) of [the transparent rules](prime-transparent-spec.md) proves this for their instance under one set of rules and with no mints, by one induction from genesis that also shows that ids never recur. That [nobody else can burn a note](../../goals.md#r42) needs more. With P3, a nullifier of an honest account's note is published only by a spend that the account approved. That the owner can then always spend the note is a matter of P5, which we prove only in part. (In part: `Funds.once`, `Funds.sole`, `Funds.named`, `Funds.dbl`, `Funds.fresh`, `One`, for T6 `Free`, and for the nullifier `NfOnly`.)
- **P3 (spend authority).** For each accepted $\mathsf{rk}$ and $\mathsf{fcw}$, $t$ seats of its account signed an $M$ that holds it. One approval per account counts for a given $m$, it holds all of that account's words, and accounts share no word. An honest account loses at most what its approvals showed. A note that the device counts as change is owned by the account. That it can also be found despite a malicious host is the aim of device rule V9, and we claim nothing for the receipts that such a host reports. It is for the device rules to keep a thief from holding $t$ keys or forging a signature, and [their page](prime-device-spec.md#attacks-that-shaped-the-rules) gives two thefts that weaker rules would allow. (In part: `Auth.used`, `Auth.tight`.)
- **P3a.** The $\mathsf{cm}$ or $\mathsf{pad}$ of an output that an honest account approved is published only in a transaction that it approved. If the device has opened every word of a bundle, the outputs that it has checked are all of the bundle's outputs. (`Unblocked`, `Kept.far`.)
- **P3b.** Approvals whose screens name the same spent note or coin lead to at most one mined transaction on a chain. So a replacement, once final, cancels the old approval, if the owner keeps O5 and R of the device rules and no two inputs show the same short name. A single account's names have 64 bits, so two can [clash](prime-device-spec.md#the-game). Nothing is mined after a nonzero expiry, and no bundle after epoch $\mathsf{emax}+1$. (In part: `Kept.rival`, `Kept.single`, `Kept.cancel`, `Funds.dated`, `Page.ok`, `Dated`.)
- **P4.** A txid fixes the notes, values, memo, fee cap and owner of the fee change. A $\mathsf{cm}$ fixes its txid. (`Kept.items`, `Kept.txid`, `Kept.apart`, `Kept.rest`, `Funds.change`, `Page.ok`.)
- **P5 (completeness).** Honest parties can prove approved payments, regroup stamps and build blocks, apart from what C1a refuses. They need the lists of all stamps and the bodies, and must stay within the circuits' caps. (In part, and for derivations rather than proofs: `PrimeDesign.Live`, `Sweeps`, `Synced`.)
- **P6 (privacy).** We aim for privacy in [our privacy game](../zero-knowledge/privacy-game.md), under added *clauses* that restrict the attacker, and as a whole this is open. Appendix B of [our privacy proof](../zero-knowledge/ideal-real-privacy-lifting.md) covers these rules for a simplified wallet, but not for the default device or fee note. Its conditions include the extractor, unforgeable signatures, single spending (used only to show that honest requests are served), that masking hides witnesses, and that the PRF withstands the $2^{151}$ to $2^{186}$ classical calls of the simulator in N9 (for $2^{30}$ uploads), which is an assumption for any concrete hash. [The design](prime-design.md) counts the clauses, apart from several that the device rules add.

The rules also have costs and limits.

- **L1.** Because of the txid rule, actions can be proved only once the plan and memo are final, and a hired prover sees $\mathsf{tx}$. An edit, a new expiry or a new branch changes every new $\mathsf{cm}$. Openings must then be sent again, and spends of the old outputs are void once the replacement is final. Comparing the old transaction with its replacement can show which actions are outputs, since each new $\mathsf{cm}$ changes while a note's nullifier for a given epoch does not. A spend of fee change cannot be planned until the change is mined. A nullifier equal to the all-ones word has no gap. Bundles never split.
- **L2.** A payment rebuilt from other notes can be mined beside the first, and so pay one debt twice. If both share an output's $\mathsf{rk}$ they share its $\mathsf{pad}$, so they conflict inside the window, at the price of being linkable. Whether that gives a safe way to retry is open.
- **L3.** The fee on a screen (device rule V8) is given away, to no named party. Two payers, co-funders or accounts may each be shown the same output, which is made only once. Opening $\mathsf{fcw}$ to a co-payer hands out its $\mathsf{pk}$ and $\mathsf{rcm}$. Whoever holds $\mathsf{avk}$ can recognize $o$ in a released Auths or Bun.
- **L4.** An approval that a host withholds can stay valid until the dates in P3b. It can spend a note or coin that a later transaction makes, or that is orphaned and mined again, so spending all known notes need not cancel it. While it lives, a retry is safe only if its screen names the same spent note or coin (O5 and R). A device has no clock, so it cannot notice a far date, and an undated approval lives until a note that it names is spent, or the branch changes. Conversely, a payment cannot be proved again at an anchor past $\mathsf{emax}$, and that failure costs a privacy clause.

## The rules in Lean

[The Lean model](../../lean/systems/prime-lean-checks/README.md) gives the steps, the validator and the device as programs over an arbitrary hash and signature check. Where it covers a rule, its tests apply too, and it settles forms that this page leaves open. The exceptions are its transparent pool and txid, which are simplified, and the arguments of $`H_{\mathsf{fm}}`$, which it takes in another order. Of the 108 rules before L1, the table lists those that are not modeled in full.

| Section | In part | Not modeled |
|-|-|-|
| 1–4 | W3, W5, K2, K5, K8, A4, S0a, S16, S17 | W4a |
| 5 | N1–N3, N5, N7a, N10, N11 | N6, N7, N8, N9, N12 |
| 6, 7 | X2, C1, C2, C3a, C5, C7, C8 | X3, C2a, C8a, C9 |
| 8 | U1–U3 | U0, U4–U6 |
| 9 | T1, T2, T3, T4, T6 | T0, T1a, T5 |
| 10 | P2, P3, P3b, P5 | P6 |

`PrimeDesign.main` proves the statements named in Section 10. Its claims of safety take as given a derivation of every accepted stamp, that input ids never recur, and that every real approval is one that the Lean device accepts. Lean's kernel runs chains that meet these hypotheses at the parameters of this page, with a toy hash and tests of signatures and proofs that accept everything, and, at small parameters, attacks on variants that drop one test. Lean's derivations may use the private steps, so the theorem does not need the lemma of Section 5. A second theorem, `PrimeDesign.CircuitLink.whole`, draws the central claims (`Safe`) from satisfying assignments to circuits that pass a mechanical check. [Our circuits pass it](../../code/systems/prime-measured-costs/rows/lean.out) in a run of compiled code, so for them the claim trusts the Lean and C compilers, the program that loads the files, and that these files are all and only those that the verifier accepts. The check recognizes the default signer alone. The theorem reaches the constraints that express the steps, though not those of the proof system. [A companion page](prime-lean-checks.md) explains both.
