# Sixteen signature checks in one flat authority proof

A private payment should not show whether one person approved it or fifteen. [The sealed-cell design](../systems/sealed-cell-design.md), our *base design* here, hides this by recursion. A payment carries hash-based zero-knowledge proofs of two kinds: a *value proof* P checks notes and amounts, and an *authority proof* Au checks that the owners signed. Au verifies one signature and one hidden child proof, which holds any further signatures, so every quorum ends in a proof of the same size.

Recursion is expensive in the security argument. Each layer of proofs needs its own use of the random-oracle heuristic, which we call a *heuristic step*. For *spend authority*, the guarantee that only approved spends pass, the base design needs 41 steps. One is for [its signature](preimage-proof-signature.md), which is itself a proof of knowledge of a hash preimage. Another 22 are for the longest chain of authority proofs, and 18 are for merging a block's proofs into one. The design also assumes that its *accumulation* is sound: each layer puts off the costliest part of verifying its children, evaluating their constraint matrices, and folds those claims into one that is checked at the end.

This page tries the plain alternative. The *flat* authority proof A16 is zero-knowledge too, but has no child. It always checks sixteen signatures, and a single owner supplies the same one sixteen times. That replaces 22 steps by one. We pair it with the *one-layer seal*, a block proof that verifies all the wallets' proofs at once (Appendix F of [the standard-parts design](../systems/standard-parts-design.md)), which replaces the other 18 by one. Three steps remain (Theorem 1), against 24 for Au under the same seal, and the assumption on accumulation goes. One proof for a whole quorum is not new. [Khaburzaniya, Chalkias, Lewi and Malvai](https://eprint.iacr.org/2021/1048) check hash-based signatures and their threshold in one STARK, and the generic scheme of [Boneh and Komlo](https://eprint.iacr.org/2022/1636) hides the threshold and the signers behind a zero-knowledge proof.

In our prototype, A16 takes 90 kB against 71 kB for Au, and 0.33 s to prove whatever the quorum. Au is about twice as fast for one signer, as fast for two of three, and six times slower for fifteen. The larger price falls on parties who share a transaction. They have sixteen signatures between them, and whoever makes the proof sees the others' public keys and signatures (Theorem P′).

Numbers such as A.2, B.1 and C.4 refer to the appendices of the base design, unless another page is named.

## 1. The construction

### What the proof must show

A transaction consists of $c\le 32$ *cells*, each with two inputs. Every note belongs to a *policy*, which says that $t$ of at most 15 listed keys must sign. The keys are leaves of a Merkle tree of depth 4 with root $\mathrm{kr}$, and a key's position there is its *seat*. The digest $\mathrm{pol}$ is a commitment to $t$ and $\mathrm{kr}$. It also names the signature scheme. A policy for the circuit's scheme is *met* on a message if the keys at $t\ge 1$ distinct seats have valid signatures on it.

Cell $i$ publishes a fresh commitment $`\mathrm{rk}_i`$ to the policies of its two inputs. The value proof shows that these are the policies of the notes being spent, and the authority proof must show that they are met.

Each key lives on a *device*, which signs once its user approves. What the user approves is a *mask*, a set of cells written as the bits of a 64-bit word. The device signs $`\mathrm{msg}=\mathrm{KH}_{\mathrm{msg}}(m_k,[\mathrm{mask}])`$, where $\mathrm{KH}$ is BLAKE3 under a fixed, public hash key that the subscript names, and brackets list 64-bit words. The digests $m_0,m_1,m_2$ each hash the transaction together with an earlier block. The signer's *class* $k$ picks one, which decides how long the approval can last, and it too must stay hidden.

The statement is a digest $b=\mathrm{PART}(\mathrm{cov},M,R)$. Here $M$ hashes the three $m_k$, and $R$ hashes $`\mathrm{rk}_0,\dots,\mathrm{rk}_{31}`$, with the zero digest $Z$ for absent cells. The word $\mathrm{cov}$ is the set of cells covered, which a validator sets to all of them. The *meaning* of $b$ (B.1) is this:

> The set $\mathrm{cov}$ is a disjoint union of masks, each with a class. For every cell $i$ of a mask, $`\mathrm{rk}_i`$ opens to two policies that are met on that mask's message.

### Counting signatures in a fixed list

The prover lays its signatures out in a list of sixteen, sorted by mask, then policy, then seat. Suppose that a club with a 2-of-3 policy funds cell 0, and Bob funds cell 1. One valid list is the following.

| Signature check | Mask | Policy | Seat | Count | Threshold | Pointed at by |
|-|-|-|-|-|-|-|
| 0 | cell 0 | club | 0 | 1 | 2 | |
| 1 | cell 0 | club | 2 | 2 | 2 | both inputs of cell 0 |
| 2 | cell 1 | Bob | 0 | 1 | 1 | both inputs of cell 1 |
| 3 to 15 | cell 1 | Bob | 0 | 1 | 1 | |

The count may restart at 1 anywhere, but it may go up only if the message and policy stay the same and the seat rises. So no seat counts twice toward a quorum. Each input then points, in secret, at a check whose count equals its threshold and whose mask includes the input's cell. The policy of that check is the one to which $`\mathrm{rk}_i`$ must open.

Nothing points at the thirteen copies of Bob's signature, so they do no harm. They are valid signatures, so no check needs a switch to turn it off.

### The relation

We write A for the proof with $r\le 16$ signature checks, and A4, A8 and A16 for particular $r$. It uses the base design's proof system, whose circuits compute on 64-bit words, read as elements of $\mathrm{GF}(2^{64})$ (A.1). The witness contains $`\mathrm{rk}_0,\dots,\mathrm{rk}_{31}`$ and $m_0,m_1,m_2$, from which the circuit computes $R$ and $M$. Below, $\mathrm{Com}$ is the base design's hash commitment (A.1), and its randomness is part of the witness.

**Signature checks.** Check $`j<r`$ has a mask $\mu_j$ and two bits $x_j,y_j$ that select $m^{(j)}$. This is $m_2$ if $y_j=1$, and otherwise $m_1$ if $x_j=1$, and otherwise $m_0$. The check verifies a signature on $`\mathrm{msg}_j=\mathrm{KH}_{\mathrm{msg}}(m^{(j)},[\mu_j])`$ under a key with digest $`\mathrm{kd}_j`$.

It then forms the key's leaf $`\mathrm{KH}_{\mathrm{pl}}(\mathrm{kd}_j,\mathrm{uw}_j)`$, where the 32-byte *upgrade word* $`\mathrm{uw}_j`$ is reserved for a later change of signature scheme (A.2). It climbs from seat $`\mathrm{idx}_j`$, a four-bit number whose bits choose the side at each level, to a root $`\mathrm{kr}_j`$, and computes

```math
\mathrm{pol}_j=\mathrm{Com}_{\mathrm{pol}}\big(\mathrm{KH}_{\mathrm{pol}}([\mathrm{alg},t_j],\mathrm{kr}_j)\big),
```

where the constant $\mathrm{alg}$ names the signature scheme.

**Counting.** Check $j$ has two more bits, $`\mathrm{nw}_j`$ for a new policy and $`\mathrm{nm}_j`$ for a new mask. Both are 1 at $j=0$, and $\mathrm{cov}$ starts empty.

- If $`\mathrm{nm}_j=1`$, then $`\mathrm{nw}_j=1`$, and $\mu_j$ is disjoint from $\mathrm{cov}$ and is added to it.
- If $`\mathrm{nm}_j=0`$, then $\mu_j,x_j,y_j$ are those of check $j-1$.
- If $`\mathrm{nw}_j=1`$, the count is $n_j=1$.
- If $`\mathrm{nw}_j=0`$, then $`\mathrm{pol}_j=\mathrm{pol}_{j-1}`$, $`\mathrm{idx}_j>\mathrm{idx}_{j-1}`$ and $`n_j=n_{j-1}+1`$.

**Pointers.** Each cell $`i<32`$ has a bit $\beta_i$, and the final $\mathrm{cov}$ must equal $\sum_i\beta_i2^i$. Each input $`\ell\in\{0,1\}`$ of the cell has a four-bit pointer. Let $`e_{i\ell j}`$ be 1 if $\beta_i=1$ and this pointer equals $j$, and 0 otherwise. The input's policy is $`p_{i\ell}=\sum_je_{i\ell j}\,\mathrm{pol}_j`$. If $\beta_i=1$, the circuit requires

```math
\mathrm{rk}_i=\mathrm{Com}_{\mathrm{rk}}\big(\mathrm{KH}_{\mathrm{rk}}(p_{i0},p_{i1})\big).
```

**Closing.** There are 64 inputs, so those that point at check $j$ fit in one word, $`u_j=\sum_{i,\ell}e_{i\ell j}\,2^{i+32\ell}`$. Two equations then test all of them at once:

```math
u_j\cdot(n_j\oplus t_j)=0\ \text{ in }\mathrm{GF}(2^{64}),\qquad u_j\wedge\neg\big(\mu_j\,(1+2^{32})\big)=0.
```

The first says that if anything points at the check, its count equals its threshold. The second, which is bitwise, says that only cells in its mask point at it. The circuit also requires $u_j=0$ for $j\ge r$.

The proof's public output is that of Au, the tree node $\mathrm{sn}(b,Z)$. Like Au, the circuit also accepts a preimage of a public constant in place of a witness. This *simulation trapdoor*, the technique of [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010), serves the privacy proof. Nobody generates a secret for it, and whoever found a preimage could forge proofs.

The circuit makes $339r+120$ *hash calls*, or BLAKE3 compressions. Of the 339 in each check, 330 verify the signature. [Our prototype](../../code/signing/flat-authority-proof/) computes the counts from [the circuit](../../code/shared/sealed-cells/flat/), and has an [attack on every test](../../code/signing/flat-authority-proof/prototype/tests.out) of it but one, at $r\le 8$. Each attack fails against the whole circuit, and succeeds once its test is deleted. The test without an attack is that $\mathrm{nm}$ is a bit, for which the others leave nothing to gain.

### Using it

The prover runs the circuit's signature check, outside the circuit, on each signature that it is given, and pads these tests to $r$. For each mask and policy it keeps the first $t$ valid ones that it received at distinct seats. It lists the masks by their lowest cell, the policies of a mask in the order of the request's refs (A.8), and the signatures of a policy by seat. It fills the list with copies of the last check, setting $\mathrm{nw}=1$ and $\mathrm{nm}=0$.

The transaction format, the device and P stay as they are. The table of circuits shrinks to P (id 8) and A (id 9), each with its own proof parameters and at *rank* 0, the bottom level of recursion. Wherever the specification asks for Au at rank 21, it takes A at rank 0. Au and its helper circuits go, along with their accumulators. In our experimental ledger $r=16$, and $r$ joins the values that a later branch can raise (with wider pointers) but never lower, since an account whose threshold exceeded $r$ could not spend.

In a *joint transaction*, $\mathrm{np}$ parties each fund their own cells (A.7). Its first round, Agree, now also names an *assembler* and gives each party a *budget* of signature checks. The budgets sum to at most $r$, and they and the assembler are part of the layout. By default the proposer assembles, and every budget is $\lfloor r/\mathrm{np}\rfloor$.

In the round Part, a party first refuses if its policies need more signatures than its budget. It then runs its wallet's checks and approves as before, and sends the assembler its *share*, on a private connection as for a delegate's witness (A.7). The share holds $\mathrm{msg}$ and the party's part of the witness: its signature checks as listed above, padded to its budget, and its cells' commitment randomness and pointers, which count from the share's first check. The assembler compares $\mathrm{msg}$ with the value that it computes for that party's mask. It sets the mask, class 0 and the bits $\beta_i$ from the layout, with $\mathrm{nm}=1$ at the share's first check and $\mathrm{nm}=0$ at the others. It refuses a share that exceeds the budget or points outside its own checks, and tests the rest by running the relation outside the circuit, on the share alone, with $\mathrm{cov}$ the party's mask. It then lists the shares in the order of the masks, shifts the pointers, fills the list with copies of the last check, makes A and hands it out. The last round is unchanged.

### An option for two parties

Two parties can keep their witnesses from each other if the transaction carries two authority proofs. So that joint transactions do not stand out, every transaction with $c\ge 2$ then carries two, and the split between them is hidden. We call this option $a=2$, and the single proof $a=1$.

Let $c_0$ be the set of cells that the first proof covers, and $\mathrm{all}$ the set of all cells. Cell 0 publishes $`\mathrm{rk}_0=\mathrm{KH}_{\mathrm{rs}}(\mathrm{rk}'_0,\mathrm{cs})`$, where $`\mathrm{rk}'_0`$ is its usual commitment and $`\mathrm{cs}=\mathrm{Com}_{\mathrm{sp}}([c_0,0,0,0])`$. The value proof of a first cell takes $\mathrm{cs}$ as a free digest, for one more hash call in P.

Authority proof $`s\in\{0,1\}`$ opens $`\mathrm{rk}_0`$ to $`\mathrm{rk}'_0`$ and $c_0$, for three more calls, and uses $`\mathrm{rk}'_0`$ in the test of cell 0. The first word of PART, normally $`4+2^{32}\,\mathrm{cov}`$, becomes $`4+2^8s+2^9\,\mathrm{two}+2^{32}\,\mathrm{all}`$, where $s$ and $\mathrm{two}$ are bits and $`\mathrm{all}<2^{32}`$. If $\mathrm{two}=0$, the circuit requires $\mathrm{cov}=\mathrm{all}$. Otherwise it requires $\mathrm{cov}=c_0$ for $s=0$ and $\mathrm{cov}=c_0\oplus\mathrm{all}$ for $s=1$. When $c\ge 2$, a validator asks for both proofs, with $\mathrm{two}=1$, and a seal lists the roots of both. When $c=1$, and in an attestation, there is one proof with $s=\mathrm{two}=0$, and its fact is the usual $b$.

A lone payer takes $c_0=\mathrm{all}$, and fills the idle proof $s=1$ with a throwaway key's signature on the empty mask. It can make that proof before approval. The key, its signing randomness, the rest of its check and the randomness of $\mathrm{cs}$ are values of $F$ under the builder's seed (A.7), each with a tag of its own. In a transaction of two parties, $c_0$ is the proposer's mask, and at Draft the proposer also sends $`\mathrm{rk}'_0`$ and the opening of $\mathrm{cs}$. The peer refuses unless these give $`\mathrm{rk}_0`$ and the agreed $c_0$. At Part each party makes the proof for its own mask and sends it to the other, so there are no shares and no budgets. Under this option a joint transaction has two parties. The fee rule is unchanged, so it does not charge for the second proof.

## 2. Security

### Given witnesses

Let Col be the base design's collision event (B.1): two hash inputs in play collide, or one hashes to $Z$ under a key for which $Z$ is reserved. As in B.4, it includes the key $\mathrm{agg}$ of statements. For $a=2$, Col also covers collisions under the keys $\mathrm{rs}$ and $\mathrm{sp}$, and an output $Z$ under $\mathrm{rk}$. A signature is *valid* if the signature check holds on it. As in B.1, openings and signatures are those in hand, here the witnesses' own.

**Lemma I′ (the relation has the right meaning).** Unless Col occurs, a witness of A that does not use the trapdoor gives the meaning of $b$. With $a=2$, such witnesses for the one or two authority proofs that a validator asks for together give that meaning for all the transaction's cells, with $`\mathrm{rk}'_0`$ in place of $`\mathrm{rk}_0`$. Conversely, take one or more disjoint nonempty masks among the 32 cells, each with a class, and openings of their cells' commitments to policies that are met. If this takes at most $r$ signatures in all, a signature counting once for each seat of each policy that it serves, then A has a witness for their union. The empty set has a witness too, given one valid signature on the empty mask. With $a=2$ the converse holds for each proof, given the opening of $`\mathrm{rk}_0`$, if the union is the set that this proof must cover.

*Proof.* Divide the list into *blocks* that start where $\mathrm{nm}=1$, and into *runs* that start where $\mathrm{nw}=1$. Every run lies within a block. A block has one mask and one class, and so one message, on an $m_k$ from the opening of $M$. The blocks' masks are disjoint and their union is $`\mathrm{cov}<2^{32}`$. Hence $\mu_j(1+2^{32})$ is two copies of $\mu_j$ side by side.

A run has one $\mathrm{pol}$, and so one $t$ and one $\mathrm{kr}$. Its seats rise, so it opens leaves of $\mathrm{kr}$ at distinct seats. These are members' leaves, since they hash 64 bytes and the tree's filler leaves hash 32. Each holds a key with a valid signature on the block's message, and $n_j\le r$ counts those up to check $j$.

Now take a cell $i$ in $\mathrm{cov}$, and either input $\ell$. Then $\beta_i=1$, so $`e_{i\ell j}=1`$ for exactly one $`j<16`$. Distinct inputs own distinct bits of $u_j$, so $u_j\ne 0$, which gives $`j<r`$ and $`p_{i\ell}=\mathrm{pol}_j`$. The first closing equation gives $t_j=n_j\ge 1$ as whole words, and the second puts $i$ in $\mu_j$. So $`\mathrm{pol}_j`$ is met on the message of the one block whose mask holds $i$, and $`\mathrm{rk}_i`$, which is slot $i$ in the opening of $R$, opens to the two policies so found.

With $a=2$, each proof shows the same for its own $\mathrm{cov}$. If $c=1$, the one proof covers the one cell. Otherwise both proofs have the validator's $M$, $R$ and $\mathrm{all}$, and open $`\mathrm{rk}_0`$ to the same $`\mathrm{rk}'_0`$ and $c_0$. Cell 0 is in $\mathrm{all}$. A bit of $c_0$ outside $\mathrm{all}$ lies below 32, since $c_0$ is the first proof's $\mathrm{cov}$, and it would open an absent cell's $Z$ as a commitment, which is Col. So $c_0$ and $c_0\oplus\mathrm{all}$ split $\mathrm{all}$, and the masks of the two proofs are disjoint.

For the converse, list $t$ signatures for each policy of each mask as the prover of section 1 does, which takes between 1 and $r$ checks. Set $\mathrm{nm}=1$ at the first check of each mask and $\mathrm{nw}=1$ at the first of each policy, and point each input at the last check of its policy's run, where $n_j=t_j$. The copies have $u_j=0$. For the empty set, put the signature's key in a policy of threshold 1, fill the list with copies of its check, and set every $\beta_i=0$. The clauses that $a=2$ adds read only the opening of $`\mathrm{rk}_0`$ and $\mathrm{cov}$. ∎

The meaning in B.1 also asks that policies be nonzero, but only because Au uses zero to mark an empty register. Unlike Au, A does not test $`t<16`$, so A16 accepts $t=16$ on a tree of sixteen members' leaves. The meaning allows this, and in an honest policy leaf 15 is never a member's (A.2). Beyond its meaning, the base design's safety theorems read nothing of how $b$ was proved, so they carry over.

**Corollary.** Theorem F of B.1 holds with A in place of Au, and so do Theorems A, B, H, M, T and R(a) of B.3 and its Corollaries G (no gain in foreign cells) and P (retries). So does R(b), that an approved transaction can be completed, if it needs at most $r$ signatures, counted as in the lemma, and co-payers hand their shares to one prover in place of their proofs of PART. So does R(c), that a quorum can spend notes worth their fee, if $t\le r$, and no chain of proofs is needed. Each keeps its own hypotheses. With $a=2$, read $b$ as the pair of facts when $c\ge 2$, with the meaning that the lemma gives them together. The limit of $r$ signatures then holds for each proof, its prover needs the opening of $`\mathrm{rk}_0`$, and in R(b) a co-payer hands over its own proof instead of a share.

*Proof.* In Lemma I of B.1, call an authority fact true if A has a witness on its words, as B.1 does for a value fact and P. The root $\mathrm{sn}(b,Z)$ of A is then true by definition, the cases of Au and its helper circuits go, and the rest of that lemma stands. So the proof of Theorem F gives a witness for each authority fact that the validator computed, and the witness opens $M$ and $R$ as the validator does. Lemma I′ turns that witness, or with $a=2$ and $c\ge 2$ the two witnesses together, into the meaning of section 1, which is what the theorem now asserts of $b$. The same holds for the objects of a shadow in Theorem T.

Theorems A and T use three things from $b$: that the cells split into masks, that $`\mathrm{rk}_i`$ opens as it does in $d_i$, and that the policies are met. None needs a policy to be nonzero. With $a=2$, the witness of $d_0$ opens $`\mathrm{rk}_0`$ to the same $`\mathrm{rk}'_0`$. The other results reach $b$ only through Theorem A, except that M(d) names the prover of Au, which here includes the assembler. In R(b) and R(c), the converse of the lemma replaces the count of ranks, and its clause on the empty set gives the idle proof of $a=2$. ∎

Among these, Theorem A says that a note of an honest account is spent only with its quorum's approval, and Theorem B that a signer loses no more than its device showed.

[Lean](../../lean/signing/flat-authority-proof/) proves the lemma in the base design's model (B.9), where the hash and the signature check are arbitrary functions and a collision is excluded by hypothesis. It has both directions, for $a=1$ (`SealedCell.Flat.sound`, `complete`, `complete_empty`) and for $a=2$ (`one_proof`, `two_proofs`, `complete2`). For $a=1$ it also has that model's ledger theorems with A in place of Au (`main`, `no_theft`, `attest`, `can_spend`). The theorem on theft holds with forgery excluded only among the signatures in the run's witnesses (`no_theft_run`). Lean also shows that the lemma fails once any clause of the relation is deleted (`Toy.needed`, at $r=4$, and at $r=16$ for all clauses but the one on $j\ge r$). The hypotheses hold together at $r=16$ on that model's chain with real BLAKE3 digests and a one-time signature in place of ours (`Chain.ex`, `Chain.ex_run`), and for $a=2$ on a toy hash. The rest of this page is proved on paper.

### From proofs to witnesses

To extract a witness, we want to treat the proof system's hash as a random oracle. That hash is BLAKE3, which the circuit also computes, and a circuit cannot compute an oracle. But the two use different keys. Let $K_0$ be the keys that the proof system has for P and A, and $K_1$ the keys of the proof inside the signature. For the proof parameters of each of P and A, its *shape*, $K_0$ has a key for every height of a tree and every step of a transcript (G.6 of the standard-parts design).

For a set of keys $K$, the *slice* $K$ consists of BLAKE3's keyed hash and extendable output under those keys, on inputs made of whole 64-bit words. Let $h[K]$ be BLAKE3 with this slice replaced by independent random functions, and everything else left concrete. The next lemma says that replacing the slice $K_0$ leaves the relations of P and A untouched.

**Lemma K′ (the circuits avoid the proof system's keys).** With the preimage-proof signature, every hash call of A starts under one of 13 named keys (15 with $a=2$) or a key of $K_1$, or continues a hash that did. Its length, flags and counter are constants, apart from the signature's nonces. P also uses named keys, except in ten calls under keys from the witness, whose 33-byte inputs lie in no slice. None of the named keys, and no key of $K_1$, is in $K_0$.

*Proof.* In each signature check, the 330 calls that verify the signature use keys of $K_1$ (B.12 lists them). The other $9r+120$ calls of A can be read off the relation in section 1.

| Named keys | What they compute | Hash calls |
|-|-|-|
| msg | The signed message | 1 per check |
| pl, pn0 to pn3 | The key's leaf, and the four nodes above it | 5 per check |
| pol | The policy's commitment | 3 per check |
| rk | The 32 cells' commitments | 96 |
| R, sc | $R$ and $M$ | 18 |
| st | $b$ and $\mathrm{sn}(b,Z)$ | 3 |
| agg | The digest that ties this output to the circuit (St in A.1) | 2 |
| td | The hash of the trapdoor's preimage | 1 |

The option $a=2$ adds the named keys rs and sp. P follows the formulas of A.2 and A.3, where only a nullifier's commitment randomness is hashed under keys from the witness. For each of the two inputs, three calls derive a key and two more expand it to 96 bytes. Each of the ten hashes a 32-byte digest and one more byte, which is not a whole number of words.

Constant lengths, flags and counters are a rule of A.1. Finally, the named keys and those of $K_0$ and $K_1$ are public constants, derived from different labels. The base design requires that they all differ, and tests this at start-up (rule E4 of B.0). ∎

A [mechanical check](../../code/signing/flat-authority-proof/prototype/keys.out) of our prototype's constraint matrices finds the keys and counts of this table, and no key of $K_0$ among them.

That a slice [acts as a random oracle](../systems/hash-modes.md) is an assumption of its own. It is not PRF security, because the keys are public. Nor is it the oracle cloning of [Bellare, Davis and Günther](https://eprint.iacr.org/2020/241), which idealizes all keys at once.

We can now remove the layers one at a time. Fix one of the failures of B.3 that section 2 of [the seal theorems](../systems/seal-oracle-steps.md) lists as end events, such as a theft, with the hypotheses that its result has in B.8. These concern honest accounts without transparent keys, and leave out parts (c) and (d) of Theorems H and M and parts (b) and (c) of Theorem R. Part (c) of H takes the header hash as a further oracle. We compare the probability that an attacker causes the failure in three games, where A at rank 0 is the evidence for a fact $b$.

- In $\mathrm{SEAL}^g$, validators accept seals, and the seal's hash, the compression function $g$ of SHA-256, is an oracle.
- In $`\mathrm{FLAT}_A`$, the attacker must hand over the wallet proofs P and A themselves, and BLAKE3 is concrete.
- In $`\mathrm{FLAT}_A[K_0]`$, it must do the same, but BLAKE3 is replaced by $h[K_0]$.

Let Forge be the event that a witness holds a valid signature under an honest key, on a message for which its device recorded no approval or attestation, and TD the event that the trapdoor's preimage is found. In a bound, an event stands for its probability. The extraction error of the seal is $\mathrm{Er}$, from Lemma H of the seal theorems. That of the wallet proofs is $\kappa_0$, the loss of Lemma X of B.11 at rank 0, or of its quantum form, for the at most 66 proofs of two transactions (68 if $a=2$). Each inequality below is a reduction, with the costs given in the results that it cites.

**Theorem 1 (spend authority, layer by layer).** Make the following assumptions.

- The seal meets the hypotheses of Theorem 1 of the seal theorems. These are H1 (its rounds are sound, and its constraints express the wallet proofs' verifier), the rules y1 to y5 on its hash inputs, and that its verifier refuses a list in which a slot in use has $Z$ as its fact.
- The circuits of P and A are correct (clauses FC0 to FC2, FC4a, FC6 and FC7 of B.11, read for these two), and their proofs are round-by-round sound. Their Merkle trees are keyed and labeled as in section 5, item 1, of [the standard BLAKE3 mode](../systems/cell-standard-blake3-mode.md). If A checks ML-DSA signatures, Assumption (lanes) below holds.
- The attacker is classical, or else quantum and in the class X of the seal theorems, which counts quantum and classical steps separately. In the quantum case $g$ is a random function, and the hypotheses of the quantum one-layer lemma of B.11 hold.

**(1)** $`\mathrm{SEAL}^g\le\mathrm{FLAT}_A+\mathrm{Er}`$.

**(2)** $`\mathrm{FLAT}_A[K_0]\le\kappa_0+\mathrm{TD}+\mathrm{Col}+\mathrm{Forge}`$, for any concrete signature scheme whose signer and signature check make no call in the slice $K_0$.

**(3)** For the preimage-proof signature, Forge under $h[K_1]$ is bounded by Theorem A-STD of B.12, under its premises. These include that the hashes which derive keys and signing randomness are oracles, that keyed BLAKE3 is one-way in its key, and that devices follow the randomness rule of A.1 and have no faults.

**(3F)** Take $U$ standard ML-DSA-87 keys, each with its own matrix, on devices that follow section 2.7 of [the page on standard signers](../keys/stock-signer-authorization.md). If key $i$ answers at most $q_i$ signing queries, then

```math
\mathrm{Forge}\le U\,(\mathrm{EUF}+3\,\mathrm{prf})+\sum_iq_i^2\,2^{-257}.
```

Here EUF is the EUF-CMA advantage against hedged ML-DSA-87 with the concrete SHAKE, and prf is the larger of the two advantages $\mathrm{prf}(\mathrm{H2})$ and $\mathrm{prf}'$ of Lemma L1 there. All are for algorithms of the attacker's class, banks included, that make classical queries. Col also covers the key $\mathrm{mlk}$, under which public keys are hashed. No heuristic step is needed.

**(3S)** For ML-DSA-87 keys that share one matrix seed, we take a bound on Forge with the concrete SHAKE as a hypothesis, $`\mathrm{MU}_S`$. Theorem T3(b) of that page supports it for one key, with SHAKE as an oracle, which would be a further heuristic step.

*Proof.* Part (1) is Theorem 1 of the seal theorems, which holds for every verifier of wallet proofs that does not call $g$.

For (2), we follow the proof of Lemma X, of which only steps (0) to (3) remain when no circuit has a child. The devices never call the oracle. Their own checks use named keys, 33-byte inputs or other hashes, and the signer avoids the slice by hypothesis. So the reduction runs them as they are, and records the attacker's queries. ([Fiore and Nitulescu](https://eprint.iacr.org/2016/112) study extraction beside a signing oracle, and show that for succinct arguments in the standard model it fails for some signers.) Against a quantum attacker it uses the compressed oracle of [Zhandry](https://eprint.iacr.org/2018/276), which keeps that record in superposition, and it measures once, at the end. By Lemma K′, or the hypothesis on the signature check, the relations and the test of the end event are the same under $h[K_0]$ as under BLAKE3.

Every proof in the evidence is accepted with true evaluations of the constraint matrices, since Check and the seal's program both evaluate them. So by FC4a and step (1) of that proof, the record yields a satisfying assignment for each of them, except with probability $\kappa_0$. Each query belongs to the keys of only one of P and A, so the two share this term.

Since the circuits are correct, each assignment decodes to a witness. Its statement opens to the expected circuit, table of circuits and output, or Col occurs. If it uses the trapdoor, TD occurs. Otherwise it is a witness of the relation. The game computed $\mathrm{sn}$, PART, $M$ and $R$ from the transaction, so the witness has the same inputs to them, or Col occurs. We now hold witnesses for all the facts of the transactions or shadow cells that the event names. The proofs of B.3 read no other facts, beside the rules of the core ledger. So by Lemma I′ and its corollary, the failure implies Col or Forge, and the reduction finds which by looking up hash inputs and the devices' records. Nothing is rewound.

For (3), play the game of B.12. It keeps the seed, and hands out every value derived from it except the spend key, the randomness key and the masks, and these suffice to run a device's checks. So the reduction answers a call of APPROVE or ATTEST by running the checks itself and asking the game for the signature. A valid signature is one that the game's verifier $V$ accepts, and the leaked keys are the corrupted ones. So Forge wins that game.

For (3F), an honest leaf's $\mathrm{kd}$ was hashed by its device, so the check opens it to the honest key, or Col occurs. Property KF of the page on standard signers then gives a signature that the standard's verifier accepts. The reduction of (3) turns this into a win of the game MU there, and its Lemma L1 is the bound. Each hybrid in the proof of that lemma runs the attacker once and relays only the devices' classical calls, so the bound holds for class X too. ∎

### The three heuristic steps

The parts of Theorem 1 do not chain by themselves. Part (1) ends with a concrete BLAKE3, and part (2) begins with an oracle. A heuristic step bridges such a gap, by assuming that an attack on the concrete hash has a counterpart of the same cost against the oracle.

| Step | Proof | Treated as an oracle | What its relation computes |
|-|-|-|-|
| 1 | The seal | SHA-256's compression function | BLAKE3 |
| 2 | P and A | The slice $K_0$ | BLAKE3 outside $K_0$; with ML-DSA, also Keccak |
| 3 | The preimage-proof signature | The slice $K_1$, and the hashes that derive keys from a device's seed | One BLAKE3 call on 60 bytes, keyed by the secret key |

A validator that has seen the wallet proofs itself skips step 1. Step 3 remains because each signature is a Fiat–Shamir proof, which A verifies with the concrete hash. Its oracle, unlike the other two, is also called by the devices that hold the secret keys (section 4 of the signature's page).

Each step is as strong as its conclusion: if the game below it is hard, then assuming the step amounts to assuming that the game above is hard (remark N3 of [the tower theorem](../recursion/tower-theorem.md)). What Theorem 1 adds is that an attack which uses one layer's hash as a black box gives an attack on the layer below.

To put numbers on theft, we grant the steps with no loss, and take collisions, the trapdoor's preimage and the signature's one-wayness at their generic costs. We then [compute](../../code/signing/flat-authority-proof/bits.out) the bounds of the results that Theorem 1 cites, and those of Theorem T2 of B.5 for Au, for ideal oracles, an error of $2^{-132}$ in each round of each proof, and the honest work of a chain of $2^{40}$ cells. An entry is $\log_2$ of the number of queries at which the bound reaches 1, with a long input counted by its blocks, a further heuristic (B.5). The signature's term is for $2^{31}$ keys and $2^{66}$ signatures in all, as in B.5 and B.12, and $2^{64}$ signatures for every key change no entry. The quantum column is for class X.

| | Heuristic steps | Classical | Quantum |
|-|-|-|-|
| The base design | 41 | 125.0 | 62.0 |
| Au under the one-layer seal | 24 | 125.4 | 62.4 |
| A16 under the one-layer seal | 3 | 127.0 | 64.3 |
| A16 verified directly | 2 | 127.2 | 64.4 |

So we gain about two bits, and the real benefit is the shorter chain of heuristics. The bound for A16 under the seal reaches $2^{-20}$ at $2^{110.4}$ classical or $2^{54.3}$ quantum queries. Before any query, the honest work alone leaves it at about $2^{-63}$ classically and $2^{-59.7}$ in class X. Collisions in 256-bit digests keep the table's classical figures below 128. If every query counts as one, however long its input, they fall to 121.5 for the base design and 124.1 for A16.

The generic cost of the signature's one-wayness is well above the 128 bits that BLAKE3 claims. The inverter of B.12 runs the signers and takes time $11T$ for an attacker's $T$. At a success probability of $2^{-128}$ per unit of its work and $2^{66}$ signatures, [we compute](../../code/signing/flat-authority-proof/bits.out) a term of $2^{-43}$ before any query, and 124.4 classical bits for A16 against 123.9 for the base design, a gain of half a bit. At $2^{95}$ signatures B.12 puts that term at $2^{-16}$.

The quantum column does not count gates, and we have no figures that do. Parts (1) and (2) each give the attacker one more *bank*, a private random function that is free in class X. The simulations of a bank that we know take time quadratic in the queries, or use quantum RAM, with which the next extraction has no useful bound at this much honest work (section 4 of the seal theorems).

### Other signatures

Nothing in the counting depends on the signature scheme, so A can [check standard ML-DSA-87 signatures](../keys/stock-signer-authorization.md) instead. Spend authority then takes two heuristic steps and the unforgeability of ML-DSA. Counted alike, the two schemes tie, since ML-DSA's own reduction to Module-LWE and Module-SIS treats as an oracle the SHAKE that our circuit computes. [Drake, Khovratovich, Kudinov and Wagner](https://eprint.iacr.org/2025/055) discuss this tension, and design hash-based signatures that avoid it.

[The ML-DSA check](hidden-stock-signatures.md) uses [two extensions of the proof system](product-lane-signature-proof.md), a *bit lane* for Boolean circuits such as Keccak and a *product lane* for integer equations. Their round-by-round soundness is Theorem I in Appendix G of the standard-parts design, for the parameters and under the hypotheses there. Lemma X is stated for proofs without lanes, so we assume that it extends.

**Assumption (lanes).** Lemma X and its quantum form hold at rank 0 for A with ML-DSA checks, provided that round-by-round soundness and the correctness of the circuits cover the lanes, and that the verifier or the seal decides the lanes' claims.

A verifier that evaluates the lanes' constraints from compiled tables must tie those tables to the circuits that the digest fixes, as the start-up test in E.6 of the standard-parts design does.

This circuit computes Keccak, so the base design's key-derivation hash H2, which is built on Keccak, can serve only as a PRF and a collision-resistant hash. The results that treat it as an oracle, Theorem M(c, d) of B.3 and the privacy model M0, need it moved to another function. Our privacy argument below does not cover ML-DSA checks.

A signature built from hash trees would also need only two steps, given a bound on Forge for the concrete hash, and provided that it calls neither of those steps' oracles. Theorem 7 of [our 640-call hypertree signature](ladder-hypertree-signatures.md) gives such a bound when the corrupt devices are fixed in advance. It assumes a PRF and three properties of BLAKE3 that are specific to the scheme. For random functions, $2^{30}$ keys and $2^{64}$ messages each, Proposition 8 there makes the terms for those three properties [reach 1](../../code/signing/ladder-hypertree-signatures/counts/cover.out) at $2^{126.8}$ classical or $2^{62.4}$ quantum queries, below the last two rows of the table above. Adaptive corruption multiplies the bound by the number of devices. The hypertree's calls take their hash keys from the witness, so Lemma K′ does not cover them, and they would have to be kept apart from the proof system's in another way.

Sixteen hypertree signatures take 10,504 hash calls against A16's 5,544. [We compute](../../code/signing/flat-authority-proof/other_signatures.out) a proof of 102–113 kB, on a first code twice as long, so that it should take about twice as long to make. SLH-DSA-128s would take about 128,000 calls, at two for each of a signature's 3,999 SHA-256 compressions. That is four times what the largest hiding shape of this family holds. The circuit and the devices would then compute SHA-256, so the seal would need another hash.

### Why steps 2 and 3 stay apart

Steps 2 and 3 both idealize BLAKE3, so it is natural to ask for one model in which the signature's hash is an oracle throughout. But a proof cannot vouch for an oracle's answer that its verifier never looks at. The verifier would have to make the signature's query itself, and that query names the signer.

To make this exact, let $O'$ be a random oracle on the slice $K_1$, and let the devices' signing randomness be fresh outputs of H2, another oracle. Let $(P',V')$ be any proof system for the relation of A relative to $O'$, whose verifier makes at most $q$ queries. An *honest run* draws accounts, pinned blocks and a transaction from some distribution that does not depend on $O'$, has the devices sign, and runs $P'$ and then $V'$. It uses exactly $t$ signatures for each policy. Fix one of them, under a key $\mathrm{kd}$ that signs only the message $\mathrm{msg}$ in the run. Suppose that the device of $\mathrm{kd}$ would also approve a transaction drawn from a second such distribution, whose message $`\mathrm{msg}^*`$ is independent of the run and takes any one value with probability at most $p$. An input *holds* a key digest and a message if it has the form of the step $s$ of B.12 and ends in them.

**Proposition M (one oracle shows the signers).** Suppose that a classical attacker with the work of an honest run and one more Build makes $V'$ accept an unapproved spend with probability at most $e$. Then, except with probability $e+(q+1)p$, the verifier $V'$ of an honest run either rejects or queries an input that holds $(\mathrm{kd},\mathrm{msg})$.

*Proof.* Given the masks, the signer and the signature's verifier read the message in one query only. This is the step $s$, which holds $(\mathrm{kd},\mathrm{msg})$ after a prefix that depends on the signature. The attacker makes the keys of all the other signers itself, as an honest device would, and leaves the members who do not sign to honest devices. Keys at distinct paths are independent outputs of H2, so the accounts have their honest distribution. The policy of $\mathrm{kd}$ has $t-1$ leaked keys and is honest, and as its host the attacker holds every other secret of the run. The attacker builds the run's transaction, but gets the device of $\mathrm{kd}$ to approve and sign only $`\mathrm{msg}^*`$.

Let $O''$ be $O'$ with the answers at $(\mathrm{kd},\mathrm{msg})$ and $`(\mathrm{kd},\mathrm{msg}^*)`$ swapped, under every prefix. Given both messages, $O''$ is uniform too. The device's masks are fresh outputs of H2 under either message, so its signature is what an honest signer of $\mathrm{msg}$ computes under $O''$ from those masks. The attacker makes the other signatures and runs $P'$, all under $O''$. Together with $V'$ under $O''$, this is distributed as an honest run, and it is independent of $`\mathrm{msg}^*`$.

So with probability at least $1-(q+1)p$, we have $`\mathrm{msg}^*\ne\mathrm{msg}`$ and $V'$ under $O''$ asks no input that holds $`\mathrm{msg}^*`$. If it also accepts and asks no input that holds $(\mathrm{kd},\mathrm{msg})$, then it asks no swapped input, and accepts under $O'$ too. The policy of $\mathrm{kd}$ never approved $\mathrm{msg}$, so that has probability at most $e$. ∎

Anyone can run the verifier and watch its queries, so a complete and sound proof of this kind publishes the signers' public keys and their messages. Since the $m_k$ are public, a message shows its class and mask, and unless the verifier adds decoy queries their number shows how many keys signed each mask, which for one account is its threshold. For all the signers at once, if each meets the conditions on $\mathrm{kd}$, the error is multiplied by their number, at most $r$. [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show that no succinct argument in the random-oracle model proves every computation that calls the oracle. The proposition does not ask for succinctness, and is about this relation and this device. A different device could publish its own proof under a blinded key, at 16 kB and 330 hash calls in the seal per signature.

### What the assembler learns

In the base design, each party to a joint transaction hides its witness in a proof of its own. Here one party makes the only proof, and making a proof means knowing its witness.

**Proposition K (the prover knows the witness).** Work under $h[K_0]$, with the hypotheses of Theorem 1 on P and A. From the record of the classical oracle queries behind an accepted proof A, one can compute in the time of the extractor, for both inputs of every cell that it covers, a policy to which $`\mathrm{rk}_i`$ opens, its threshold $t$, and $t$ of its members' public keys with valid signatures, except with probability $\kappa_0+\mathrm{TD}+\mathrm{Col}$. With $a=2$, read $`\mathrm{rk}'_0`$ for $`\mathrm{rk}_0`$. For a cell that an honest wallet built, these are its policies and thresholds, and unless Forge occurs, those of the keys that are honest did sign.

*Proof.* Run the verifier and the extractor on the record, as in the proof of Theorem 1(2), and apply Lemma I′. The wallet's own openings of $`\mathrm{rk}_i`$ and of its policies are among the inputs that Col covers. ∎

We know three ways for parties to stay private from each other. They can each make a proof, as with $a=2$, but hiding their number then needs as many proofs in every transaction of that size as it could have parties. The proof can take a child, which costs every account one more heuristic step and an assumption on accumulation. Or they can run the prover jointly, so that nobody holds all its queries.

The leak to the assembler is serious. The witness holds no note, amount or nullifier key. But it holds $\mathrm{pol}$, a lasting name for the account, with its threshold and signatures that would convince anyone. As a co-payer, the assembler also sees its peers' nullifiers and any payments to itself, and can attach that name to them. If it withholds the transaction, it recognizes those notes when they are spent later. So a payee that assembles can link its customers forever, and it gets their names before it has shown a note of its own.

The peers also depend on the assembler's care. Its proving randomness, with the key that is mixed into it, opens A and so every peer's witness, and a copy of its session shows their names.

The budgets let a proposer probe how many signatures a party needs, which for one account is its threshold $t$, since a party refuses too small a budget before any approval. By varying the number of parties under the default budgets, it [tells apart](../../code/signing/flat-authority-proof/bits.out) $t=1$, 2, 3, 4, 5, 6–8 and 9–15. With freely chosen budgets it learns $t$ exactly.

### Privacy

The base design's Theorem P (C.4) says that the bytes sent by honest wallets show only a stated list of things. It is about a game (C.3) in which the adversary sends pairs of commands, and the challenger accepts a pair if the symbolic runs of its two sides send the same pattern of terms. For A we change the game as follows.

- **Commands.** ProveAu becomes ProveA, and names the $t$ signatures that it uses for each policy. Agree takes the assembler and the budgets as arguments, which enter the layout and so the nonces and the digest $V$ (E2 of C.10). Part names its signatures too, and sends the share to the assembler, who is the adversary or a host on an honest channel. Join takes the shares, those of the adversary's parties as strings, tests them and makes A. Merge makes a one-layer seal.
- **Rule X.** A Part whose assembler is the adversary needs what Delegate needs for Au: $\mathrm{aak}$, the signatures, the class, the mask and its cells' $`s_{\mathrm{rk}}`$. It sends them, and in reading (b) its signatures send $m$. An A that is delegated, or whose seed is open, needs the same for every share in it.
- **Seals.** A seal's randomness is shown. The seal is an open term in its members' bodies and wallet proofs, and Merge sends these whether or not it succeeds. The limit on released objects counts them.
- **Tests.** Whether a party's signatures fit its budget is a test on plaintext (Test 4). The test of a share is open on the adversary's strings. A share of the challenger's has the length of its party's budget, which is compared on plaintext with the budget that the assembler holds. Beyond that, its test passes exactly when $\mathrm{msg}$ matches by terms (Test 5).
- **Conditions.** Those on J, Arr, ranks and the tower, in E1, E3, E10 and E16, fall away. E15 covers shares, which are stored and sent with $\mathrm{msg}$. The fold is gone, so $\delta'=0$ in $\varepsilon(q)$, and $N$ is the larger number of leaves of P and A.

We assume that the circuit of A is complete, in that every witness of the relation extends to a satisfying assignment.

**Theorem P′ (privacy).** Let $r=16$ and $a=1$, and use the preimage-proof signature. Assume the hypotheses of Theorem P, with the hiding properties (PWI) and (U) of C.2 read for A, and that the circuit of A is complete. Against classical attackers, parts (a), (b) and (d) of Theorem P hold in the game above, with the same bounds and with $I_3$ read for the ledger with A. The leaks are those of C.5, with these changes.

- Joint sessions (L6) have two more leaks. The assembler learns of each peer what Table C2 gives a prover of Au, even if it aborts, and so does its delegate or anyone who holds its proof seed. And the peers learn whether each party's signatures fit its budget.
- Every proof under a seal counts as published, since the one-layer seal is not zero-knowledge.

Part (c), on someone who reads only the chain, becomes Theorem Pv of [the seal's ledger rules](../systems/seal-ledger-rules.md), with the leaks listed there. It assumes those rules, under which a seal lists its proofs in order of transaction id, drops none and reuses no older seal.

*Proof.* We follow C.6, and first redo the two lemmas of C.2 that concern Au.

*Simulation (Lemma P0).* A has no child and no accumulator, so Theorem C.1 of [unlinkable re-proofs](../zero-knowledge/unlinkable-reproofs.md) applies to it as it does to P. Proofs made with true randomness from witnesses for a root are within $\varepsilon(q)/2$ of draws from distributions that depend only on their statements. The simulator needs one public valid input. Fix a public spend key, three digests $m_k$ and one valid signature on the message of the empty mask. By the clause of Lemma I′ on the empty set, they give a witness with $\mathrm{cov}$ empty. With $`s^{*}`$ in the trapdoor branch, it is a witness for any root. Nobody honest holds that key, so Forge does not count it.

*Every payment fits (Lemma Fit).* We claim that once Tests 4 and 5 pass, the input to ProveA or Join is a witness. By the device checks, the refs of a mask are one shared account or at most four single accounts, and both inputs of each of its cells open under a ref. So a mask needs between 1 and 15 signatures, which are valid by S0 or by the host's test. Outside joint sessions there is one mask, of all cells, or the one cell of an attestation, and the converse of Lemma I′ gives a witness.

In a joint session the masks in the assembler's layout are disjoint intervals, and its budgets sum to at most 16. Suppose that each share passes its test. The clauses on counting relate a check to the one before it only where $\mathrm{nm}=0$, and so inside a share or among the copies at the end, which have $\mathrm{nw}=1$. Where $\mathrm{nm}=1$ they ask that the masks be disjoint, and the union of the masks is the set of cells with $\beta_i=1$. Inputs point only into their own share, so each word $u_j$ is the one that the test saw, and it is 0 for the copies. Hence the list that Join makes is a witness. A share of the adversary's is refused by a test on its own string and on sent values. For a share of the challenger's, suppose that its length passes and that $\mathrm{msg}$ matches by terms. Then the party and the assembler have the same $m_0$ and mask, and so the same $`\mathrm{rk}_i`$ in the mask, which the party opened in W2. The party's signatures are valid on $\mathrm{msg}$, and its pointers count from its own first check, so the real test passes. If the terms differ, the strings differ unless $\mathrm{col}$ occurs, and the real test fails at the comparison. The claims of Lemma Fit about P stand. What is new is that Part can be refused on private data, by the test of the budget, and EQ compares that success bit.

*The seven lemmas of C.6.* In Lemma ML, a session also holds shares, each written once by a Part or a Join. Lemma NI gains one channel. The budgets belong to a plan that the user loads, and in a joint session a peer can also make Join fail by the share that it sends. In Lemma Hr, the prover's randomness hashes a digest of the whole witness (A.1), so the name of a proof seed fixes the statement and all the shares. Equal names give equal lists, since the order of the list is a function of the named signatures: it reads the masks, the order of the refs and the order of key digests, which SYM lets a host use to order arguments. Lemmas U1, CC and CK do not mention Au. In Lemma VK, shares and witnesses of A take the place of witnesses of Au, and the test of the budget joins the wallet's tests.

*The steps.* No key is added, so steps 1 and 2 stand, and there are fewer proof seeds to count. In step 3, the claim above and the completeness of the circuit give the prover a satisfying assignment, and $\mathrm{ab}$ bounds its failure. Signatures that go to a host of the challenger's are put off until a sent value uses them, because their tests are answered by terms. A seal is a function of sent data, and needs no term.

In step 4, replace each released P or A whose seed is hidden by an output of the simulator, once for each name. The root of A is the term $\mathrm{sn}(b,Z)$, as for Au at rank 21, so it sends the same subterms. Take an account with $\mathrm{aak}$ hidden. By Rule X none of its shares went to the adversary, and none lies in an A that is delegated or has an open seed. So its shares were read only by provers that are now simulated and by tests that are answered by terms. Its threshold, keys, seats, signatures and $`s_{\mathrm{pol}}`$ now enter only names, the message of $\mathrm{pol}$ and tests on plaintext, among them that of the budget. The same argument covers a hidden $`s_{\mathrm{rk}}`$, and with it the class and the mask. This is the state that step 4 reaches in C.6.

Steps 5 to 9 read no proof. They need only that the masks $`s_{\mathrm{pol}}`$ and $`s_{\mathrm{rk}}`$, where hidden, are read by their commitments alone, which we have just shown. In step 8, a share that is sent holds $m_0$, an early digest that is sent as a serial, as with Delegate. In step 10, a share that is sent is a function of shown keys, signatures, the serial $m_0$ and plaintext. It is coupled as a delegate's witness is, by drawing the spend keys and the signing randomness from the shared source. The members' seats follow from their key digests, which $\mathrm{aak}$ sends together. This proves (a), and (d) follows since the steps use Build only through Lemma Hr and step 3.

For (b), the two readings agree until a nullifier of a closed account appears out of place in data that passes the rules. Return to the real game as in C.6, with device calls put off until a sent value uses them. A signature on $m_k$ is then made only when it, a share that holds it or an A that uses it is sent, and each of these sends $m$. So the nullifier stands under a sighash, or in a cell, that its account did not approve, which is $I_3$.

The leaks are read off the changes to the game: Rule X gives the first, the test of the budget the second, and the rule for seals the third. For (c), the challenger also runs the block provers. The proof of Theorem Pv applies step 4 to the wallet proofs of mined transactions, which (a) and (b) now cover. ∎

The theorem fixes in advance which keys are exposed, so it treats an account that joins one session under the adversary as having shown its policy's opening from the start. Lemma VK, that a viewing key does not show the quorum, then does not apply to that account. The term $I_3$ is the theft that Theorem 1 and the three heuristic steps bound.

**Corollary (two proofs).** Let $a=2$, with joint sessions of two parties. Let $\mu$ of C.2 also bound the probability of any one value under $`D_{\mathrm{sp}}`$, and of any one value of $`\mathrm{KH}_{\mathrm{rs}}(x,y)`$ for $`x\sim D_{\mathrm{rk}}`$ and any fixed $y$, which is a further assumption on BLAKE3. Read S0 for the throwaway key too. Then Theorem P′ holds without the two leaks in joint sessions, with $C(11n)$ in place of $C(10n)$. A delegate who makes the idle proof learns that the payer is alone.

*Proof.* In the game, Agree has no assembler or budgets, and Join goes. Part makes the party's proof and sends it to the peer, who tests it as the base design's joiner tests an Au (Test 5). ProveA also makes the idle proof. The published $`\mathrm{rk}_0`$ is an open term in $`\mathrm{rk}'_0`$ and $\mathrm{cs}$, as $`\mathrm{lk}_0`$ is in the gates. Sending it sends both, and each is a serial if its mask is hidden. We also let $`\mathrm{rk}'_0`$ send $`\mathrm{rk}_0`$. Where C.3 speaks of an unsent closed $\mathrm{rk}$, for cell 0 this means that $`\mathrm{rk}'_0`$ is unsent and closed. The mask of $\mathrm{cs}$ and the values of the idle check are closed by the builder's seed, and step 1 treats them as it treats the seeds of masks. The layout is in $V$, so that mask serves one $c_0$ (Lemma Hr). In Rule X, a Draft to the adversary needs the mask of $\mathrm{cs}$. So does an authority proof that is delegated or has an open seed, and the idle one also needs the values of its check.

Each party needs at most 15 signatures for its own proof, and the idle proof has a witness by Lemma I′ and S0. The peer's test at Draft, which is open on the adversary's strings and answered by terms and plaintext on the challenger's, gives it the opening of $`\mathrm{rk}_0`$ with the agreed $c_0$. So Lemma Fit holds, in joint sessions too, with no test on private data. A party sends its peer a proof whose root is a term in $s$, $c$, $M$ and $R$, the same for a lone payer and for two parties. For the simulator's public input, set $s=\mathrm{two}=\mathrm{all}=0$, and compute $`\mathrm{rk}_0`$ from any opening. After step 4, a hidden mask of $\mathrm{cs}$ is read by $\mathrm{cs}$ alone, and step 7(i) draws it with the other commitments, at most one more for each of $n$ builds. The idle key is read only by names.

Lemma U1 and step 8 use that an unsent $\mathrm{rk}$ takes any one value with small probability. Fix $y$ and a value, and let $E$ be the set of $x$ that $`\mathrm{KH}_{\mathrm{rs}}(\cdot,y)`$ maps to it. Then $`D_{\mathrm{rk}}(E)\le\mu`$, which is what step 8 and the first case of U1 need. For a real commitment with a uniform mask, Cauchy–Schwarz and the bound $S$ on $\chi^2$ give $E$ probability at most $\mu+\sqrt{\mu S}\le g'$. ∎

For a random function the largest set $E$, over all $y$ and all values, has [about 100 elements](../../code/signing/flat-authority-proof/bits.out), so this $\mu$ is about seven bits above the $2^{-256}$ of C.9.

On chain, A adds nothing to what the seal shows, but the rules for seals matter. Without them, a dropped proof could expose a failed attempt to pay, a reused seal could date a proof, and a free order could mark the proofs that a block prover received privately.

One leak of the base design narrows. There the proving time grows with the threshold (item 12 of C.5). A instead proves the same circuit for every quorum, and the host pads its own tests of signatures to $r$. Nothing pads the time to collect the signatures, or the rounds of a joint session. In the prototype, a 15-of-15 proof took longer than a single owner's in [9 of 20 comparisons](../../code/signing/flat-authority-proof/prototype/bench.out).

## 3. Costs

We [measured](../../code/signing/flat-authority-proof/prototype/bench.out) our prototype on one core of a Xeon Platinum 8375C, with an error of $2^{-132}$ per round. Times are medians, and proving includes the host's tests of the signatures and of the finished proof. Each $r$ has three [parameter sets](../../code/signing/flat-authority-proof/shapes.txt), f, m and s, which trade time for bytes by lengthening the first code, about 1.7 times at each step. Our headline figures are for A16 with f.

| Proof | Hash calls | Proving (s) | Size (kB) | Verifier's hash calls | Verifying (ms) |
|-|-|-|-|-|-|
| Au, one signer | 2,214 | 0.18 | 71 | 1,621 | 1.7 |
| A4, m and s | 1,476 | 0.11–0.16 | 63–68 | 1,473–1,572 | 0.7 |
| A8, f and m | 2,832 | 0.16–0.22 | 73–81 | 1,665–1,813 | 0.8 |
| **A16, f** | 5,544 | 0.33 | 90 | 2,022 | 0.9 |
| A16, m | 5,544 | 0.47 | 84 | 1,892 | 0.8 |
| A16, s | 5,544 | 0.72 | 79 | 1,799 | 0.8 |

Au's time grows with its work, to 0.33 s for two signers of three, 2.1 s for fifteen signers and 2.3 s to join eight parties. Eight signature checks cost about what Au's one check and one child do.

With its value proof of 43 kB, a one-cell payment uploads 133 kB against the base design's 114 kB, and takes 0.37 s to prove. With $a=2$ each authority proof has the same size and time as A16, so the proofs of a two-cell payment [come to](../../code/signing/flat-authority-proof/bits.out) 266 kB, against 176 kB with $a=1$ and 157 kB in the base design. From the table below, we estimate 15 to 22 ms more to seal the second proof. In a joint transaction of two parties with $a=1$, a share padded to the default budget holds eight signatures of 16 kB, about 130 kB in all, where the base design sends an Au of 71 kB.

Going to sixteen checks barely affects the seal, which pays for verifying a proof rather than for making it. A16's verifier makes a quarter more hash calls than Au's, but has no accumulator to decide. We [ran the one-layer seal](../../code/signing/flat-authority-proof/prototype/seal.out) of F.1 in the standard-parts design on 512 proofs, on the same core. Sizes are medians of three runs. Times are the best of the three, count grinding at its mean, and add the work done as a proof arrives to the work done once the list closes.

| Sealed, 512 of each | Seal (kB) | Sealing (ms each) | With a faster shape: seal (kB) | Sealing (ms each) |
|-|-|-|-|-|
| Au | 174 | 22 | 193 | 18 |
| A4, m | 172 | 17 | 192 | 13 |
| A8, m | 173 | 17 | 192 | 13 |
| **A16, f** | 173 | 22 | 194 | 15 |
| A16, m | 171 | 21 | 190 | 15 |
| A16, s | 171 | 22 | 190 | 16 |
| P and Au | 184 | 37 | 199 | 29 |
| **P and A16, f** | 186 | 35 | 207 | 27 |

The seal's programs for these proofs come from the compiler whose output the program test of F.6 there checks. That test covers shapes without the seeded pin, so for these pinned shapes clause (b) of H1 is untested.

[ML-DSA-87 costs more](../../code/signing/flat-authority-proof/prototype/mldsa.out). Sixteen checks take about 3 to 8 times as long as A16. The standard-parts design times seals over such proofs with three checks (F.4 there).

| ML-DSA-87 keys | Signature checks | Proving (s) | Size (kB) | Verifying (ms) |
|-|-|-|-|-|
| Shared matrix seed | 4 | 0.30 | 66 | 5 |
| Shared matrix seed | 16 | 0.90 | 89 | 12 |
| Own matrix, as in FIPS 204 | 4 | 0.57 | 87 | 5 |
| Own matrix, as in FIPS 204 | 16 | 2.5 | 105 | 16 |

**The Reed–Solomon bounds.** The round error, and so every bound of section 2, rests on our own coding results. The wallet proofs end in a *seeded pin*, an early answer that singles out one candidate for what the prover committed to, by Theorem 1 of [the page on the seeded pin](../short-proofs/seeded-polynomial-pin.md). The seal uses Lemma B3 of [the folding lemmas](../recursion/sampling-folding-encoding-lemmas.md), and the signature uses the lemmas of its page. Published bounds give a weaker guarantee for the same protocols. For the last level of A16's three sets, [we compute](../../code/signing/flat-authority-proof/published_bounds.out) 36.9 to 38.9 bits in the weakest round by unique decoding, and 38.2 to 39.1 up to the Johnson bound, within the 29 to 42 bits of B.13.

Without the seeded pin, the sets f, m and s take 104, 96 and 92 kB at the same round error and 6–7% more time, and their verifiers make from 2,269 down to 2,025 hash calls. Sized for unique decoding, a seal roughly doubles (F.4 of the standard-parts design).

All these sets for the preimage-proof signature meet the conditions on a hiding shape, so the lemma at the end of C.2 gives the properties (PWI) and (U) that Theorem P′ assumes, for a circuit whose wiring stays off the blocks of masks. A16 with f or m also meets hypothesis K6 of the quantum lemma (H.1 of the standard-parts design). The set s, and m without the pin, have longer codes than its last clause allows, which bears only on the extractor's time.

**Malleable seals.** A seal's last rounds read only public data. If it sends their grinding nonces, anyone can pick another nonce that passes, redo the remaining rounds, and so turn a valid seal into another for the same statement. The seal of F.1 in the standard-parts design avoids this by having the verifier take the least nonce, so that another ending passes only by a round error (Lemma N of F.2 there). Under a format that sends the nonces, no identifier of a transaction, cache, reward or test for duplicates may read the bytes of a seal. The theorems of section 2 read no proof's bytes, and hold either way.

## 4. Can a single owner pay less?

A single owner proves fifteen checks that it does not need. The verifier hardly notices, because the checks are $r$ copies of one constraint matrix. Treating them that way cuts its time on A16 [from 1.5 to 0.9 ms](../../code/signing/flat-authority-proof/prototype/bench.out). The prover pays for them all, and each sizable saving that we found gives something up.

- *Skip the idle work.* About three fifths of the prover's time go to committing, grinding and opening, which work on the masked table and do not shrink when checks repeat. The rest could, and the time would then show the threshold.
- *Allow one level of child.* A step with one check that verifies an A16 makes at least 459 + 2,022 hash calls, more than Au does. It adds a heuristic step and an assumption on accumulation, and again the time leaks.
- *Let $r$ depend on the number of cells, or publish a count of proofs.* Both are visible on chain, against our goals of [invisible custody](../../goals.md#z10) and [one anonymity set](../../goals.md#z27).
- *Stop at eight.* A8 costs about what Au does, but accounts with $t>8$ cannot spend.

## 5. Limits

With $a=1$ a transaction carries sixteen signatures in all, so the parties to a joint transaction share them, and one of them sees the others' policies. With $a=2$ it has at most two parties.

All of A waits for the last signature and for the block that $m_0$ hashes, since $m_0$ enters $M$. In a chain of authority proofs only the closing step does (C.8). So a post-dated or slow payment keeps its raw signatures until then, and whoever reads that session learns what a prover of A learns.

The privacy theorem is for classical attackers and the preimage-proof signature. For ML-DSA-87 keys with their own matrices, the standard-parts design treats a simpler relation, with one mask and up to four checks.
