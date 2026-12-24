# The AES proof signature on plain BLAKE3, for a few more hash calls

This page continues [our signature from AES-256](aes-proof-signature.md), which we call the main page. That signature is built to verify in about 200 *hash calls*, single compressions of the hash function, so that it is cheap to check inside another proof. The easiest way to keep the count low is to make each oracle query one BLAKE3 compression, keyed by data. We call that *suite C*. It needs an assumption of our own, that such calls act as a random oracle even under keys that the attacker chooses. Can we keep the count while using only BLAKE3's ordinary, unkeyed hash?

Very nearly. Whatever many inputs have in common goes in their first block, where it can be cached. The small numbers that tell them apart, such as a nonce or a position in a tree, go in the offset at which we read the output. The result is *suite P*, the suite of the main theorem. Signatures keep their length, and with first blocks cached the 7.1 kB signature verifies in about 201 hash calls, against 197 in suite C.

We specify suite P and prove that, with the hash modeled as ideal, it keeps the signature's bounds against classical and quantum forgers, though the quantum reduction takes more gates for its record. The classical theorems on hidden keys carry over too, for devices that send whole signatures, with a better bound for hiding. We then put the verifier in a circuit and the signer on a microcontroller. The claims about faults, one theorem and two sketches, carry over under two more rules for the device. The sketches are for a model of the device that our firmware does not meet, and faults can still give the key.

## The signature in brief

The public key $pk$ is the encryption of two fixed blocks under an AES-256 key $z$, and a signature on $m$ is a proof of knowledge of $z$. The signer derives $z$ and a second secret $z'$ from a seed. It expands $z'$ and its inputs into a *tape*, which supplies all its random choices.

The signer writes the intermediate values of AES, the *wires*, into the rows of a table. It pads each row from the tape to make a polynomial, and evaluates the rows at $N$ positions. Each *column* of values goes in one leaf of a Merkle tree. Four random entries, the *spares*, make each unopened column hard to guess, so leaves need no salt. The tree is binary for $h_t$ levels, and its root $rt$ hashes the remaining nodes, the *tops*, all at once.

The signer then answers a series of challenges, drawn from a hash chain. For some of them it must *grind*, that is, search for the least nonce that makes the hash pass a test. The last challenge names a set $J$ of $\ell$ columns to open. There are two parameter sets: *short*, with $(N,h_t,\ell)=(3328,7,15)$, and *fast*, with $(1024,6,20)$.

All this runs on a *device*, which holds the seed and takes requests from an untrusted *host*. Three 256-bit names recur. The constant $gid$ names the network and the parameter set, $sid$ is a digest of $(gid,pk,m)$, and $bid$ names the build of the device's firmware.

Other notation, and plain theorem numbers, are the main page's. Its supplements share one series of sections: S0 to S2 are in [the one on hidden keys and quantum proofs](aes-proof-signature-hiding.md), S3 to S5 in [the one on faults and circuits](aes-proof-signature-faults.md), S6 to S8 in [the one on quorums](aes-proof-signature-quorums.md), and S9 to S12 in [the one on the flat design and the device](aes-proof-signature-flat-design.md). Those sections work in suite C unless they say otherwise.

## S13. Suite P: whole calls of plain BLAKE3

### The idea

BLAKE3 reads an input of up to 1,024 bytes as a chain of 64-byte blocks, with one compression for each. Its output can be as long as we like. To make the output block at offset $a$, it runs the last compression with $a$ as a counter, so a distant block costs no more than the first.

Take a node of the Merkle tree. Its two children fill one block exactly. But our proof also wants the hash to say that this is a node, and which node, so that an attacker's guess is aimed at only one position. A first block can hold what all the nodes of a signature share, but there is no room left for the position. Adding a block for it would cost up to 105 more hash calls along the short set's 15 paths of seven nodes. So we put the position in the offset:

```
           first block          second block
input:     tag "node", sid      left child, right child
output:    the block at offset  level * 2^24 + position
```

The verifier compresses the first block once and keeps the resulting state. Each node then costs one hash call, as in suite C. Nonces work the same way. The signer absorbs a round's message once, and tries each nonce by reading the output at a different offset.

Each of these is a *whole call*, a standard BLAKE3 hash from start to finish, so any library that can seek in the output computes it. Keeping states is only an optimization.

### What we assume

Our proofs model the hash as an ideal extendable-output function (XOF). Each pair of an input and an offset gives an independent uniform block of 64 bytes, and reading a block is one query. Suite P drops the key but still sets the counter and reads 64 bytes, and [treating BLAKE3 this way is a heuristic](../systems/hash-modes.md). BLAKE3 aims at 128 bits of security, so a larger figure below describes only the model.

[Gunsing](https://eprint.iacr.org/2022/283) (Section 5.2) supports the model. Theorem 5 there gives indifferentiability from a random oracle when the block cipher is ideal and queries are classical, and the paper remarks that it adapts to BLAKE3's extendable output. The paper also shows that offsets must be treated as public, since anyone who knows an input and a full block of its output can compute the offset. Our offsets are positions, rounds, nonces and row numbers, and our proofs let the adversary know them all. Gunsing remarks that in use the counter behaves like a small extra input, and that is how we use it.

We do not compose our bounds with Gunsing's Theorem 5. For $Q$ queries its bound has a term of at least $3Q^2/2^{256}$, six times our collision term. Its simulator may query the XOF $2^{44}Q^2$ times when offsets are below $2^{32}$, and with that count our term $Q/2^{128}$ would [reach 1](../../code/signing/aes-proof-signature-blake3/quantum/oracle_terms.out) at $Q=2^{42}$. Composing would also take further argument, since [Chiesa and Orrù](https://eprint.iacr.org/2025/536) find that indifferentiability alone does not carry over the knowledge soundness or zero knowledge of a non-interactive argument (here, Theorem 4(b) and Proposition 1).

Suite P hashes its secrets as ordinary input, so their protection rests on the ideal-XOF model alone. As Gunsing remarks, BLAKE3's keyed mode is the preferred way to hash under a secret. Whole calls at the same offsets could derive keys and tapes in keyed mode, while the context string of key-derivation mode could separate the other roles. That would require a further assumption, that BLAKE3's three modes act as independent ideal XOFs. Other users of those modes would have to avoid the context strings, and never key a call by a seed or $z'$. Claims in which the adversary learns a seed, $z'$ or bits of them would also need keyed mode to be ideal under known or chosen keys. Our proofs do not cover this choice.

### Part 1. Bytes

Only the hash calls differ from the byte format of S1. Its fields, relations, table, steps 0 to 9, parameters, lengths and round errors all stay, and we use its ASCII names. A *word* has 64 bits. Relation `S` is the signature with a shown key, and `P5` is the one with a hidden key (Part 5).

The suite number `su` is 6. It enters the derivation of keys, so each suite has its own keys, and a network accepts one suite. There are four formats, whose numbers `fmt` are 80 more than in S1: 81 and 82 for the short and fast sets of `S`, and 83 and 84 for those of `P5`. Such numbers are labels, which the proofs need only to be distinct. The formats of [the signature's second form](aes-signature-residue-tail.md) start at 85.

**The call.** Every hash has the form

```
B[role](head; in; a) = unkeyed BLAKE3 of (tag || head || in), read from byte 64a on
tag                  = the ASCII string "LS-AES P <fmt> <role>", zero-padded to 32 bytes
```

`LS-AES` is the signature's name in tags and code. The format number is written in decimal, and is 0 for the roles `key` and `nu`. The `head` has 4 words, and we write `0` for four zero words. The input `in` is unpadded and has at most 120 words, and its length is fixed by the role, the format and the round. So the whole string has at most 1,024 bytes, and its first block is `(tag, head)`. The offset `a` is below $2^{32}$. A *digest* is the first 4 words read, and a *block* is the first 8.

**Keys, tape and tree.** Each result is a digest unless marked.

```
gid       = B[gid](0; net, su, id, N + k 2^16 + l 2^32 + eta 2^48,
                   g1 + g 2^16 + cap 2^32 + nz 2^48, ht, plain; 0)
(z, z')   = B[key](seed; net, su, idx; 0)                        a block; this is Gen
sid       = B[sid](gid; hs, m; 0)
P_r[0..d] = B[tape](z'; bid, gid, hs, m, req, noise, sec; 8r)    d + 1 words, for r < nr
leaf_p    = B[leaf](sid; P_0(p)..P_(nr-1)(p); p)
node(s,p) = B[node](sid; node(s-1,2p), node(s-1,2p+1); s 2^24 + p)
root      = B[root](sid; node(ht,0), node(ht,1), ..; 0)
```

As in S1, `hs` is the statement, `sec` is the secret key material, the wires overwrite their entries of the rows `P_r`, and `node(0,p)` is `leaf_p`. The tape comes straight from one call, so S1's intermediate key `kc` is gone. All `gid` in use must be distinct.

**Rounds.** Round `e` takes the chain's state `st`, a message `M` and a nonce `x` of `nb` bytes, with `x = 0` if `nb = 0`. Round 0 has `st = root` and `M = (gid, hs, m)`.

```
if M has more than 116 words:
    st = B[abs](0; st, M[0..115]; e), and drop these words from M
a  = e 2^26 + 4x
o  = B[round](0; st, M; a)                                       a block
challenge words: o_0, o_1, o_4..o_7, then the blocks at a + 1, a + 2 and a + 3
next st = o_0..o_3
```

The widths of the nonces, the test that makes a nonce *good* and the choice of the least good one are as in S1. Each pair `(e, x)` owns four blocks, as long as `x < 256^nb <= 2^24`. The verifier must check this range, since a nonce of $2^{24}$ or more would reach the offsets of a later round. It replays the signer's calls, and never uses the roles `key` or `tape`.

A format may have at most 30 tops, 64 coefficients in a row, 232 words in a message, 30 challenge words in a round, and 64 rounds. All four of ours are within these limits.

**Outer bytes of P5.** The commitment that hides the key (S1, part 9) uses these calls, with the output lengths given there.

```
nu       = B[nu](0; net, id; 0)
(s, rho) = B[der](0; gid, sigma, pk, m; 0)
req      = B[req](0; gid, sigma, rest, om; 0)
mu       = B[pin](0; gid, u; 0)
pad_i    = B[pad](0; s, i; 0)                                    a digest, for i < 5
w        = B[wrd](0; u, mu, c; 0)
```

The last two stand for the ledger's hash. A circuit computes them, so the proofs treat them as fixed functions outside the oracle. One oracle serves all the other roles.

**Reserved roles.** Four more roles have head `0` and put no bytes in a signature. Part 4 defines `app` and `appabs`. The role `cmp` is set aside for digests that a device compares and never sends, each taken from a fresh hasher with the number of the stage as its offset. The role `bid`, with format 0, is set aside for the hash of the firmware. We fix no lengths for these last two, and the limit of 120 words does not apply to them.

**Keeping states.** The device rules of S1 apply, with one addition, because a hasher's internal state is not an output of the oracle. The state after a first block whose head is `0`, or a `gid` fixed in the code, may be kept in a trusted table. Any other may be kept, once per role, only within one of the pieces into which S3 splits a run. A state that depends on `sid`, `z'`, the seed or `st` is never shown. If a device computes everything twice, in two *lanes*, each lane rebuilds such states from its own inputs, since one fault in a shared state would alter both.

**Cost.** The table gives [expected numbers](../../code/signing/aes-proof-signature/counts/nonces.out) of hash calls, with the means of suite C from S1 in parentheses. Constant first blocks are free, each first block that holds `sid` is counted once, and `gid` and `Gen` are left out.

| Format | Bytes | Hash calls to sign | Hash calls to verify |
|-|-|-|-|
| 81, short | 7,146 | 19,300 (19,100) | 201 (197) |
| 82, fast | 7,775 | 5,500 (5,400) | 222 (216) |
| 83, short with a hidden key | 8,909 | 19,100 (18,900) | 257 (251) |
| 84, fast with a hidden key | 9,458 | 9,700 (9,700) | 271 (265) |

With a hidden key, the outer bytes add 240 bytes and 8 hash calls to check. A standard library compresses the first block again at every call, which raises verification to about 327 hash calls for the short set and 359 for the fast one. [Runs](../../code/signing/aes-proof-signature/counts/calls.out) of [the reference code](../../code/shared/aes-signer) give these counts.

[A second implementation](../../code/signing/aes-proof-signature-blake3/second-implementation), which puts these calls into the Python code that we wrote from the text of S1, gives the reference's bytes on six test signatures. It does not compute the outer bytes.

### Part 2. Classical attackers

Theorem 3 considers a forger who makes $Q$ queries to the hash, counting the verifier's, and $q$ signing queries to $U$ keys. It bounds the forger's success by

```math
\mathrm{Adv}_U^{\mathrm{ow}}+Q\varepsilon+\delta_{\mathrm{col}}+\delta_{\mathrm{sim}},\qquad\delta_{\mathrm{col}}=\frac{Q^2+n_Sq(2Q+q)}{2^{257}},\qquad\delta_{\mathrm{sim}}=\frac{Q(U+q)+U^2}{2^{256}}+\frac{n_Sq^2}{2^{257}}.
```

The four terms are for inverting a public key, drawing a lucky challenge, finding a collision, and meeting one of the signer's secret inputs. Here $\varepsilon\le 2^{-128}$ is the error of a round, and $n_S$ bounds the addresses and the expected nonces of one signing.

The proof treats the hash as a random oracle on *points*. A point is an *address*, such as "leaf $p$", together with an input, and a nonce counts as input. The proof never uses how wide a point is, so we need only check that whole calls realize such points. These conditions suffice.

- **(W1) Points own disjoint blocks.** Two distinct points either hash different strings or read disjoint offsets. A position owns one block, a nonce owns a range that holds its whole challenge, and the verifier checks that each nonce is in range.
- **(W2) The address can be read off.** The role, format, round and position follow from the tag and the offset. The address fixes the input's length and every constant field. Tags are distinct for each suite, format and role. A string with any other tag, length, constant field or offset is not a point.
- **(W3) Secrets have a fixed place.** A point for keys or for a tape names its role, and holds the seed or $z'$ as its head.
- **(W4) The tree is headed by $sid$.** Leaves, nodes and the root read $sid$ in a first block whose other bytes are constant. The digests $gid$, $sid$ and $rt$ are read at offset 0.
- **(W5) Grinding is separate from the challenge.** The bits that a good nonce must make zero are disjoint from the bits of the challenge. Either may overlap the digest.
- **(W6) Other uses of the hash keep clear.** A network accepts one suite, and all $gid$ in use are distinct. The seed, $z$, $z'$, the tape and unopened columns enter no other hash whose output is shown, $bid$ included. Any hash of other data, by anyone, counts in $Q$. Where a circuit computes the hash as a fixed function, as for `pad`, `wrd` and the ledger, its inputs are not points.

Suite P satisfies the first five by its layout. The last is a condition on the surrounding system, and Part 4 says what it asks of our ledger.

The main page's Corollary extends Theorem 3 to (a) keys that also sign in the formats of other relations, and (b) an adversary who steals some of the seeds.

**Theorem 3W (on whole calls).** Take suite P with the hash ideal, assume (W1) to (W6), and let $Q$ count output blocks of 64 bytes. Then Theorem 3 and its Corollary hold under their own hypotheses, with the same bounds.

*Proof.* The blocks of an ideal XOF are independent and uniform, so by (W1) and (W2) the points form a random oracle. Reading a block is one query to the point that owns it, and the simulator programs an opened leaf by programming that leaf's block alone. It remains to see that wider points disturb none of the counts.

*Collisions.* The main proof gives each digest a *type*, the address that produces it. It calls the digest of a new point a *value*, except that in a round only a good nonce gives one. An input field that holds a digest is a *slot*. The event Col is that a new value equals an earlier value or slot of the same type. A whole call can have many slots, but the count needs only that no two digests of one query have the same type. The root reads $sid$ and $N/2^{h_t}$ tops, each with its own position and so its own type. A node reads $sid$ and two different children, and a leaf reads $sid$. A point of the chain reads only the point before it, which the format fixes. No point reads its own type.

So a new value can meet at most one digest of each earlier query, which gives $Q^2/2^{257}$. Two good nonces on one input give two values of one type, and Col counts them like any others. A signing query has one value of each type. Each equals a given string with probability at most $2^{-256}$ times the expected number of tries that it takes. So against another query a signing query costs at most $n_S2^{-256}$, as before. This gives $`\delta_{\mathrm{col}}`$.

*Reused subtrees.* A forger may put subtrees of earlier signatures, or even all their tops, under a new root. The proof reads a tree down from its root through the table of queried points, and erases whatever is missing or lies under another $sid$. Under the same $sid$, a signer's opened leaves are ordinary entries of the table. The simulator (Game 2) never enters the unopened ones, so they stay erased. Either way we are in case (B) of the main proof, a root that no signing query made. In case (A), unique preimages let a signer's root fix $sid$, and with it the parameter set, key and message. In Corollary (b), the trees of other seeds are ordinary entries too.

*Secret inputs.* A point that the adversary must not query either is a leaf, or holds a seed or $z'$ in the place that (W3) fixes. A query names one role, and for a leaf one position. So it aims at no more than $U$ seeds, or $U$ values of $z'$, or the spares of $q$ columns. This gives $`\delta_{\mathrm{sim}}`$. If a key also signs in a hidden-key format, the calls `der`, `req` and `pin` count as public queries, as Corollary (a) allows. ∎

The unit of $Q$ matters. If one query could return the blocks of all $2^{24}$ nonces of a round, the terms that come from the oracle would reach 1 at $2^{103.5}$ queries instead of $2^{127.5}$. We count blocks because BLAKE3 spends a compression on each.

Whole calls also improve a few things.

- A leaf is one address instead of three, so $n_S$ is about $2N$ plus the nonces tried. That is [below $2^{13.7}$](../../code/signing/aes-proof-signature/counts/nonces.out) in all four formats, where the main page allows $2^{15}$.
- The tape comes from one point that holds the whole request, so two requests cannot collide on the way to it. They can share a leaf's point only by agreeing on a whole column of 23 words, so the last term of $`\delta_{\mathrm{sim}}`$ falls to $Nq^2/2^{1473}$. At $U=2^{30}$ and $q=2^{94}$, the part of Proposition 1's bound that is free of $Q$ is then $2^{-196}$ for the ideal hash, against $2^{-54}$ in suite C.
- In suite P, Theorem 4(a), that a signature binds its key and message, needs only the collision resistance of the 32-byte plain hash. It uses just the root and $sid$, and $gid$ if the network is not fixed.

Corollary (b) gives the adversary seeds. Theorem 4(c), a weak form of the property that an unknown message cannot be signed again under another key, gives it $z'$. These two need nothing more of the hash, since a known secret is just part of a string.

Claim 1, on faults, needs more than this argument, since whole calls have hasher states, which a fault can alter. S3 adds [two rules](aes-proof-signature-faults.md#whole-hash-calls) for them. Under these it extends Theorem D, and the sketches of Theorems A and C, to suite P.

### Part 3. Quantum attackers

Theorems 5 and 6 treat a forger and a distinguisher who query the hash in superposition. Their proof in S2 does use the shape of the calls, so we redo the steps that change. Most become simpler, because a leaf or a tape is now one call instead of a chain.

**The setting.** We take suite P with a shown key, the short and fast sets, and messages of 256 bits. The game and the hypotheses are those of Theorem 3, with (W1) to (W6), except that the ideal XOF can be queried in superposition. Signers search the full range of each nonce, until Lemma R lifts that condition. The adversary makes $Q$ queries in $d_Q$ parallel layers, including the $n_V$ queries of the final verification. It also makes $q\le 2^{94}$ classical signing queries to $U\le 2^{30}$ keys.

We group the output into *cells*. A cell is the one block of a leaf, node, root or `abs` point, or the four blocks that a round's input has at one nonce. Cells are disjoint, and so independent. A query reads one cell, on an input of any length, and may be in superposition over tags. This covers a query for a single block, which is a query for its cell with the rest of the answer register in the uniform superposition. If a query could return $w$ cells, we would put $wQ$ for $Q$ at the same $d_Q$.

Everything else is *idle*: the strings that are not points, the calls for $gid$ and $sid$, and, after Step 1 below, those for keys and tapes. The proof treats idle calls as fixed functions, with no address and no slots, and needs no property of $sid$. The reduction answers them from an oracle of its own, and advantages against AES are relative to that oracle.

Let $2^{-g_e}$ be the probability that a nonce for round $e$ is good, so that $g_e$ is the number of ground bits up to $2^{-127}$ in every round but the last. Let $\mathrm{cap}$ be the most siblings that a signature may hold. Let $[\mathrm{abs}]$ be 1 if the set makes an `abs` call, and 0 otherwise. Only the fast set makes one. Its longest message has 140 words and the short set's has 115, while a call holds 116. We put

```math
\mathfrak{a}=2^6\ge 1+[\mathrm{abs}]+\sum_e2^{g_e/2},\qquad\mathfrak{l}=2^{11}\ge\ell(1+h_t)+\mathrm{cap}+2+\sum_e2^{g_e},
```

with sums over all rounds but the last. The first constant measures the cost of programming one signature's chain. The second counts the digests that a signature shows, weighted by grinding. The right sides come to 57 and 1,292 for the short set, and to 27 and 280 for the fast set. A key may sign in both sets, so the first sum takes the larger term of the two at each place, which gives 58.

**Theorem 5W (strong unforgeability on whole calls).** In this setting there is an inverter $\mathcal{I}$ that uses no key and runs the forger once. Let $`\mathrm{Ext}\le U\,\mathrm{Adv}_1^{\mathrm{ow}}(\mathcal{I})`$ be the probability that it finds a preimage of the forged public key. Then the forger's success satisfies

```math
\sqrt{\mathrm{Adv}}\le\sqrt{\mathrm{Ext}+\mathsf{f}+\mathsf{a}^2}+\mathsf{b},
```

where, with $c=6$ and $\varepsilon'=\varepsilon+q/2^{256}$,

```math
\mathsf{a}=\sqrt{c\,d_QQ\,\varepsilon'}+5\sqrt{Q^3/2^{256}}+\sqrt{\mathfrak{l}qQ/2^{256}},
```

```math
\mathsf{b}=2\sqrt{d_QQ/2^{256}}\,(\sqrt{U}+2+2\mathfrak{a}\sqrt{q}),\qquad\mathsf{f}=(\mathfrak{l}q^2+U^2+2n_V)/2^{256}.
```

The constant 6 comes from our Lemma S2.2. For $d_Q=Q$ one can use Theorem 2.4 of [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270) instead, which gives $c=10$.

**Theorem 6W (simulation on whole calls).** In this setting, give the adversary every AES key $z$. Theorem 6's simulator, which uses no key, programs $\ell$ cells for each signature. The adversary tells it from the real signers with advantage at most

```math
2\sqrt{d_QQ/2^{256}}\,(\sqrt{U}+1.01)+(2U^2+2^7q)/2^{256}.
```

No term exceeds its counterpart in S2, so the bounds of Theorems 5 and 6 hold for suite P as the main page states them. As in S2, they do not cover stolen seeds, hidden keys, faults or signing queries in superposition.

The proof takes three tools from S2.

- A *switch* changes the oracle on a set that each query hits with probability at most $\vartheta$. It costs $2\sqrt{d_QQ\vartheta}$, by the one-way-to-hiding theorem of [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904).
- Lemma S2.1 *programs* the oracle. Suppose that request $r$ reads it inside a set $`\mathcal{Z}_r`$, which fresh randomness fixes and which holds any given point with probability at most $p_Z$. Writing fresh values where the signer reads then costs $4\sqrt{d_QQqp_Z}$, plus the probability that a signer was there before.
- Lemma S2.2 is about [Zhandry](https://eprint.iacr.org/2018/276)'s *compressed oracle*, which records quantum queries in a database. It bounds how far one layer of queries can move that database toward a bad state. [Chung, Fehr, Huang and Liao](https://eprint.iacr.org/2020/1305) extend the compressed oracle to such layers, and Theorem 2.4 of [Don et al.](https://eprint.iacr.org/2022/270) adapts their Theorem 5.17 to one query at a time.

*Proof of Theorems 5W and 6W.* We follow the seven steps of S2, in the terms of suite P.

*Step 1: tapes.* Switch to private tables every string that starts with the tag for keys and a seed, or with a tape's tag, of any format, and a $z'$. We include all tails and all offsets. In the switched run nothing reads these heads, and a string names one role, so $\vartheta=U/2^{256}$. The tape's input holds the whole request in the clear, and its rows own disjoint blocks, so a new request has a fresh tape. We therefore need neither S2's switches inside the chain for the tape, nor its term for collisions there. From now on, all strings under these tags are idle.

*Step 2: leaves.* One use of Lemma S2.1 programs all the leaves. Let $`\mathcal{Z}_r`$ be the leaf cells, at any position $p$ and under any head, whose rows 0 to 7 equal the signer's values at $p$. These eight rows hold no wire, so the tape alone fixes $`\mathcal{Z}_r`$, and $p_Z=2^{-512}$.

*Step 3: simulation.* This is as in S2. The digests of the leaves are now fresh values, so by Theorem 2 we can draw the *view*, the messages and the opened columns, without the key.

*Step 4: hiding.* Switch the unopened leaves back to the oracle. To notice, a query must guess the 256 bits that the spares put in a column, and we want each guess to count against one signature only. Rows 8 to 14 see to that. Each consists of wires and $\ell$ random coefficients, so the view and the witness fix it. At a new request each is also uniform at any one position, because its constant coefficient comes from the tape. So some two signatures agree on these 448 bits at some position with probability at most $Nq^22^{-449}\le 2^{-249}$. Otherwise, rows 8 to 14 of a query single out at most one signature, whose spares the query must still guess. Hence $\vartheta\le 2^{-256}(1+q2^{-249})$.

This proves Theorem 6W. Its term in $2^7q$ covers searches that find no nonce, and the small probability of meeting a point where a signer was before.

*Step 5: nodes and chain.* We program level by level. For a node, $`\mathcal{Z}_r`$ is the set of cells whose children match, under any head, so $p_Z=2^{-512}$. For the root all the tops must match, so $p_Z$ is smaller. For an `abs` call or a round, $`\mathcal{Z}_r`$ is the set of cells, at all nonces, whose state is the signer's: $rt$ at first, and then the last digest that passed its test. If $g$ bits of that digest were ground, then $p_Z=2^{g-256}$. We treat the requests of both sets together, one `abs` call or round at a time, with the larger $p_Z$, and summing along the chain gives $\mathfrak{a}$. The signer's *table* of programmed cells holds a round's cells up to the least good nonce, and later nonces remain ordinary cells. The rest of the step is as in S2, and the signer now reads no key.

*Step 6: bad databases.* Now compress the oracle. A database is bad if an entry gives a lucky challenge, or outputs one of the signers' *labels*, the digests that S2 records from each signature. Whether a challenge is lucky depends on the entries that its slots lead back to. So Lemma S2.2 asks, for each queried point $`\mathfrak{p}_j`$, for a small set $`\mathcal{M}_j`$ such that an output outside it is the source of no slot.

Our root reads 16 or 26 tops, where a call of suite C has at most three slots. But no input has two slots that name the same address, and none names its own. So we take for $`\mathcal{M}_j`$ only the slots that name the address of $`\mathfrak{p}_j`$, which have density at most $Q/2^{256}$. The lemma then gives

```math
\sqrt{6d_QQ\varepsilon'}+\sqrt{12Q^3/2^{256}}.
```

Collisions, including those between two nonces of one input, raise the 12 to 18. For $d_Q=Q$, Theorem 2.4 of [Don et al.](https://eprint.iacr.org/2022/270) gives 20 in its place, and both are below $5^2$. A new label can meet at most one value or slot of each entry, so a signing query adds at most $\mathfrak{l}Q/2^{256}$ to the squared norm of the bad part. A round's ground bits, challenge and next state all lie in one cell, so by Fact 1 of S2 the lucky values of a cell have density at most $\varepsilon$. Together these give $\mathsf{a}$.

*Step 7: the forgery.* This is as in S2: we run the verifier, measure the database and read the forgery back through it. A state now leads back to an input and a nonce, so the nonces are read back too. Steps 6 and 7 use the fact that round 0 holds $(gid,pk,m)$ in the clear. ∎

**The oracle terms.** We call $\mathrm{Ext}$ the *key term* and the rest the *oracle terms*, and [evaluate them](../../code/signing/aes-proof-signature-blake3/quantum/oracle_terms.py) for $d_Q=Q$. With $U=2^{30}$ and $q=2^{94}$, the oracle terms of Theorem 5W reach 1/2 at $2^{62.2}$ queries and 1 at $2^{62.7}$, just as in suite C. With $c=10$ the exponents are 61.8 and 62.3.

The bound of Theorem 6W reaches 1 at $2^{126}$ queries for one key, and at $2^{112}$ for $2^{30}$ keys. Its constant term is $2^{-155}$ at $q=2^{94}$, however the requests fall on the keys. Suite C's is $2^{-71}$ if they fall evenly, and $2^{-41}$ if one key signs them all.

**The key term.** To simulate the oracle, the inverter reuses the circuits of S2. It holds a quantum record of the leaves, nodes and roots that have been queried. For each query it consults a classical table of the calls that verify the issued signatures, unless it has quantum random-access memory (QRAM) for that table. This time, whole calls carry some cost. Each recorded point now has the width of a root, 6,976 bits instead of 832, and a signature occupies 161 table entries instead of 232. A [gate-by-gate count](../../code/signing/aes-proof-signature-hiding/quantum/inverter_cost.py) shows that for $q=2^{94}$ the inverter adds

```math
Q\,(2^{19.1}Q+2^{17.6}q)\ \text{ gates},\qquad 2^{11.0}Q+2^{11.6}d_Q\ \text{ to the depth}.
```

With QRAM the term in $q$ vanishes, and $2^{11.6}$ falls to $2^{9.7}$. So the record takes seven times the gates of suite C's, at almost the same depth. It [holds](../../code/signing/aes-proof-signature-blake3/quantum/oracle_terms.out) 7,233 qubits for each query, before copies and work space, or $2^{75}$ in all at $Q=2^{62.2}$. At $q=2^{94}$ the table has about $2^{111}$ bits, and a QRAM must span them.

As in S2, we estimate the key term, heuristically, as $2U$ times gates times depth, divided by $2^{285}$. That divisor is the rounded cost of a search for an AES-256 key in Table 12 of [Jaques, Naehrig, Roetteler and Virdia](https://eprint.iacr.org/2019/1146), in [the version on arXiv](https://arxiv.org/abs/1910.01700). A query costs the adversary depth $2^{11}$, and its own gates are few beside the added ones. The *sequential* adversary makes its queries one after another. The *parallel* one has depth $2^{64}$, and so $2^{53}$ layers, and its oracle terms reach 1/2 at $Q=2^{71.4}$. Suite C's figures are in parentheses.

| Case | Sequential: key term at $Q=2^{62.2}$ | Whole bound reaches 1/2 | Parallel: key term at $Q=2^{71.4}$ | Whole bound reaches 1/2 |
|-|-:|-:|-:|-:|
| $U=1$, $q=2^{64}$, without QRAM | $2^{-64.5}$ ($2^{-65}$) | $2^{62.2}$ | $2^{-40}$ ($2^{-42}$) | $2^{71.4}$ |
| $U=2^{30}$, $q=2^{94}$, with QRAM | $2^{-36}$ ($2^{-39}$) | $2^{62.2}$ | $2^{-10}$ ($2^{-12}$) | $2^{71.4}$ |
| $U=2^{30}$, $q=2^{94}$, without QRAM | $2^{-5}$ (the same) | $2^{62.2}$ | vacuous | $2^{65.2}$ ($2^{65.1}$) |

Where the key term is small, the wider record raises it by as much as three bits. In the last row the cost of the table dominates, and the two suites nearly agree: the key term is $Q^2/2^{129.6}$ for the sequential adversary and $Q^2/2^{131.4}$ for the parallel one, and for the latter it determines the whole bound.

**Stopping a search early.** A device bounds its running time by giving up on a nonce after a fixed number of tries, and refusing to sign. The quantum theorems survive this, because whether it refuses is a public function of the signature that it would have sent.

**Lemma R (cut searches).** Take suite C or P. Let each round's search stop at a public bound on the nonce, fixed by $(bid,gid)$. Let $`p_{\perp}`$ be the largest probability of a refusal over all builds, and let a refusal show nothing else. Then the bound of Theorem 6 holds for a simulator that is also given each request's bounds, programs as for full searches, and then withholds the signature if a nonce is too large. Theorem 5 holds, in the general form of S2 for suite C and as Theorem 5W for suite P, with $\mathfrak{a}$ replaced by any number that exceeds the sum in its definition by at least $`16\sqrt{p_{\perp}}`$.

*Proof.* This signer is the full signer, followed by a public test on its nonces. That gives Theorem 6, and steps 1 to 5 of Theorem 5. Next, switch the tables of the withheld signatures back to the oracle. Withholding depends only on which programmed round cells pass their tests. So in the switched run, each point of such a table holds a column, digest or passing state that nothing has read. A point's address names its round, so it meets one state of each table. A state that a later point reads comes from a round before the last, whose test a nonce passes with probability at least $2^{-10}$, and it is independent of the later searches. So $`\vartheta\le p_{\perp}q\,2^{10-256}`$, and the switch costs as much as adding $`16\sqrt{p_{\perp}}`$ to $\mathfrak{a}$. It covers the final verification, which is among the $Q$ queries. Withheld signatures now have no table and no labels, so steps 6 and 7 stand. ∎

The sum is at most 58 in suite P, and about 95 in suite C. So the value $\mathfrak{a}=2^7$ behind the main page's Theorem 5 serves for every $`p_{\perp}`$, and Theorem 5W's $2^6$ serves for $`p_{\perp}\le 0.14`$. Our device [refuses](../../code/signing/aes-proof-signature/counts/nonces.out) with probability $2^{-39.4}$ in the short set and $2^{-41.7}$ in the fast set.

### Part 4. Inside a recursive step

[The recursive design](../systems/recursive-design.md) checks sums and signatures inside hash-based proofs that anyone can merge. Each of its proofs is a *step*, and S4 puts the verifier of suite C inside one. A step's circuit for a compression takes the chaining value, counter, length and flags as inputs, so it already computes whole calls. A first block whose head is 0 or $gid$ gives a constant state. The leaves, the nodes and the root each need one hash call per signature for theirs. Offsets are linear in the nonces and in the bits of the positions.

The circuit checks S4's relaxed verifier, $`\mathrm{Ver}^{*}`$. This has no cap on siblings or rule on length, and takes a separate path for each column. It is also given the values that the ordinary verifier derives, and checks them. In suite C it lets a searched nonce be any word. Here it must check that each nonce is below `256^nb`, to keep (W1).

To share field arithmetic among the $`\hat{g}<64`$ signatures of a step, the host continues them all with further rounds on common challenges. S4 calls these rounds the *appendix*. Their state starts at `gid`, and round `e` hashes its message as follows, where `<g>` is $\hat{g}$ in decimal and the tags hold the format of the step's signatures. The circuit checks that the nonce `x` is below $2^{24}$.

```
for i = 0, 1, .. while M has more than 116 words:
    st = B[appabs <g>](0; st, M[0..115]; e 2^26 + i), and drop these words from M
output block f = B[app <g>](0; st, M; e 2^26 + f 2^24 + x)       for f < 4
next st = the first 4 words of output block 0
```

In S4, Lemma S4.1 says that signatures on new messages cannot be forged for $`\mathrm{Ver}^{*}`$ either. Lemma S4.2 says that the circuit is unlikely to hold unless every signature passes $`\mathrm{Ver}^{*}`$. For the two sets with a shown key, Corollary S4.3 gives the circuit the bound of Theorem 3.

**Lemmas S4.1 and S4.2 (on suite P).** Add the roles `app` and `appabs` to the ideal XOF, assume (W1) to (W6), and let $Q$ count blocks. Then Lemmas S4.1 and S4.2 and Corollary S4.3 hold for suite P, against classical attackers.

*Proof.* The proof of Lemma S4.1 uses Games 1 and 2, Col, Luck and the reading of the tree from its root, all of which Part 2 carries over to whole calls. It also needs each nonce to be a point of its own, and the range check gives that by (W1).

Lemma S4.2 needs care in the count of collisions, since a whole call holds many digests. We count by types, as in Part 2, and give a digest of the appendix the type of its role, $\hat{g}$, round and place in the round. The appendix begins by absorbing the last state $st_i$ of each signature, and one whole call can hold several of them, all of one type. We count only one as a slot: the first that is not yet a value when the point is queried. If it later becomes a value, that is the event Col. If it never does, the circuit never holds on that chain, whatever happens to the others. A digest that a signer tried and discarded is not a value, and by the proof of Lemma S4.1 it lies in no accepted signature. A state split between two points belongs to the later one, once that point's incoming state has been read back. So each query again has at most one slot of a type. A pair of queries costs $2^{-256}$, which is within the collision term of Lemma S4.2, and $`\delta_{\mathrm{col}}`$ and the Corollary stand. ∎

Inside a step the circuit computes the hash, so security there rests on the random-oracle heuristic (S4).

**Other users of the hash.** (W6) asks that the rest of the system avoid our points. Under suite P, the points are unkeyed strings beginning with `LS-AES P`. The ledger's tags carry a separate prefix, while the recursive proofs hash in keyed and key-derivation modes. Inside a circuit, every other unkeyed hash of a string chosen by an outsider from its first byte must rule out that prefix. That the hashing of fixed files, transaction ids and wallet code meets (W6) is assumed.

One user needs a special rule. The *hash signer* is [our 29 kB variant of SPHINCS+C](recursive-hash-signer.md), and its first block is a key's public parameter followed by a constant. That parameter can be any string, even one of our tags. So we declare that a string whose head is that constant is not a point. The constant is neither zero nor a $gid$, so this matters only if it equals a $sid$, a seed or a $z'$. That adds $(Q+q+2U)/2^{256}$ to the classical bounds.

For quantum queries, redraw $sid$ wherever it equals the constant. Switch the adversary's oracle to the redrawn one on histories in which no request has met such a point, with $\vartheta=2^{-256}$, and flag a request that does. A seed or a $z'$ equals the constant with probability at most $2U/2^{256}$. Part 3 needs no property of $sid$, so outside these events its proofs stand. In Theorem 5W this adds $2\sqrt{d_QQ/2^{256}}$ to $\mathsf{b}$ and $(q+2U)/2^{256}$ to $\mathsf{f}$, which [changes none of its figures](../../code/signing/aes-proof-signature-blake3/quantum/oracle_terms.out). For Theorem 6W, stop both games at the first request whose $sid$ is the constant. The proof holds for the stopped games, and the same switch and flag bound the probability that the real one stops. So 1.01 becomes 2.01, and $(q+2U)/2^{256}$ is added. For one key the bound then reaches 1 at $2^{125.4}$ queries instead of $2^{126}$.

**Cost.** A step of the recursive design's 81 kB variant has room for 3,903 hash calls, and one signature of the hash signer takes [1,663](../../code/signing/recursive-hash-signer/signer.out). [Our circuit](../../code/signing/aes-proof-signature-blake3/circuit-p) takes the following.

| Set | Hash calls for one signature (suite C) | Mean for each further one | Signatures in a step |
|-|-|-|-|
| Short | 240 (235) | 219 | 17 |
| Fast | 271 (264) | 250 | 15 |
| Short with a hidden key | 312 (307) | 289 | 13 |
| Fast with a hidden key | 328 (323) | 305 | 12 |

One short signature also takes 2,042 constraints for products and inner products, and 873 linear ones. The last column is for a step that verifies no other proof and gives all its signatures one appendix. [We compute it](../../code/signing/aes-proof-signature-faults/circuit/steps.out) as in S4, with six more calls for each signature to find its key among the *seats*, the positions in the account's list of keys.

The gain shows in shared accounts. The last step of a wallet proof, S4's *release step*, has room for one signature of the hash signer, and leaves 1,679 hash calls for signatures and their seats. Seven short signatures take 1,596 of these, and six fast ones 1,559. So either fits, and mergeable proofs and block proofs keep their sizes of 81 kB and 60 kB. [A layout of the design's circuits](../../code/signing/aes-signature-residue-tail/steps/steps.out) with these checks counts a few calls fewer and agrees on what fits: the release step takes 3,818 or 3,773 of its 3,903 calls, and one more signature does not fit. If the devices' replies reach one host together, up to seven signers with the short set then need one step after approval and 8 to 16 need three, as S4 counts for suite C. With the hash signer, 16 signers need 16 steps.

The circuits hold one parameter set, so this signature then serves every account, including those with one signer, whose step has the same size as before. One signature satisfies every seat that holds its key, so signers are distinct only because enrollment refuses repeated keys (S5). That the circuit expresses $`\mathrm{Ver}^{*}`$ is tested, on honest, altered and forged signatures, and is not proved. S5 says what Lean proves of the tie between the checks and their seats, for the fast set and trusting a compiled check of the circuit files, and what hiding assumes of these circuits.

### Part 5. Hidden keys

In relation `P5`, the signature does not show $pk$. The host commits to the key as $(\mathsf{u},\mathsf{w})$, the `u` and `c` of Part 1, and proves separately, in the *link*, that the commitment holds an enrolled key. The device signs under the commitment. This allows [signing and proving in either order](../../goals.md#r6). The link takes 10 hash calls, as in suite C. It does not check how its witness was derived from the host's secret, so a malicious host may choose the seed and the mask of the commitment freely.

For suite C and against classical attackers, Theorem 7 (in S0) proves that this is unforgeable and hides the key. Theorems S, T and UL (in S6) extend it to stolen seeds, and to theft and privacy in a ledger that keeps the signatures on chain. All four carry over to formats 83 and 84, and hiding improves, because the tape is one call.

For the oracle $H$ we take the XOF on the tags `key`, `gid`, `sid`, `tape`, `leaf`, `node`, `root`, `abs`, `round`, `nu`, `der`, `req` and `pin`. On all other strings, those of `pad` and `wrd` among them, we take BLAKE3 as a fixed function $h$ independent of $H$. That is a heuristic, since only the tag separates them. Theorems T and UL are for mode K of S6, whose circuits check the hash signer. For these two, the rule of Part 4 applies: a string whose head is the hash signer's constant $`\mathsf{c}_0`$ belongs to $h$, whatever its tag. The host's secret $r$ is `sigma` in the bytes, and $\mathsf{s},\mathsf{k},\mathsf{n},\mathsf{h}$ and $\mathsf{o}$ are `s`, `rho`, `nu`, `mu` and `w`. The mask is $\mathsf{g}$, we call $\mathsf{u}$ the *pin*, and $F$ is the map from $z$ to $pk$. The call `der` must name the parameter set, which both its tag and $gid$ do. A *request* consists of the key's index, $bid$, $m$, $r$, `rest`, `om` and the noise.

**Theorem 7P (hidden keys on suite P).** Take suite P with $H$ ideal and $h$ independent of it, and a classical adversary. Assume (W1) to (W6), let $Q$ count blocks of 64 bytes, including the calls `nu`, `der`, `req` and `pin` of signers and verifiers, and take $n_S$ over formats 81 to 84. Let commitments be accepted in one format, 83 or 84, and let devices send whole signatures, not the short reply of S6. For a hidden key, the build hypothesis says that $(bid,gid)$ determines the map from the statement, the witness, $m$, the tape and $H$ to the output. As on the main page, that map is the signer, for some fixed way of reading the tape under which it is uniform, and $m$ is read once.

(a) Theorem 7(a), Theorem S and Theorem T hold under their other hypotheses, with the same bounds, except that Theorem T's gains $(Q+q+2U)/2^{256}$.

(b) Theorems 7(b) and UL hold under their other hypotheses, with `pad` a pseudorandom generator, with $`\delta_{\mathrm{sim}}`$ in place of $`2\delta_{\mathrm{sim}}`$, and with build names of the adversary's choice, so that the term of Theorem UL in $n_B$ drops out. In Theorem UL the adversary picks seeds other than $`\mathsf{c}_0`$. In (b), $Q$ need not count the honest parties' calls that hold a secret $r$.

*Proof.* The four new roles are points in the sense of (W1) and (W2). The results of `der`, `req` and `pin` lie in the block at offset 0, and `nu` owns three blocks. Formats 83 and 84 have $(N,h_t)=(3072,7)$ and $(1536,6)$, and are within the limits of Part 1, with 24 tops, at most 36 coefficients in a row, 216 words in a message and 26 challenge words in a round. Their spares fill entry 0 of rows 0 to 3, so a leaf holds 256 bits of them.

*Binding.* The constant $\mathsf{n}$ is read from three fixed blocks of $H$, so it is uniform and independent of $\mathsf{pad}$, and the first half of Lemma 5 fails with probability at most $2^{-129}$. The checksum $\mathsf{h}$ is one block, at a point that holds $gid$ and all of $\mathsf{u}$. When that point is first queried, $\mathsf{u}$ is fixed and $\mathsf{h}$ is uniform, so the second half fails there with probability at most $2^{-128}$. No chain has to be read back, and no collision enters. At most $Q+q$ such points are queried. Exclude both failures.

(a) A request's calls `der`, `req` and `pin` are public queries, and they give its statement $(\mathsf{w},\mathsf{h})$ and $\mathsf{k}$ from $pk$ and the request alone. The statement is true, with witness $(z,\mathsf{k})$. The tape's point holds $bid$, $gid$, the statement, $m$, `req`, the noise and the witness in the clear, and by the build hypothesis these determine the reply. So we call a signing query new if it differs from the key's earlier ones in $(bid,gid,\mathsf{w},\mathsf{h},m,\mathsf{req},\text{noise},\mathsf{k})$. It then has a fresh tape, and the simulator can tell without $z$. Games 1 and 2 and the events Col and Luck are those of Part 2, whose counts use only the shape of the tree and the chain. Both $sid$ and round 0 read the statement and $m$ in the clear.

Let $`\mathsf{u}^{*}`$ be the pin that the forgery's $(\mathsf{s},\mathsf{g})$ gives. Suppose that the forgery's $sid$ is that of a signing query to a key $j$. Outside Col the two then have the same $gid$, statement and message. The witness $(z_j,\mathsf{k})$ of that query and the forgery's link witness are for the same $\mathsf{w}$, with the $\mathsf{h}$ of $`\mathsf{u}^{*}`$, so Lemma 5 gives $F(z_j)=pk_i$.

For Theorem 7(a) we split on the root. If it is the root of a signing query in the forgery's format, that query returned a signature, since a refused one enters no leaf and nothing verifies under its root. The root reads $sid$ by (W4), so a key equal to $pk_i$ signed $m$, which is no win. Otherwise we are in case (B), even if the $sid$ is that of a signing query. The extractor gives $`(z^{*},\mathsf{k}^{*})`$, and Lemma 5 gives $`F(z^{*})=pk_i`$.

Theorem S splits on $sid$. If another key was asked to sign under it, that key is a preimage of $pk_i$, as above. If none was, the root is that of no signing query and we extract. For a forgery that shows $pk_i$, the statement takes the place of Lemma 5. That proof then concludes as it stands. For stolen seeds the costs are those of Corollary (b), which Part 2 carries over.

In mode K, nodes verify the attached signatures directly, and no circuit runs the verifier of Part 4. What the circuits do compute are fixed functions, whose inputs are not points by (W6) and the rule for $`\mathsf{c}_0`$. So no circuit computes $H$, as in suite C. The proof of Theorem T then uses Theorem S and the collision resistance of $h$, which covers `wrd`. The rule removes a point that these proofs use only if $`\mathsf{c}_0`$ is a $sid$, a $z'$ or a seed. Exclude the first two along with the other events. At most $Q+q$ points give a $sid$, and at most $U$ give the $z'$ of a seat's key from a seed other than $`\mathsf{c}_0`$, so this costs $(Q+q+U)/2^{256}$ however the seeds are drawn. A seed equal to $`\mathsf{c}_0`$ matters only for the master seed whose keys are being simulated. It can be seen in the run, so it joins that master's events $E_i$, and under uniform seeds it adds $2^{-256}$ for each key.

(b) The adversary knows the seeds, and so $z$ and $z'$. Take the $n$ secrets $r$ and the $q$ distinct requests of Theorem 7(b). Answer privately every `der` and `req` point that holds one of the $r$, and the tape's point of each request, and treat the leaves as Game 2 does. In this game nothing that the adversary sees depends on an $r$ or on a digest `req`. Each $(\mathsf{s},\mathsf{k})$ is uniform, and `req` is uniform and new for each new $(r,\mathsf{rest},\mathsf{om})$. The game agrees with the real one unless one of the following happens.

- Two of the $r$ are equal, with probability at most $n^2/2^{257}$.
- Two requests have the same tape's point. If they differ in $bid$ or the noise their strings differ, whatever the names are. Otherwise they differ in $(r,\mathsf{rest},\mathsf{om})$, since each $r$ belongs to one signer and one $m$, and their digests `req` must collide. That costs at most $q^2/2^{257}$.
- Two requests have the same leaf's point, and so agree on a column of 27 uniform words. That costs at most $Nq^2/2^{1729}$.
- The adversary queries a private point. A query names one role. It must hold one of $n$ values of $r$, or one of $q$ values of `req`, or the spares of one of $q$ columns at its position, which by Theorem 2(b) are uniform even given the witness. That costs at most $(n+q)/2^{256}$ for each query.
- In Theorem UL, a request's $z'$ or $sid$ equals $`\mathsf{c}_0`$. Each is read from a point of $H$, since neither a seed nor $gid$ is $`\mathsf{c}_0`$. A query of the adversary in the role `key` or `sid` aims at no private point, and costs $2^{-256}$ here instead. The signers add two such points for each request, at a cost of $2q/2^{256}$.

The adversary's queries cost at most $Q(n+q)/2^{256}$ in all, and the whole sum is at most $`\delta_{\mathrm{sim}}`$ with $n$ for $U$, since $n_S\ge 6$. Now each request has a fresh tape, so Theorem 2(a) draws its view from the statement, and this is the simulator of Theorem 7(b). With those events bounded, the game answers the adversary from the public table and draws each tape afresh. So $\mathsf{s}$ and $\mathsf{k}$ are used only in their commitment, and the two replacements in the proof of Theorem 7(b) make $\mathsf{u}$ and then $\mathsf{w}$ uniform, with $\mathsf{h}$ read from $H$ throughout. The argument never uses how the seeds were drawn. So it serves Theorem UL, whose proof applies it to each of the two signers. ∎

As the theorem counts them, a request adds up to three calls to $Q$, so at $q=2^{94}$ the oracle terms of Theorems 7(a) and S [start from](../../code/signing/aes-proof-signature-blake3/quantum/oracle_terms.out) $7q/2^{128}=2^{-31.2}$. For these two theorems the signers' calls may count in $n_S$ instead, as in S0. They are not challenge points and lie in roles that hold no private point, and the term $q/2^{128}$ pays for their pins. The constant term is then $2^{-34}$, as in suite C. Either way the oracle terms reach 1/2 at $Q=2^{125.9}$.

In suite C, the tape's key comes from a chain of calls, and the factor 2, the limit $q\le 2^{128}$ and the conditions on build names pay for that chain. The gain in (b) lies mostly in those conditions. If each of $2^{94}$ requests has a commitment of its own, the term $10n/2^{128}=2^{-30.7}$ exceeds even $`2\delta_{\mathrm{sim}}`$ for every $Q$ up to $2^{128}$.

Since $\mathsf{h}$ is now a single call, the second half of Lemma 5 also holds against quantum queries. For a good $\mathsf{n}$, each pin has an independent uniform $\mathsf{h}$ with a bad set of density at most $2^{-128}$, and the search bound quoted in S6 gives $8(Q+1)^2/2^{128}$. There $Q$ counts every call of `pin`, so the bound is void once the signers have made $2^{62.5}$ of them.

The signers' calls are classical, though, and cost less. Redraw $\mathsf{h}$ outside its bad set wherever it falls inside. The redrawn oracle is independent of the set of pins at which it changed. As in step 4 of S2, switch the queries of the adversary and the verifier to it only on histories in which no request has met such a pin, so that $\vartheta=2^{-128}$. In the switched game some request meets one with probability at most $q2^{-128}$, and otherwise the verifier reads a good $\mathsf{h}$. A switch also bounds the change in the square root of a probability. So with $Q$ counting only those queries, the bound is $(\sqrt{q}+2\sqrt{d_QQ})^2/2^{128}$, whose constant term is $2^{-34}$ at $q=2^{94}$. Unforgeability and hiding for hidden keys against quantum queries are open, as in suite C.

### Part 6. The device

[The signer for formats 81 and 82](../../code/signing/aes-proof-signature-blake3/device) runs on an emulated Cortex-M4, alone or in [the wallet firmware](../../code/shared/device-shell) of S11. It computes every signature in two lanes and refuses if they differ, which S3 calls schedule S⁻. It can also run a *known-answer test*, a small signing on fixed inputs. On [four test vectors and 24 other inputs](../../code/signing/aes-proof-signature-blake3/device/run.out), its signatures equal those of the reference code on a standard hash library.

Whole calls cost almost nothing on the device, because a leaf is still three compressions and a node is still one. The table gives millions of cycles, with the long nonce searches computed from the cost of one try.

| | Short | Fast |
|-|-|-|
| [Signer alone](../../code/signing/aes-proof-signature-blake3/device/run.out), without the long searches (suite C) | 74.1 (73.7) | 38.1 (37.8) |
| Signer alone, mean (suite C) | 88.2 (86.9) | 41.0 (40.6) |
| [Wallet firmware](../../code/signing/aes-proof-signature-blake3/device/whole.out) from boot to exit, mean | 110 | 63 |
| The same, without the known-answer test | 95 | 48 |
| Wallet firmware, 99th percentile | 150 | 72 |
| Wallet firmware, with searches run to their bounds | about 490 | about 140 |

At an assumed 64 MHz with a 12% margin, the wallet's means [come to](../../code/signing/aes-proof-signature-blake3/device/whole.out) 1.9 and 1.1 seconds, and slow flash adds about a third. It is linked into 23.7 or 25.0 kB of RAM and 92 kB of flash. The hash signer takes [317 million cycles](../../code/systems/recursive-design-specification/firmware.out) in the same wallet. The firmware derives $bid$ by a chain of keyed calls over its own code, in place of the role `bid`, so that one digest lies outside the model of suite P.

**Checks against faults.** A device may mix optional randomness, the *noise*, into its tape. Several attacks below need a *replay*, which is the same request with the same noise, as when the generator is dead or the host controls it.

Computing twice is no defense against a lasting fault that hits both lanes alike: a bit of flash that changes after the code is hashed, a stuck bit in the stack, or an instruction that is skipped at every execution (S11). A skip in a nonce search can change $J$ on the same tape, and one in the handling of the inputs can change the message or drop $bid$ or the noise from the tape. So this firmware hashes its code again late in the run, tests its stack, and does the last search with two different routines. Before sending, it rechecks the message, the key and that the nonces are least. Its known-answer test uses nonzero, non-adjacent inputs. The firmware of suite C has neither those inputs nor the check of the message, and [five lasting skips](../../code/signing/aes-proof-signature-flat-design/faults/sweeps.out) make it sign another message.

**Faults that still give the key.** Even so, the firmware is not safe against faults. We inject them in the emulator, on the fast set, [in the wallet](../../code/signing/aes-proof-signature-blake3/device/wallet_faults.sh) and [in a minimal frame](../../code/signing/aes-proof-signature-blake3/device/faults.sh) around the signer. As in S11, a run *exposes the secret* if linear algebra on the opened columns recovers some of the wires. The last two rows are controls, with defenses removed.

| Fault | Runs that expose the secret, [in the wallet](../../code/signing/aes-proof-signature-blake3/device/wallet_faults.out) | [In the frame](../../code/signing/aes-proof-signature-blake3/device/faults.out) |
|-|-|-|
| One random skip or flipped bit | 0 of 600 | 0 of 200 |
| One fault aimed at the control code | 0 of 5,170 | 0 of 200 |
| A changed bit of flash | 0 of 300 | 0 of 100 |
| A stuck bit of memory | 0 of 150 | 0 of 100 |
| The same fault in both lanes, and a replay | 64 of 200 | 24 of 100 |
| One random fault, with all comparisons removed | 19 of 100 | 25 of 100 |
| Two builds on one seed, with the code left out of $bid$ | 6 of 10 | 6 of 10 |

With the code in $bid$, two builds gave no key. In the wallet, 36 faults in the control code garbled the reply and 18 gave another valid signature on the same message, with no secret in the reply. Four others wrote secret bytes over the screen. A fault that halts the device can leave secrets in its RAM, as 44 of the 600 random faults did. Since the shell handles the message once, a fault in it can produce a valid signature on another message. None of the 600 did, but one in [the same test](../../code/signing/aes-signature-residue-tail/device/wallet_faults.out) on the signature's second form did.

With every check in place, three attacks succeed.

1. **Two equal faults.** The lanes agree, so the device can be made to answer different challenges from those of a clean replay, on the same tape. The two replies together open enough columns to give the key. With fresh noise instead, none of 200 trials in the wallet or 50 in the frame exposed the secret. [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355) describe this kind of attack on deterministic lattice signatures.
2. **Refusals.** Zero one secret bit in one lane, and the device refuses exactly when that bit was 1. Then 256 approved runs give the whole key, in the frame and on both sets in the wallet, and fresh noise does not prevent it. This is an ineffective fault attack, of the kind that [Dobraunig et al.](https://eprint.iacr.org/2018/071) develop.
3. **One instruction skipped at every execution.** The known-answer test catches a skip only if it changes that one answer. In the frame, one of the 412 instructions of an arithmetic function passes the test and gives the key on replay, under three of the eight network constants tried. In the wallet, under one constant, none of the 13,210 instructions that run after the approval gave the key through the reply on the first payment, though three wrote secret bytes over the screen. We tried the 832 skips that had no effect there on 16 other payments; none gave the key.

These counts are lower bounds on the leaks. They come from samples and from one method of recovery, and apart from refusals the short set had only 160 random faults and 300 lasting skips, which exposed nothing. In the frame, the signer is compiled with few blocks of conditional instructions. Skipping the 44 instructions in them at every execution, on one request, gave no key, and single skips of them were only sampled. The known-answer test does not cover code that runs in one lane only, or after the test.

[A further build](../../code/signing/aes-signature-residue-tail/device/column_check.c) also checks the verifier's equations, on the messages and on the opened columns, before it sends. That raises the wallet's means to [113 and 66 million cycles](../../code/signing/aes-signature-residue-tail/device/whole.out). On the fast set we [skipped each of its 12,345 instructions](../../code/signing/aes-signature-residue-tail/device/frame_faults.out) at every execution, under one network constant. None gave the key or signed another message, though 44 skips in the hash of the code changed $bid$ unnoticed. This build [refuses](../../code/signing/aes-proof-signature-blake3/device/checked_skips.out) under the frame's skip in the third attack, for all three of its constants. The check is no substitute for the known-answer test: if that test is dropped, four skips in another arithmetic function of the wallet's build pass the check and reveal the key.

With the check, refusals still leaked the entire key; two equal faults exposed the secret in 6 of 100 runs and in [21 of 200](../../code/signing/aes-signature-residue-tail/device/wallet_faults.out) in the wallet. The firmware also has no timer to hide when it refuses. Section 7 of [the page on the signature's second form](aes-signature-residue-tail.md) has a guarded firmware with a modeled one.

The code for this page is in [its own folder](../../code/signing/aes-proof-signature-blake3).
