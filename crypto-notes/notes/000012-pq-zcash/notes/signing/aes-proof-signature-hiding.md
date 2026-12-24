# The AES-256 proof signature: hidden keys, a byte format and quantum proofs

This page continues [the main page on our AES-256 signature](aes-proof-signature.md). There the public key $pk=F(z)$ is the encryption of two fixed blocks under a secret key $z$, and a signature is a proof of knowledge of $z$. The signer writes the AES computation into a table, Reed–Solomon encodes the rows and commits to the columns in a Merkle tree. It then answers challenges drawn from a hash $H$, and opens a few columns. That takes 7.1 kB with the *short* parameter set and 7.8 kB with the *fast* one.

Here we add three things.

- **Hidden keys (S0).** A key that is shown links all its signatures. For about 2 kB more, the signer can sign under a commitment to the key, which another proof can open without computing AES. Our proof of this covers classical attackers.
- **A byte format (S1).** We specify the signature, with a shown or a hidden key, in enough detail to implement it.
- **Quantum proofs (S2).** With a shown key in the short and fast sets, classical signing requests and no stolen seeds, unforgeability and simulation survive quantum queries to $H$. The forgery bound's *oracle terms*, those that come from $H$, reach 1/2 at $2^{62.2}$ sequential queries, where Grover's search for a 128-bit value reaches 1/2 at $2^{62.7}$. The remaining term, for inverting AES, depends on the cost of our reduction, which we count gate by gate. At a heuristic price for AES key search, it leaves $2^{62.2}$ as it is for an attacker who does little work between queries, even with $2^{30}$ keys and $2^{94}$ signatures. At that load it does limit the bound for parallel queries, unless the reduction has quantum-accessible memory. These estimates give the reduction a random oracle of its own. With a random polynomial in its place, that load leaves $2^{61.9}$, and the memory gains almost nothing.

This page is about *suite C*, in which each call of $H$ is one BLAKE3 compression keyed by data. Our proofs and bit counts treat $H$ as a random oracle. We [assume](../systems/hash-modes.md) that the compression behaves as one, even under keys that the attacker chooses. The main theorem's *suite P*, on whole unkeyed hashes, is in [the supplement on plain BLAKE3](aes-proof-signature-blake3.md) (S13).

We keep the main page's notation and its numbering of results. The other sections numbered with an S are in the supplements on [faults](aes-proof-signature-faults.md) (S3 to S5), [quorums](aes-proof-signature-quorums.md) (S6 to S8) and [the flat design and the device](aes-proof-signature-flat-design.md) (S9 to S12).

## S0. Hidden keys

A shielded payment is made by two parties. The *device* holds the secret key and signs. The *host*, an untrusted computer that knows $pk$, makes the payment's proof. We want $pk$ to stay hidden, and we want the two to [sign and prove in either order](../../goals.md#r6). [With curves](../../04-signing.md), both parties work from a rerandomized key.

We use a commitment to $pk$ in its place. The host proves that the commitment holds a key enrolled in the account, and we call that proof the *link*. The device proves that it knows the secret behind the committed key, and that proof is the signature. Both read the message $m$, and neither reads the other's output.

### The idea

The two proofs are good at different things. The device's is built for AES, while the host's is a circuit of hash calls and field products. So we look for a commitment that each can open in its own way.

Start by masking the key: $\mathsf{w}=\mathsf{g}+pk$. The device takes the mask $\mathsf{g}$ to be AES output $\mathsf{G}(\mathsf{k})$ under a fresh key $\mathsf{k}$, and proves that $\mathsf{w}=\mathsf{G}(\mathsf{k})+F(z)$. That is the same kind of statement as before, with more S-boxes. The link avoids AES by treating $\mathsf{g}$ as an arbitrary string. So far this binds nothing. A thief signs under a $\mathsf{w}$ made from their own key, and then links it to the victim's $pk$ with the mask $\mathsf{g}=\mathsf{w}+pk$.

Two additions stop the thief. First, the host commits to the mask, in a string $\mathsf{u}$. Second, the hash of $\mathsf{u}$ chooses a random linear code, and a longer mask now covers the codeword of $pk$: its 256 bits followed by 384 check bits. If the link and the signature are about different keys, then their masks $\mathsf{g}$ and $\mathsf{G}(\mathsf{k})$ differ by a nonzero codeword. But $\mathsf{g}$ was fixed before the code was chosen. Each $\mathsf{k}$ gives such a difference with probability at most $2^{-384}$, and there are only $2^{256}$ keys, so almost certainly none does.

Binding by counting seeds is the idea of [Naor](https://doi.org/10.1007/bf00196774)'s commitment (Journal of Cryptology, 1991), and [Baum et al.](https://eprint.iacr.org/2026/164) likewise build FAEST's commitments from a generator and a universal hash. [Balumuri, Eaton and Lamontagne](https://eprint.iacr.org/2024/945) blind the public keys of MPC-in-the-head signatures, and [Chiang et al.](https://eprint.iacr.org/2025/113) build ring signatures and commitments from AES for an anonymous ledger.

### The construction

Let $L$ be the field of $2^{128}$ elements, and pack the bytes of $pk$ into $L^2$, linearly over the byte field $E$. Check symbols come from the Hankel map $`\mathrm{Hk}_x(v)_j=\sum_ix_{i+j}v_i`$. For a fixed $v\ne 0$ and uniform $x$, its output is uniform, by step (a) in the proof of Lemma 3.

Let $\mathsf{G}(\mathsf{k})\in L^5$ be the encryption of five fixed blocks under the AES-256 key $\mathsf{k}$. Let $`\mathsf{pad}:\{0,1\}^{256}\to L^{10}`$ be any function, and let $\mathsf{n}\in L^9$ be a public constant, drawn once, uniformly and independently of $\mathsf{pad}$. The commitment to $pk$, with seed $\mathsf{s}$ and mask $\mathsf{g}\in L^5$, is the pair

```math
\mathsf{u}=\mathsf{pad}(\mathsf{s})+(\mathsf{g},\mathrm{Hk}_{\mathsf{n}}\mathsf{g}),\qquad\mathsf{w}=\mathsf{g}+(pk,\mathrm{Hk}_{\mathsf{h}}pk).
```

Here $\mathsf{h}\in L^4$, which chooses the code, is the last output of the hash chain $`H_{\mathsf{pin}}^{*}(gid;\mathsf{u})`$, where the constant $gid$ names the parameter set. The verifier computes $\mathsf{h}$ itself. The two proofs then concern the same $(\mathsf{u},\mathsf{h},\mathsf{w})$.

- **The link** has a witness $(\mathsf{s},\mathsf{g},pk)$ that satisfies both equations. It computes no AES and no call of $H$.
- **The signature** has the statement $y=(\mathsf{w},\mathsf{h})$ in place of $pk$. Its witness is $(z,\mathsf{k})$ with $`\mathsf{w}=\mathsf{G}(\mathsf{k})+(F(z),\mathrm{Hk}_{\mathsf{h}}F(z))`$. That takes five linear claims $\lambda_i$ and 1,532 S-boxes, against 473 for a shown key.

The host's request carries a 256-bit random value $r$. From it, either party derives $(\mathsf{s},\mathsf{k})$ by hashing $(pk,m)$ under the key $r$, and sets $\mathsf{g}=\mathsf{G}(\mathsf{k})$. So both reach the same commitment, and the device sends only the signature $\sigma$. The device also hashes the rest of the request under $r$, and this *request digest* goes into the derivation of its *tape*, the pseudorandom values of its proof.

The signature has 8,909 bytes in the short set and 9,458 in the fast set, and the commitment adds 240.

### Security

**Lemma 5 (binding).** Except with probability $2^{-129}$ over $\mathsf{n}$, each $\mathsf{u}$ opens to at most one $\mathsf{g}$. Fix such an $\mathsf{n}$ and any $\mathsf{u}$. Then, except with probability $2^{-128}$ over a uniform $\mathsf{h}$, every link witness $(\mathsf{s},\mathsf{g},pk)$ and signature witness $(z,\mathsf{k})$ for the same $\mathsf{w}$ satisfy $F(z)=pk$.

*Proof.* If $(\mathsf{s},\mathsf{g})$ and $(\mathsf{s}',\mathsf{g}')$ give the same $\mathsf{u}$, then $`\mathsf{pad}(\mathsf{s})+\mathsf{pad}(\mathsf{s}')=(\Delta,\mathrm{Hk}_{\mathsf{n}}\Delta)`$ with $\Delta=\mathsf{g}+\mathsf{g}'$. The two seeds fix $\Delta$, through the first five elements. If $\Delta\ne 0$, the other five match with probability $2^{-640}$, and there are fewer than $2^{511}$ pairs of seeds.

Now $\mathsf{u}$ fixes $\mathsf{g}$. Two witnesses for the same $\mathsf{w}$ give $`\mathsf{g}+\mathsf{G}(\mathsf{k})=(\Delta',\mathrm{Hk}_{\mathsf{h}}\Delta')`$ with $\Delta'=pk+F(z)$. Each of the $2^{256}$ keys $\mathsf{k}$ fixes $\Delta'$, through the first two elements. If $\Delta'\ne 0$, the other three match with probability $2^{-384}$. ∎

The lemma asks nothing of AES or $\mathsf{pad}$. Hiding, in turn, is computational. It needs $\mathsf{pad}$ to be a pseudorandom generator, and AES-256 to be a pseudorandom permutation on five queries. We write $`\mathrm{Adv}_{\mathsf{pad}}^{\mathrm{prg}}`$ and $`\mathrm{Adv}_5^{\mathrm{prp}}`$ for the two advantages.

The theorem builds on Theorem 3 of the main page, the forgery bound for shown keys. It keeps that theorem's terms and its game, with $U$ keys, $Q$ queries to $H$ and $q$ signing queries, or *requests*. A request may name any format of instance S or of the hidden-key instance P5 (S1), since these share the key. The five calls of $H$ that derive $(\mathsf{s},\mathsf{k})$, the request digest and $\mathsf{h}$ are part of a signing, and count in $n_S$. The three that recompute $\mathsf{h}$ are part of a verification, and count in $n_V$.

**Theorem 7 (hidden keys).** Let the adversary be classical, let $H$ be the random oracle of suite C, let $\mathsf{pad}$ be independent of $H$, and let the build hypothesis cover every format that is signed.

(a) *Unforgeability.* The adversary is given all the $pk_i$, and chooses $r$ in its requests. It wins with $(i,m,\mathsf{s},\mathsf{g},\sigma)$ if $\sigma$ is valid on $m$, in the one format of P5 that verifiers accept, under the commitment made from $(\mathsf{s},\mathsf{g},pk_i)$, and no key equal to $pk_i$ signed $m$. It wins with probability at most the bound of Theorem 3 plus

```math
(Q+q)2^{-128}+2^{-129}.
```

(b) *Hiding.* Take $n$ triples $(r,pk,m)$ with independent uniform $r$, each with a format of P5, their commitments $(\mathsf{u},\mathsf{w})$, and $q\le 2^{128}$ signatures under these. One signer makes all the signatures of a triple. Let the name $bid$ of the firmware build that answers each request be fixed independently of $H$. For a triple that is signed under several names, let its signer, seed, format and requests be fixed in the same way. The adversary may choose the other arguments, except $r$, as it goes. It is given all the signers' seeds, but no $r$ and no link witness. Replace the commitments by uniform strings, and the signatures by those of Theorem 3's simulator, which knows only the statement, the message, the parameter set, which requests repeat and the signer's nonce bound. The adversary's advantage in noticing this is at most

```math
2\delta_{\mathrm{sim}}\vert_{U=n}+n\big(\mathrm{Adv}_{\mathsf{pad}}^{\mathrm{prg}}+\mathrm{Adv}_5^{\mathrm{prp}}+10/2^{128}\big).
```

*Proof.* We follow the proof of Theorem 3. It has three parts: Game 2, which simulates signatures without their witnesses; the event Col, that a new digest equals an earlier one from the same address, or a value already hashed in its place; and the event Luck, with the reading back of a forgery. None of them uses that the circuit computes $F$, until the last step turns satisfying wires into a key.

(a) The statement $y$ of each request is true, and is computed from $r$, $pk$ and $m$ by public calls of $H$. The formats have their own numbers, distinct $gid$ and 256 bits of spares, and $tk$ reads the statement and the witness in the clear. So, as in Corollary (a) of the main page, Game 2 still runs without any $z$. That corollary counts the calls for the statement in $Q$. Here they count in $n_S$, since they lie at addresses that hold no private point. Two requests that agree on all the inputs of $tk$ get the same signature, and the simulator can see when they do.

Let Col cover the addresses of the chain $`H_{\mathsf{pin}}^{*}`$ too. The count $`\delta_{\mathrm{col}}`$ stands, since it charges each pair of queries once and each signing $n_S$ values. Outside Col, the last call of such a chain determines at most one $\mathsf{u}$ when it is first made, so $\mathsf{u}$ is fixed before $\mathsf{h}$ is drawn. There are at most $Q+q$ such calls, and the added terms bound the probability that Lemma 5 fails for any of them. Also, two chains that end in the same $\mathsf{h}$ read the same $\mathsf{u}$.

The forgery supplies a link witness for $pk_i$. Suppose that its root is the root of a request in its format. A request that was refused enters none of its leaves in the table, so nothing verifies under its root. So this request returned a signature. It had the same $y=(\mathsf{w},\mathsf{h})$ and $m$, and hence the same $\mathsf{u}$. By the first part of Lemma 5 it had the same mask $\mathsf{g}$, so its key equals $pk_i$, which is no win. Otherwise, outside Luck, Theorem 1 gives wires that satisfy $y$, and these give a witness $`(z^{*},\mathsf{k}^{*})`$. By the second part of Lemma 5, $`F(z^{*})=pk_i`$.

(b) Call a *point*, an input to $H$, *private* if the signer's answer there is kept from the adversary, as in Game 2. The adversary knows the seeds, so the secrets that protect these points must now come from $r$. The points keyed by $r$ are private, so the request digest is secret. The signer hashes its inputs in a chain of six calls to get a value $tk$, and the digest straddles two blocks: its first half $x$ ends the block of call 3, and its second half begins the block of call 4. We leave calls 0 to 3 public, and make calls 4 and 5 private. So $tk$ is secret, and the points that give the tape are private because they read it.

A query hits a signer's call 4 only if its key $K$ is the output of call 3 at the true $x$, and its block holds the digest's second half. Until a private point is hit, nothing that the adversary sees depends on the digest. Let $c_K$ count the values $x'$ at which the adversary has queried this call 3 and received $K$. Then the query hits with probability at most $(c_K2^{-128}+2^{-256})2^{-128}$. Since $x'$ has 128 bits, there are at most $Q2^{256}/6$ triples of queries that differ only in $x'$. So some $c_K$ reaches 3 with probability at most $Q/(6\cdot 2^{256})$. Otherwise a query at this address costs at most $q(2+2^{-128})/2^{256}$. With $q\le 2^{128}$, both fit in the $2(n+q)/2^{256}$ that $`2\delta_{\mathrm{sim}}`$ allows for each query. At the points keyed by $r$ there are $n$ secrets, and at every other private address at most $q$, each of 256 bits.

Different requests must also get different tapes. Requests in different formats use different addresses, and those with different digests meet at call 4 only by chance. Among those that share a triple and a digest, $bid$ is the only input before call 4 that can differ. It is independent of $H$, so two such chains also meet there only by chance, and the term of $`\delta_{\mathrm{sim}}`$ in $n_Sq^2$ covers these coincidences. Passing to Game 2 therefore costs at most $`2\delta_{\mathrm{sim}}`$, with $n$ for $U$.

The signatures are now made without witnesses, and each $(\mathsf{s},\mathsf{k})$ is uniform and used only in its commitment. Replace $\mathsf{pad}(\mathsf{s})$ by a uniform string, which makes $\mathsf{u}$ uniform and independent of $\mathsf{g}$. Then replace $\mathsf{G}(\mathsf{k})$ by five distinct random blocks, which makes $\mathsf{w}$ uniform to within $10/2^{128}$. ∎

With $2^{30}$ keys and $q=2^{94}$ requests, we [compute](../../code/signing/aes-proof-signature-hiding/second-implementation/calls.py) that the oracle terms of (a) reach 1/2 at $2^{125.9}$ queries, against $2^{126.7}$ for a shown key. They reach 1 at $2^{126.8}$, and their constant term is $2^{-34}$. Theorem S of [the supplement on quorums](aes-proof-signature-quorums.md) lets the adversary steal seeds too, by adding the same two terms to Corollary (b) of the main page.

In (b), both advantages are taken over distinguishers that run the adversary, sample $H$ lazily, make the other $n-1$ commitments and simulate all $q$ signatures. At $n=q=2^{94}$ the last two take $2^{120}$ steps, if we allow $2^{26}$ for a commitment and a signature. There [the same program](../../code/signing/aes-proof-signature-hiding/second-implementation/calls.out) gives $10n/2^{128}=2^{-30.7}$. The term $`2\delta_{\mathrm{sim}}`$ starts at $2^{-53}$ and reaches 1 at $2^{160}$ queries. If each advantage is at most $t/2^{256}$ in time $t$, the two add $2nt/2^{256}$, which is $2^{-41}$ at $t=2^{120}$ and 1 at $t=2^{161}$. The proof allows $q\le 2^{128}$, but the term in $n_Sq^2$ makes the bound vacuous from about $q=2^{121}$.

Signatures under one triple share their commitment, and each triple needs its own $r$. If the host expands $r$ from a secret, the advantage against that expansion is added. The secret must not follow from a signer's seed, which the adversary holds.

The nonce bound in (b) is the number of tries after which a signer gives up searching for a good challenge. A build of the firmware may stop early (S1, part 7), so the theorem hides which build signed only among builds with the same bound. The condition on $bid$ matters because an adversary with the seeds could otherwise search for two names that collide in the chain. Real signatures under those names would be equal, and simulated ones would not.

### Where it stops

The theorem is about the signature, and takes the link on trust. Part (a) is handed a link witness, so a ledger must assume that one can be extracted. Part (b) shows the adversary no link proof, and whoever proves the link learns $pk$.

In the byte format, $\mathsf{pad}$ and $H$ are the same BLAKE3 compression at different addresses, and $\mathsf{n}$ is a hash output, so their independence is a heuristic. A ledger that merges these signatures into other proofs, or strips them from blocks, also computes $H$ in a circuit, and so needs the random-oracle heuristic. Section S4 runs [the link as a circuit](../../code/signing/aes-proof-signature-faults/circuit/link.py), and [the unmerged ledger](../systems/unmerged-ledger.md) is a design built around it. Theorem 7P in S13 carries Theorem 7 over to suite P, under the conditions (W1) to (W6) given there, with $`\delta_{\mathrm{sim}}`$ in place of $`2\delta_{\mathrm{sim}}`$ in (b).

## S1. Byte specification

We specify three relations under one proof system. *Instance S* has a shown key, *P5* is the hidden-key relation of S0, and *P4* is a cheaper variant of P5. Section 2 of the main page explains the protocol. Here it is written for an implementer, in ASCII names:

| Kind | Here | On the main page |
|-|-|-|
| Field, bases and points | `K, Z, be, om, N_i` | $`\Sigma,W_2,\varkappa,\xi,\mathsf{X}_i`$ |
| Dimensions | `ka, l, nz, nt, n, rows` | $\kappa,\ell,\mu_1,\mu_2,\mu,n_r$ |
| Wires, claims, statement | `v, claim_c, hs` | $\omega,\lambda_i,y$ |
| Pads and masks | `p, ze, M0, mask_e` | $\varpi,\zeta,M,\Lambda$ |
| Challenges | `Ga, tau, r, c_i, de, th` | $G,\beta,b_0,b_i,\delta,\theta$ |
| Messages and weights | `m_i, ep, g(Y), pw, a` | $`\bar{m}_i,\hat{a},T_i,\psi,\upsilon`$ |
| Hash inputs and outputs | `kc, root, (req, noise)` | $tk,rt,aux$ |

Field addition is XOR. A *word* has 64 bits, and integers and words are little-endian. Ranges include both ends, `lg` is $\log_2$, and a condition in square brackets is 1 if it holds and 0 otherwise. Some names are reused from part to part.

### 1. Fields

```
E = F_2[x]/(x^8 + x^4 + x^3 + x + 1)     bytes
K = F_2[X]/(X^64 + X^4 + X^3 + X + 1)    words; bit i is the coefficient of X^i
L = K[Z]/(Z^2 + Z + X^61)                a + bZ is stored as the words (a, b)
```

`E` embeds in `K` by sending `x` to `0x033ce8beddc8a656`, and a byte in a product stands for its image. The Frobenius map is `phi(y) = y^2`, and on `L` its inverse powers are `phi^-j = phi^(128-j)`.

Bytes are packed into words by an `E`-linear bijection, which differs from concatenation. Traces unpack them: byte `j` of a word `t` is `Tr_3(du_j t)`.

```
pack(b_0..b_7)    = sum_j b_j X^j
pack16(b_0..b_15) = pack(b_0..b_7) + pack(b_8..b_15) Z
Tr_s(y)           = sum_(i < 64/2^s) phi^(i 2^s)(y)        s = 3..6
Tr_3(du_j X^i)    = [i = j]                                defines du_0..du_7
```

Polynomials use the points and the basis of the additive FFT. A *row* `P` is a list of coefficients `P[0..d]` in that basis.

```
be_0 = 1,  be_i = the root of y^2 + y = be_(i-1) with bit 0 clear
om(p)    = sum of be_i over the set bits i of p
w        = be_8                          lies outside E
W_0 = Y,   W_(b+1) = W_b^2 + W_b         so W_b(om(p)) = om(p >> b)
N_i      = product of W_b over the set bits b of i, of degree i
P(p)     = sum_i P[i] N_i(om(p))
eq(c; j) = product over i of (c_i if bit i of j is set, else 1 + c_i)
```

As check values, `du_0 = 0xffd05360cda3868e`, `du_7 = 0x5552e0580d53e13a`, `be_1 = 0x19c9369f278adc02` and `be_8 = 0x4087b8cbb37a32ec`.

The AES S-box is `S(x) = Lin(x^254) + 0x63`. Its linear part has the inverse `Lin^-1(v) = sum_j la_j v^(2^j)`, with `la = (05, fe, 7f, 5a, 78, 59, db, 6e)` in hexadecimal.

### 2. The hash

The oracle `H_a(key; block)` maps an address `a`, a key of 4 words and a block of 8 words to 8 words, and `h_a` is the first 4 of these. It is instantiated as output bytes `64a..64a+63` of keyed BLAKE3 on the block. That is one compression, with counter `a`, length 64 and flags 27.

```
a = (tag, e, i, f) = 14·2^54 + tag·2^48 + e·2^40 + i·2^32 + fmt·2^24 + f
    with tag < 64;  e, i, fmt < 256;  f < 2^24
tags: GID 0, KEY 1, SID 2, KC 3, RND 4, LEAF 5, NODE 6, ROOT 7, ABS 8, COIN 9
```

The leading 14 keeps these addresses apart from those of [our AES line signature](aes-line-signatures.md), which has 13, and of the extra rounds in S4, which have 15. The format number `fmt` (part 8) names the relation and all parameters, so it fixes every length. It is the same in all the calls of a signature, so the tuple and the subscripts below leave it out, except that it is taken as 0 under the tags `KEY` and `NU` (part 9).

Longer inputs go through a chain `ch(tag, e, f; st; words)`. Split the words into groups of 8, padding the last with zeros. For `i = 0, 1, ..` set `st = h_(tag,e,i,f)(st; group i)`, and return `st`. With no words, no call is made.

### 3. Relations

A relation consists of S-boxes, called *gates*, and linear *claims*. It has a number `id` and these parts:

- `ng` gates and `nw >= ng` secret *wire* bytes `v_u`, where 32 divides `ng` and 8 divides `nw`.
- `np` public words `pub`, which unpack to the bytes `q_0..q_(8np-1)`. We put `q_(8np) = 1`.
- For each gate `u < ng`, an input `x_u`. It is a *form*, meaning an `E`-linear function of `(v, q)`.
- `nl` claims. Each is a sum of terms `mu pack16(f_0..f_15)`, where the `f_i` are forms and `mu` is 1 or comes from a list of public elements of `L`.

The relation holds if every claim is 0 and `v_u = S(x_u) + 0x63` for every gate. Zero inputs are allowed. The statement `hs` is `pub` followed by the list of multipliers. It is always hashed in full, never through another digest.

**Instance S** has `id = 1, ng = 480, nw = 496, np = 4, nl = 1`. The public bytes `q_0..q_31` are `F(z) = AES-256_z(c_0) || AES-256_z(c_1)`, where `c_0` is the zero block and `c_1` is `01` followed by 15 zero bytes. The public key is their packed form, `pk = hs = pub`.

Box `(b, r, i)` is SubBytes on state byte `i` in round `r` of block `b`, with bytes in the order of FIPS 197, before ShiftRows. Its gate is `u(b,r,i)`, and the output of gate `u` is `s(u) = v_u + 0x63`. The two blocks start out almost equal, so they share 27 boxes.

```
u(0,r,i) = 16(r-1) + i
u(1,r,i) = 224 + 16(r-3) + i    for r >= 3
u(1,2,i) = 468 + i              for i < 4
u(1,1,0) = 472
u(1,r,i) = u(0,r,i)             otherwise
```

For `r = 2..14`, the round key `rk_r` uses the gates `416 + 4(r-2) + j` with `j < 4`. Their input is byte `12 + ((j+1) mod 4)` of `rk_(r-1)` if `r` is even, and byte `12 + j` if it is odd. Gates `473..479` have input 0.

Only the upper half of the key needs wires, `v_(480+i) = z_(16+i)`. The odd round keys run forward from it. The even ones run backward from the last, which is defined so that the first block comes out right. That leaves one claim, for the second block.

```
sr(i)    = (i + 4(i mod 4)) mod 16                            ShiftRows
T_r[i]   = s(416 + 4(r-2) + i) + [i = 0, r even] x^(r/2-1)    for i < 4
T_r[i]   = rk_r[i-4]                                          for i >= 4
rk_1[i]  = v_(480+i),                 rk_r = rk_(r-2) + T_r   for odd r
rk_14[i] = q_i + s(u(0,14,sr(i))),    rk_(r-2) = rk_r + T_r   for even r
input of box (b,1,i) = c_b[i] + rk_0[i]
input of box (b,r,i) = MixColumns(s(u(b,r-1,sr(.))))[i] + rk_(r-1)[i]    for r >= 2
claim_0  = pack16(f),  f_i = v_(208+sr(i)) + v_(400+sr(i)) + q_i + q_(16+i)
```

Any wires that satisfy the relation give a key `z = rk_0 || rk_1` with `F(z) = q`.

### 4. Parameters, keys and the table

A parameter set has nine numbers. Each row holds `k = 2^ka >= 4` words of the table. The encoded table has `N` columns, in Merkle subtrees of height `ht`, where 32 and `2^ht` divide `N`. A signature opens `l` columns with at most `cap` sibling digests. The proof has `eta` masks and `nz` zerocheck rounds, and its first and last challenges have `g1` and `g` grinding bits (part 5).

```
d = k + l - 1      hb = ceil(lg N)    G = 4·2^nz    T = ceil(ng/G)
nt = ceil(lg T)    n = nz + nt        gt = ceil(lg n)

gid = h_(GID,0,0,0)(net; 1, id, N + k·2^16 + l·2^32 + eta·2^48,
                    g1 + g·2^16 + cap·2^32 + nz·2^48, ht, plain, 0, 0)
```

Here `net` is 4 public words that name the network and the use, 1 is the number of suite C, and `plain` is 0 except in the plain profile of part 6.

**Keys.** `Gen(seed, net, idx)` derives the AES key `z`, read as 32 bytes, and the key `z'` of the tape. It computes `pk` as in part 3 and never retries. The seed must be used for nothing else.

```
z  = h_(KEY,0,0,0)(seed; net, 1, idx, 0, 0)
z' = h_(KEY,0,1,0)(seed; net, 1, idx, 0, 0)
```

The short and fast sets of S (formats 1 and 2) share the key, and verifiers under one `net` accept only these two. A network that accepts another format needs its own theorem and security bound.

**The table.** The top `k` coefficients of a row are its cells: cell `(r, j)` is `P_r[l+j]`. Rows `2i` and `2i+1` together form *L-row* `i`, whose cells are pairs of words read in `L`. Besides the wires, the table holds *pads*, elements of `L` that hide the signer's messages. In order, they are `a_0..a_(T-1)`, `p_0..p_5` and `ze_0..ze_(2+2nz)`.

```
np'  = T + 9 + 2nz                       pads
kr   = ceil(nw/(8k))                     rows of wires
hz   = floor((kr k - nw/8)/2)            room for pads after the wires
lr   = max(2, ceil((np' - hz + 2)/k))    L-rows of pads
rows = 2 lr + 2 + kr                     rows of the table
nr   = rows + 2 + eta                    rows that are committed
```

The pads fill L-rows `0..lr-1` row by row, skipping column 0 of L-rows 0 and 1. Those four words are the *spares*, which salt the unopened leaves. L-row `lr` is `pi`, which hides the sumcheck of step 7 in part 5. Wire word `t_W = pack(v_(8W)..v_(8W+7))` sits in cell `(2 lr + 2 + W div k, W mod k)`, and any remaining pads take adjacent pairs of cells after the last wire word. Unused cells have weight 0 in step 7. After the table come two rows that hold the masking polynomial `M0` over `L`, and then the `eta` masks.

For example, the short and fast sets of S have `T = 4, n = 7, lr = 3, kr = 8, rows = 16, nr = 23`. Their last pad, `ze_12`, is in cells `(15,6)` and `(15,7)`.

### 5. Signing

`Sign(seed, net, idx, set, bid, m, req, noise)` takes four further inputs of 4 words each:

- `bid`, the name of the firmware build: a digest of this specification and of the build's exact bits.
- `m`, the digest of the message.
- `req`, a digest of every other input in the request, under the caller's own tag, or 0 if there is none.
- `noise`, optional randomness. It may be 0, repeated or known.

The signer computes the keys, the wires and every output in `pub` from the seed, and takes no output from the request. Let `sec` be the secret bytes, which for S are `z`, read as raw words without packing.

**Commitment.** The signer fills every row from the tape, writes in the wires and hashes the columns.

```
sid = ch(SID,0,0; gid; hs, m)
kc  = ch(KC,0,0; z'; bid, gid, hs, m, req, noise, sec)
P_r[8f..8f+7] = H_(RND,r,0,f)(z'; kc, sid)    for r < nr, up to coefficient d
overwrite the wire cells
node(0,p) = ch(LEAF,0,p; sid; P_0(p)..P_(nr-1)(p))    the leaves, for p < N
node(s,p) = h_(NODE,s,0,p)(sid; node(s-1,2p), node(s-1,2p+1))
root      = ch(ROOT,0,0; sid; node(ht,0), node(ht,1), ..)
send root;  st = root
```

**Rounds.** Each message `M` is one round, and `e` counts the rounds from 0. The signer hashes the message with a nonce `x` to get the next challenge. It *grinds*: it tries nonces until `gb` bits of the output are zero, so that each usable challenge costs a forger more queries. The nonce has `nb` bytes, and is 0 if `nb = 0`.

```
append x to M as one word, and pad with zeros to groups of 8; B is the last group
s = ch(ABS,e,0; st; the groups before B)
o = H_(COIN,e,0,0)(s; B)
challenge words: o_0, o_1, o_4..o_7, then all of H_(COIN,e,0,f)(s; B) for f = 1, 2, ..
```

The challenge words are one output stream of BLAKE3, and count as one point of the oracle. A challenge in `L` takes the next two words. A nonce is *good* if the low `gb` bits of `o_3` are 0 and the challenge passes the round's test, if there is one. The signer sends `M`, then the least good `x < 256^nb` in `nb` bytes, and sets `st = o_0..o_3`. If no nonce is good, it outputs nothing.

Below, `round(M; nb, gb) -> c` runs one round and reads the challenges `c`. Those of step 0 are in `K`, and those of steps 1 to 7 are in `L`.

*Step 0: the statement.* This message is hashed but not sent.

```
round(gid, hs, m; 3[g1 > 0], g1) -> Ga_0..Ga_(rows+eta)
```

*Step 1: the test.* Masked combinations of the rows let the verifier test that the columns come from polynomials.

```
R_i = P_(rows+2+i) + sum_(r < rows+2) Ga_(i+r) P_r    for i < eta
round(R_0[0..d], .., R_(eta-1)[0..d]; 2, gt) -> tau_0..tau_(n-1)
```

*Step 2: the gates, four at a time.* Gate `u` holds exactly when `A_u B_u = C_u`, by Lemma 1. Powers of bytes are taken in `E`, and all three values are 0 for `u >= ng`.

```
y_u = Lin^-1(v_u)
A_u = x_u,    B_u = y_u^128 + w y_u^2,    C_u = x_u^128 + w y_u
for p < 2^n: A_p(Y) has degree <= 3 and A_p(om(j)) = A_(4p+j), j < 4; likewise B, C
sum_p eq(tau; p)(A_p(Y) B_p(Y) + C_p(Y)) = (Y^4 + Y)(Q_0 + Q_1 Y + Q_2 Y^2)
m_i = Q_i + ze_i    for i < 3
round(m_0, m_1, m_2; 2, 3) -> r
pw_i = (r^4 + r) r^i;    A[p] = A_p(r), likewise B, C
```

*Step 3: the zerocheck.* For a list `A`, let `A<Y>` be the list of half the length with entries `A[2j] + Y(A[2j] + A[2j+1])`. For `i = 0..nz-1`:

```
q(Y) = sum_j eq(tau_(i+1..n-1); j)(A<Y>[j] B<Y>[j] + C<Y>[j])
m_(3+2i) = (coefficient of Y in q) + ze_(3+2i)
m_(4+2i) = (coefficient of Y^2 in q) + ze_(4+2i)
round(m_(3+2i), m_(4+2i); 1, 1) -> c_i
pw_(3+2i) = tau_i + c_i;    pw_(4+2i) = tau_i + c_i^2
A = A<c_i>, likewise B, C
```

*Step 4: the products.* Only `T` products `A[t] B[t]` remain. One side of each is padded to give `ep_t`, which step 5 sends. The gates then come down to one equation in the committed values, which is linear over $`\mathbb{F}_2`$ and has the public value `y`. The coefficients `n_(u,i)` and `mx_u` weigh `phi^i(v_u)` and `x_u^128` in it.

```
Pi = sum_s phi^(2^s)(p_s) + sum_(j < k) (om(j) pi_j + M0[l+j])
c' = sum_(t < T) a_t B[t] + Pi
round(c'; 0, 0) -> chi
y    = c' + chi sum_i pw_i m_i
ce_t = chi eq(tau_(nz..n-1); t);    ep_t = ce_t A[t] + a_t
for each gate u = tG + 4b + j, with b < 2^nz, j < 4 and o = om(j):
    lam_u   = (r^3 + r^2 o + r o^2 + [j = 0]) eq(c_0..c_(nz-1); b)
    n_(u,i) = lam_u (ep_t (la_(i+1)^128 + w la_(i-1)^2) + ce_t w la_i)    i mod 8
    mx_u    = lam_u ce_t
```

*Step 5: descent to bytes.* Each round halves the number of Frobenius powers in the equation, so three rounds make it `E`-linear. The last also adds in the relation's claims and a check of each `ep_t`. For `s = 0, 1, 2`, put `b = 2^s` and `rt = phi^-b`, and let `I` be the set of `i < 8` with `i = b mod 2b`.

```
o_s = p_s + sum_(u < ng) (sum_(i in I) rt(n_(u,i)) phi^(i-b)(v_u)
                          + rt(mx_u) phi^(8-2b)(x_u))
s = 0: round(ep_0..ep_(T-1), o_0; 0, 0) -> de_0
s = 1: round(o_1; 0, 0) -> de_1
s = 2: round(o_2; 0, 0) -> de_2, th_0..th_(T-1), th'_0..th'_(nl-1)
y += phi^b(o_s) + de_s o_s
n_(u,i-b) += de_s rt(n_(u,i)) for i in I;    mx_u = de_s rt(mx_u)
```

After the three rounds, set `y += sum_t th_t ep_t` and pad `q` with zeros to `8np + 8` bytes. Let `ga` list the coefficient of each byte of `(v, q)` in

```
sum_(u < ng) (n_(u,0) v_u + (th_t ce_t lam_u + mx_u) x_u) + sum_c th'_c claim_c
    with t = u div G
```

*Step 6: descent to words.* Three more rounds make the equation `K`-linear. Now `u` runs over all bytes of `(v, q)`, and is byte `j` of the packed word `t`. These words are the wire words, then `pub`, then 1. For `s = 3, 4, 5`, with `b` and `rt` as in step 5:

```
o_s = p_s + sum_u rt(ga_u) Tr_(s+1)(du_j t)
round(o_s; 0, 0) -> de_s
y += phi^b(o_s) + de_s o_s;    ga_u += de_s rt(ga_u)
```

*Step 7: the columns.* Extend the table by one row of the values `M0[l+j]` in `L`, and by public rows that hold `(pub, 1, 0, ..)`, with `k` words in each. The equation is now `sum a t = y`, over cells `t` with these weights `a`:

- A wire word or public word has `sum ga_u du_j` over its bytes.
- The two words of `a_t`, `p_s`, `ze_i` and `pi_j` have `(x, xZ)`, where `x` is `th_t`, `de_s`, `chi pw_i` and `om(j)` respectively.
- Each `M0[l+j]` has 1.

For `s = 0..ka-1`, fold every row as in step 3:

```
g(Y) = g_0 + g_1 Y + g_2 Y^2 = sum over rows and j of a<Y>[j] t<Y>[j]
round(g_0, g_2; 1, 1) -> rho_s,    with the test rho_s != 0
y = g_0 + rho_s (y + g_2) + rho_s^2 g_2;    a = a<rho_s>;    t = t<rho_s>
```

This leaves one weight `a_r` for each row. For each public row, with its original cells `t_(r,j)`, set `y += a_r sum_j eq(rho; j) t_(r,j)`.

*Step 8: the positions.* The signer sends one combination of the rows, and the last challenge chooses the columns to open. Put `f = floor(64/hb)`; we require `l <= 6f`.

```
V = M0 + sum_(r < rows) a_r P_r
round(V[0..d-1]; 3, g) -> J_0..J_(l-1)
J_i  = the hb bits from bit hb (i mod f) upward of challenge word (i div f)
test: the J_i are distinct and below N, and Sib(J) has at most cap entries
```

`Sib(J)` lists the digests that are needed to rebuild the root. For `s = 0..ht-1` and ascending `p`, it has `node(s,p)` if `p xor 1` is among the `J_i >> s` and `p` is not. Then, for ascending `p`, it has `node(ht,p)` if `p` is not among the `J_i >> ht`.

*Step 9: the opening.* Send `P_0(J_i)..P_(rows-1)(J_i)` for `i = 0..l-1`, then `Sib(J)`, then zero bytes up to the length

```
len = 32 + 8 eta (d+1) + 16(np' + 1 + 2ka + d)    root and messages
    + 3[g1 > 0] + 7 + nz + ka                     nonces
    + 8 rows l + 32 cap                           opening
```

The signer refuses only if the request does not parse or a round has no good nonce. The latter has probability below $2^{-250}$, and is a function of the transcript so far. There is no retry, so equal inputs are refused again.

### 6. Verification

`Verify(net, set, pub, m, sig)` rejects unless `sig` has `len` bytes. Any 8 bytes are a valid word, so parsing is injective. The verifier replays steps 0 to 8 on the bytes sent, computing the public values `y`, `ga` and `a`. It rejects a nonce that is not good, but accepts a good one that is not the least.

The signature omits the values that the verifier's equations determine. So the verifier solves for them, and the Merkle root checks the result.

```
V[d] = (y + sum_(j < k-1) eq(rho; j) V[l+j]) / eq(rho; k-1)
for each p = J_i:
    M0(p)     = V(p) + sum_(r < rows) a_r P_r(p)
    mask_e(p) = R_e(p) + sum_(r < rows+2) Ga_(e+r) P_r(p)    for e < eta
    hash the leaf
rebuild the root from these leaves and Sib(J)
accept if it equals root and the padding is zero
```

**The plain profile** (`plain = 1`) has no searches, so signing succeeds for every `H`. Every round has `nb = gb = 0` and no test. Since `rho_s` may now be 0, step 8 sends all of `V[0..d]`, and the verifier checks that `sum_j eq(rho; j) V[l+j] = y`. One column is opened in each subtree: `N = l·2^ht`, `cap = l·ht`, and `J_i` is `i·2^ht` plus the value read in step 8 with `ht` in place of `hb`. In `len`, 16 replaces the bytes for nonces.

### 7. Rules for a device

These rules change no byte of the format. No branch, memory index or timing may depend on a secret. (Our reference code is for testing, and is not constant time.) Equal inputs must give equal bytes, and two builds must never share `bid`, because opening one tape in two ways can reveal the key.

Against one transient fault, the device should:

- Read `m` once, and compute each stage twice from the seed.
- Before each long nonce search, compare digests of the two results, taken from the bytes staged for sending. On a mismatch, rerun the stage. It may refuse instead, but a refusal can show a bit of the key.
- Send nothing before the user approves. Send all bytes last, at a time fixed by public data, and stream nothing, even in encrypted form. Erase the buffer on a refusal.

Section S3 of [the supplement on faults](aes-proof-signature-faults.md) gives the full rules and their limits.

A device may stop a nonce search after a fixed number of tries, which `bid` must name. At 28 times the mean, each search then fails with probability about $2^{-40}$, and the failure is a function of public values.

### 8. Parameter sets

We define eight formats. Those for P5 and P4 use the relations of part 9.

| `fmt` | Name | `N` | `ht` | `k` | `l` | `eta` | `g1` | `g` | `cap` | `nz` |
|-|-|-:|-:|-:|-:|-:|-:|-:|-:|-:|
| 1 | S short | 3328 | 7 | 8 | 15 | 5 | 10 | 6 | 107 | 5 |
| 2 | S fast | 1024 | 6 | 8 | 20 | 5 | 0 | 9 | 98 | 5 |
| 3, 7 | P5 short, P4 short | 3072 | 7 | 16 | 17 | 6 | 10 | 2 | 113 | 7 |
| 4, 8 | P5 fast, P4 fast | 1536 | 6 | 16 | 20 | 6 | 0 | 1 | 110 | 7 |
| 5 | S plain | 864 | 5 | 8 | 27 | 6 | 0 | 0 | 135 | 5 |
| 6 | S plain | 4352 | 8 | 8 | 17 | 6 | 0 | 0 | 136 | 5 |

The sets with grinding are sized so that one query gives a forger a lucky challenge with probability at most $2^{-128}$. We [compute](../../code/signing/aes-proof-signature-hiding/second-implementation/errors.py) the following errors from Theorem 1, shown as $-\log_2$ of the probability. The first row is the count of Lemma 3, which follows [Feneuil and Rivain](https://eprint.iacr.org/2025/1085).

| Challenge | Error of one query | S short | S fast | P5, P4 short | P5, P4 fast |
|-|-|-:|-:|-:|-:|
| `Ga` | `binom(N, d+2) / 2^(64 eta + g1)` | 128.35 | 133.38 | 128.17 | 136.29 |
| `tau` | `n / 2^(128 + gt)` | 128.19 | 128.19 | 128.83 | 128.83 |
| `r` | `6 / 2^(128 + 3)` | 128.42 | 128.42 | 128.42 | 128.42 |
| `J` | `d! / ((d-l)! 2^(hb l + g))` | 128.37 | 128.16 | 128.59 | 128.33 |
| Each other round | `1 / 2^128` | 128 | 128 | 128 | 128 |

For S, the search for `J` takes $2^{12.2}$ tries on average in the short set and $2^{10.3}$ in the fast set. The plain profile does not grind, and so has 125.2 bits for `tau`, 125.4 for `r` and 127 for `c_i` and `rho_s`. Its `J` has error `2^(k - 1 - ht l)`, which is 128 bits in format 5 and 129 in format 6, and its `Ga` has more than 150.

Here is what the formats cost:

| Format | Bytes | Hash calls to sign | To verify | In a circuit | Sign (ms) | Verify (ms) | Device (million cycles) |
|-|-:|-:|-:|-:|-:|-:|-:|
| 1, S short | 7,146 | 19,100 | 197 | 208 | 2.8 | 0.12 | 87 |
| 2, S fast | 7,775 | 5,400 | 216 | 237 | 1.0 | 0.13 | 41 |
| 3, P5 short | 8,909 | 18,900 | 251 | 267 | 3.5 | 0.34 | 125 |
| 4, P5 fast | 9,458 | 9,700 | 265 | 283 | 2.2 | 0.34 | 88 |
| 5, S plain | 10,528 | 3,600 | 291 | 291 | 0.8 | 0.14 | 36 |
| 6, S plain | 8,640 | 17,600 | 247 | 247 | 2.7 | 0.13 | 90.4 |
| 7, P4 short | 8,365 | 15,700 | 233 | 249 | 2.9 | 0.27 | 100 |
| 8, P4 fast | 8,818 | 8,000 | 245 | 262 | 1.8 | 0.27 | 71 |

The [calls](../../code/shared/aes-signer/suite-c/test.out) and [times](../../code/signing/aes-proof-signature-hiding/second-implementation/times.out) to sign and verify are means, measured on [the reference code](../../code/shared/aes-signer/) with carry-less multiplication, given the keys and `gid`. The times take the best of several runs on each input, on one core at 2.9 GHz. For a circuit we [count](../../code/signing/aes-proof-signature-hiding/second-implementation/calls.py) a separate Merkle path for each opened column. The full circuit of S4 makes some calls of its own as well, for totals of 235 and 264 in formats 1 and 2. The device is an emulated Cortex-M4, on which [our bare signers](../../code/signing/aes-proof-signature-flat-design/device/) compute the signature twice, without self-tests (S11). [The figures for P4](../../code/signing/aes-proof-signature-flat-design/device/whole.out) include the commitment of part 9, which in P5 adds less than a million cycles.

### 9. The hidden-key relations

In this part, `s, rho, g, u, nu, mu, c` are $\mathsf{s},\mathsf{k},\mathsf{g},\mathsf{u},\mathsf{n},\mathsf{h},\mathsf{w}$ of S0, and `sigma` is the host's $r$. The functions `s(u)` and `u(b,r,i)` still give a gate's output and number.

**Instance P5** has `id = 2, ng = 1536, nw = 1600, np = 10, nl = 5`. The secret is `sec = (z, rho)`, of 32 bytes each, and `v_(1536+i) = sec_i`. Blocks 0 and 1 compute `F(z)`. For `j < 5`, block `2 + j` is AES-256 under `rho`, on the input that has bits 0, 1 and 2 of `j` in bytes 0, 4 and 8, and zeros elsewhere. Both key schedules run forward from the wires: `rk_0 || rk_1` is the key, and `rk_r = rk_(r-2) + T_r`.

```
u(b,r,i) = 192 b + 16(r-3) + i          for r >= 3
u(b,r,i) = 1344 + 16 b + 16(r-1) + i    for r <= 2 and b = 0, 2
key gates: 1408 + 4(r-2) + j for z,  1460 + 4(r-2) + j for rho
out_b[i] = s(u(b,14,sr(i))) + rk_14[i]
claim_j  = pack16(out_(2+j) + q_(16j..16j+15)) + X_j
X_j      = pack16(out_j)                                      for j < 2
X_j      = mu_(j-2) pack16(out_0) + mu_(j-1) pack16(out_1)    for j >= 2
```

In the first two rounds of the other blocks, a box whose input form equals that of an earlier box shares its gate. The 20 remaining boxes take the gates from 1512 on, in the order of `(b, r, i)`, and gates `1532..1535` have input 0. The public words are `c_0..c_4` in `L`, and the statement `hs = (c, mu_0..mu_3)` has 18 words. The sets have `T = 3, n = 9, gt = 4, lr = 2, kr = 13, rows = 19, nr = 27`.

**Instance P4** makes the mask from four blocks of AES-128. That saves about 0.6 kB, but hiding then rests on a 128-bit key, and Theorem 7 covers only P5. It has `id = 3, ng = 1088, nw = 1136, np = 10, nl = 4`, with `rows = 15, nr = 23`, and differs from P5 as follows. The key `rho` has 16 bytes, and `v_(1088+i) = sec_i`. The public words are `(c_0..c_3, d)`, and the multipliers are `mu_0..mu_2`. For `j < 4`, block `2 + j` is ten-round AES-128 with the key schedule of FIPS 197. Its input is `q_(64..79)`, the bytes of `d`, plus bits 0 and 1 of `j` in bytes 0 and 4.

```
u(b,r,i) = 192 b + 16(r-3) + i          for r >= 3 and b < 2
u(b,r,i) = 128 + 128 b + 16(r-3) + i    for r >= 3 and b >= 2
u(b,r,i) = 896 + 16 b + 16(r-1) + i     for r <= 2 and b = 0, 2
key gates: 960 + 4(r-2) + j for z,  1012 + 4(r-1) + j for rho
the 15 remaining boxes take the gates from 1052 on; gates 1067..1087 have input 0
```

**The outer bytes** are the commitment of S0 and its digest `w`, which S6 calls $\mathsf{o}$. They use five more tags. `PIN` 10, `DER` 11 and `NU` 12 belong to the oracle. `PAD` 13 and `WRD` 14 are computed by the link, so we treat them as fixed functions, part of the ledger's hash. We assume that `PAD` is a pseudorandom generator and that `WRD` resists collisions. The $2^{-129}$ of Lemma 5 is paid once for each `(net, id, fmt)`, since the address of `PAD` holds the format. A ledger uses one format.

The request gains three inputs of 4 words each: `sigma`, a value `om` that the host chooses for the request, and a digest `rest` of all other inputs. The key `pk` is that of instance S under the ledger's `net`, and `m` is the payment digest $f$ of [the ledger with one signer's proof per payment](signer-proof-payments.md). Below, `b` is 5 for P5 and 4 for P4.

```
nu_0..nu_(b+3) = the first 2b + 8 words of H_(NU,0,0,f)(net; id, 0, ..), f < 3
(s, rho) = H_(DER,0,0,0)(sigma; pk, m)        4 words each; rho is read as raw bytes
req = h_(DER,1,0,0)(sigma; rest, om)
g_j = pack16(out_(2+j))                       for j < b
y_j = sum_i nu_(i+j) g_i                      for j < 5
pad = the first 2b + 10 words of h_(PAD,0,0,i)(s; 8 zero words), i < 5
u   = pad + (g_0..g_(b-1), y_0..y_4)
mu_0..mu_(b-2) = the first 2b - 2 words of
      H_(PIN,0,2,0)(ch(PIN,0,0; gid; u[0..15]); u[16..19], 4 zero words)
c_j = g_j + X_j                               so that the claims hold
w   = ch(WRD,0,0; gid; u, mu, c)
```

P4 keeps the first 16 bytes of `rho`, takes words 0 and 1 of `m` as the packed value `d`, and hashes `(u[16], u[17], d)` in place of the words `u[16..19]`.

The device computes `s, rho, g, u, mu, c` itself, takes none of them from the request, and sends only `sig`. The host computes `u`, `c` and `w` from `(sigma, pk, m)`, and attaches `u` and `c`, which have 240 bytes (208 for P4). `Check(net, set, m, w; u, c, sig)` computes `mu`, recomputes and compares `w`, and runs `Verify` with `pub` and `mu`. That takes 8 more hash calls (7 for P4).

### 10. Implementations

We wrote [the reference code](../../code/shared/aes-signer/), and [a second signer and verifier](../../code/signing/aes-proof-signature-hiding/second-implementation/) from this specification, leaving out part 7 and the outer bytes. The two give the same bytes on ten test inputs, which cover all eight formats. The device code of S11 also matches the reference on its test inputs.

In every format, both accept honest signatures, and reject the altered signatures and false witnesses that we tried. The reference code also checks its AES against a standard library, and confirms on sample challenges that the verifier's view has full rank in the tape, as Theorem 2 requires. These tests check the format, while its soundness rests on Theorem 1.

## S2. Quantum queries: proofs of Theorems 5 and 6

A forger who queries $H$ in superposition can use Grover's search to look for a lucky challenge. Our sets let one try succeed with probability up to $\varepsilon=2^{-128}$, so the target is about 64 bits. We prove a bound whose oracle terms come within one bit of a sequential search for a 128-bit value.

The classical proof signs without the key by programming $H$, and then extracts a key by reading the forger's queries. Both moves have standard quantum counterparts. The difficulty is that we allow $2^{94}$ signing requests, and if the signers' hash calls counted as quantum queries, the bound would be vacuous. But requests are classical, and every call in a signature's tree or transcript contains a value that was unpredictable before the request. So we can move those calls out of the oracle, into a classical table of invented answers, almost unnoticed. We then extract from an oracle that only the adversary has queried.

### The results

We take instance S with the short and fast sets, in the game of Theorem 3 and under its build hypothesis. Signers search their full nonce ranges. Lemma R of [the supplement on plain BLAKE3](aes-proof-signature-blake3.md) extends both theorems to a search stopped early.

A *point* is an input of $H$, made of an address, a key and a block. A challenge or a row of the tape may take several blocks of output (S1, part 5). These count as one point, and one query reads them all.

The adversary makes $Q$ quantum queries, in $d_Q$ *layers* of parallel queries. These include the $n_V$ calls that verify its forgery. The calls that verify an issued signature are free, since we let the signer return them. The adversary also makes $q\le 2^{94}$ classical requests to $U\le 2^{30}$ keys, at most $q_K$ to each. It chooses their arguments, and may repeat them.

The transcript is hashed by a chain of calls $`0,\ldots,i_{\mathrm{max}}`$. Let $2^{-g_i}$ be the probability that call $i$ passes its tests, so that $g_i=0$ for a call that only absorbs a message. The bounds use $\varepsilon'=\varepsilon+q/2^{256}$ and two constants that measure the size of a signature:

```math
\mathfrak{a}=2^7\ge\frac{5}{2}+\sum_{i<i_{\mathrm{max}}}2^{g_i/2},\qquad\mathfrak{l}=2^{11}\ge 3+(\text{digests shown in the tree})+\sum_{i<i_{\mathrm{max}}}2^{g_i}.
```

The digests shown are the siblings and those that the verifier computes. The right sides are larger for the short set, where they come to about 80 and 1,400.

**Theorem 5 (strong unforgeability, general form).** Let the adversary forge with probability $\mathrm{Adv}$. There is an inverter $\mathcal{I}$ that runs it once, without any secret key and with the overhead described below, and finds a witness for the forged statement with a probability $\mathrm{Ext}$ such that

```math
\sqrt{\mathrm{Adv}}\le\sqrt{\mathrm{Ext}+\mathsf{f}+\mathsf{a}^2}+\mathsf{b},
```

where

```math
\mathsf{a}=\sqrt{6d_QQ\varepsilon'}+7\sqrt{Q^3/2^{256}}+2\sqrt{\mathfrak{l}qQ/2^{256}},
```

```math
\mathsf{b}=2\sqrt{d_QQ/2^{256}}\,(\sqrt{U}+4+2\mathfrak{a}\sqrt{q}),\qquad\mathsf{f}=(\mathfrak{l}q^2+U^2+2n_V)/2^{256}.
```

As the statement is $y=pk$, Lemma 4 gives $`\mathrm{Ext}\le U\,\mathrm{Adv}_1^{\mathrm{ow}}(\mathcal{I})\le 2.01\,U\,\mathrm{Adv}^{\mathrm{prp}}`$. The inverter has an oracle of its own, independent of the keys, which answers $sid$ and the points that it need not record. Both advantages are relative to that oracle.

The three terms of $\mathsf{a}$ are for a lucky challenge, a coincidence of digests among the queries, and a signer's digest that matches an earlier query. The price of simulating the signers is $\mathsf{b}$. We call the bound on $\mathrm{Ext}$ the *key term*.

**Theorem 6 (simulation under key exposure).** Give the adversary every AES key $z_i$, but not the seeds or the tape keys $`z'_i`$. There is a simulator that knows only $(gid,y,m)$ and which requests repeat, and programs the $3\ell$ points of each signature's opened leaves. The adversary's advantage in telling it from the real signers is at most

```math
2\sqrt{d_QQ/2^{256}}\,(\sqrt{U}+3)+(2^{27}qq_K+2U^2)/2^{256}.
```

### What the bounds give

**The oracle terms.** For sequential queries ($d_Q=Q$), the term that matters is $6Q^2\varepsilon$. With $U=2^{30}$ and $q=2^{94}$, we [compute](../../code/signing/aes-proof-signature-hiding/quantum/oracle_terms.py):

| | $\log_2Q$ at probability 1/2 | At probability 1 |
|-|-:|-:|
| Oracle terms of Theorem 5 | 62.2 | 62.7 |
| The same, with the 10 of Don, Fehr, Majenz and Schaffner (step 6) in place of the 6 from Lemma S2.2 | 61.8 | 62.3 |
| Grover's search for a 128-bit value, at one query per iteration | 62.7 | 63.7 |

The constant term $\mathsf{f}$ is $2^{-57}$, and falls to $2^{-117}$ at $q=2^{64}$. More grinding, down to $\varepsilon=2^{-130}$, would add one bit (with $\mathfrak{a}=2^8$ and $\mathfrak{l}=2^{13}$). The nonce searches would take about four times as long, and the nonces 22 more bytes.

Parallel queries give a similar picture. Grover's search needs $d_QQ=2^{127.3}$, and up to $Q=2^{80}$ the oracle terms stay below 1 until $d_QQ=2^{125.3}$. If a query has circuit depth $2^{11}$, that range covers adversaries limited to depth $2^{64}$ or $2^{96}$. At depth $2^{40}$, the term in $Q^3$ takes over.

The bound of Theorem 6 reaches 1 at $2^{125}$ sequential queries for one key, and at $2^{112}$ for $2^{30}$ keys. At $q=2^{94}$, its constant term is $2^{-71}$ if $q_K=2^{64}$, and $2^{-41}$ if one key signs everything.

**The key term.** The inverter is much slower than the adversary, because it must simulate $H$. At each query it passes over a quantum record of up to $Q$ earlier queries, and over a classical table of the calls in the issued signatures. The second pass is not needed if there is quantum-accessible memory (QRAM) for the table. [Below](#the-inverters-cost) we build both circuits. For $q=2^{94}$ they add

```math
Q\,(2^{16.3}Q+2^{17.8}q)\ \text{ gates},\qquad 2^{10.9}Q+2^{11.6}d_Q\ \text{ to the depth},
```

and with QRAM the term in $q$ vanishes and $2^{11.6}$ falls to $2^{9.6}$. We do not charge for memory. The record [holds](../../code/signing/aes-proof-signature-hiding/quantum/oracle_terms.out) 1,089 qubits for each query, before copies and work space. The table has up to $2^{101.9}$ entries and $2^{111.6}$ bits. A QRAM must span them, and without one each query of a layer needs a wire for every entry.

[Jaques, Naehrig, Roetteler and Virdia](https://eprint.iacr.org/2019/1146) put Grover's search for an AES-256 key at about $2^{285}$ in gates times depth (their Table 12). As a heuristic, we take the key term to be $2U/2^{285}$ times the inverter's gates times its depth. Let a query cost the adversary depth $2^{11}$, and let its own gates be few beside the added ones. We consider two adversaries. The *sequential* one makes its queries one after another, in depth $2^{11}Q$. The *parallel* one has depth $2^{64}$, and so has time for $2^{53}$ layers. Its oracle terms reach 1/2 at $Q=2^{71.4}$ and 1 at $2^{72.4}$, against $2^{74.3}$ for Grover's search.

| Case | Sequential: key term at $Q=2^{62.2}$ | Whole bound reaches 1/2 | Parallel: key term at $Q=2^{71.4}$ | Whole bound reaches 1/2 |
|-|-:|-:|-:|-:|
| $U=1$, $q=2^{64}$, without QRAM | $2^{-65}$ | $2^{62.2}$ | $2^{-42}$ | $2^{71.4}$ |
| $U=2^{30}$, $q=2^{94}$, with QRAM | $2^{-39}$ | $2^{62.2}$ | $2^{-12}$ | $2^{71.4}$ |
| $U=2^{30}$, $q=2^{94}$, without QRAM | $2^{-5}$ | $2^{62.2}$ | vacuous | $2^{65.1}$ |

Only in the last case does the key term make a difference. For the sequential adversary it equals $Q^2/2^{129.4}$, one sixteenth of the leading oracle term. The record processes the queries of a layer serially, so for the parallel adversary the key term is $Q^2/2^{131.2}$ and governs the bound. More computation between queries means a larger key term for the adversary, though, while its own gates stay few beside the added ones, never larger than the key term of an adversary that devotes the same depth to queries.

The divisor is rounded. We quote Table 12 from [the version on arXiv](https://arxiv.org/abs/1910.01700), and the ePrint copy has since revised the estimates for AES. At depths $2^{40}$ and $2^{64}$, the table's gates times the depth come to $1.39\cdot 2^{285}$. That price buys almost certain success, and a search that stops early succeeds up to $\pi^2/4$ times as often as a linear rule says. The two factors together would raise each key term by 0.8 bits, and turn $2^{62.2}$ and $2^{65.1}$ in the last row into $2^{62.1}$ and $2^{64.7}$.

Our table also prices a call of the inverter's own oracle as a call of $H$, so its figures are relative to that oracle. To do without it, K6 of [our oracle lemmas](../quantum-proofs/quantum-oracle-kit.md#k6-reductions) offers a pseudorandom function for quantum queries, which adds its advantage, or a random polynomial with two coefficients for each read. If the classical table also stores the values that the simulated signers draw, they read only $sid$, and the polynomial has $2(Q+q)$ coefficients of at least 832 bits. Suppose that we evaluate it term by term, which QRAM does not shorten, at $832^2$ gates a term: the CNOT gates of a schoolbook product by a constant and of its undoing, with the powers of the input left uncharged. A query then gains $2^{20.4}(Q+q)$ gates. At the same depth, the three sequential key terms become $2^{-62}$, $2^{-3}$ and $2^{-2}$, and the whole bound reaches 1/2 at $2^{62.2}$, $2^{62.0}$ and $2^{61.9}$. For the parallel adversary it does so at $2^{71.4}$, $2^{63.8}$ and $2^{63.7}$. By this route, then, QRAM gains almost nothing.

[Note 000006](../../../000006-faest/README.md#quantum-bounds) proves quantum bounds for FAEST that, at the 128-bit level and after $2^{64}$ signatures, stay below 1/2 up to $2^{50}$ queries at best. The two results do not conflict. That proof swaps the public key for one that may have no secret, so its main term is the pseudorandomness of a key with 128 secret bits, beside terms for AES in the tree of seeds. Its figures give the reductions QRAM for free, and without QRAM no bound is left at that number of signatures. Here the commitment is a Merkle tree on 256-bit digests, from which the key is extracted, and AES enters only once, with a 256-bit key. That leaves room for the losses of programming and for the reduction's time.

The key term limits larger parameters too. With $\varepsilon=2^{-256}$, a challenge field of $2^{256}$ elements, 384-bit digests and 512 bits of spares, we [estimate](../../code/signing/aes-proof-signature-hiding/quantum/wide_profile.py) signatures of 21.6 kB (short) and 24.4 kB (fast). The oracle terms would reach 1 at $2^{125}$ queries for $U=1$ and $q=2^{64}$, and at $2^{112}$ for $U=2^{30}$, but the key term is vacuous long before, at about $2^{85}$ queries in the first case. Such digests do not fit suite C, whose calls have 256-bit keys and 512-bit blocks, and we have specified no format for them. These figures come from the formulas of Theorem 5 with the widths changed, and with the constants and the inverter's cost of suite C.

### Programming the oracle

The one-way to hiding theorem of [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904) (their Theorem 3) says that an adversary barely notices a change at points that it is unlikely to query. Take two games whose oracles agree outside a set $\mathcal{S}$. Suppose that in one of them, whichever we choose, each query would lie in $\mathcal{S}$ with probability at most $\vartheta$ if it were measured. Then the probability of any outcome differs between the games by at most $2\sqrt{d_QQ\vartheta}$, and so does its square root. We call this a *switch*, and the bound its *cost*.

Our sets change as requests arrive. The theorem still applies, because it allows any joint distribution of the set, the oracles and an auxiliary input. We give the challenger all of $H$ and all the tapes as that input, and have it append the game's history to each of the adversary's queries. The oracles are then fixed functions of a history and a point, and only the adversary's queries count. [Jaeger](https://eprint.iacr.org/2024/797) likewise derives adaptive reprogramming from this theorem, including a variant of the bound of [Grilo, Hövelmanns, Hülsing and Majenz](https://eprint.iacr.org/2020/1361). Their Theorem 1 adds about $\sqrt{Qp_Z}$ for each point that is reprogrammed, if no point is chosen with probability above $p_Z$. Lemma S2.1 below has all $q$ requests under one square root, at the price of a factor $d_Q$ there, and is the smaller once $q>16d_Q$. [Liao, Ge, Xue and Zhou](https://eprint.iacr.org/2025/1998) also bring the loss down from $q$ to $\sqrt{q}$.

A value is *unread* if nothing given to the adversary depends on it. A *flag* is a classical coincidence, such as two equal digests, whose probability we add to the bound.

**Lemma S2.1 (programming).** At the $r$-th new request, let the signer read $H$ at some points of a set $`\mathcal{Z}_r`$. Suppose that $`\mathcal{Z}_r`$ is determined by a tape $t_r$ that was unread before, and that $`\Pr[\mathfrak{p}\in\mathcal{Z}_r]\le p_Z`$ for every point $\mathfrak{p}$. Then writing a fresh value at each of those points just before it is read costs $4\sqrt{d_QQqp_Z}$, plus the flag that a signer has touched the point before.

*Proof.* In both games, switch to an oracle that answers 0 on $`\mathcal{Z}_r`$ until request $r$ is made. Until then $t_r$ is unread in the unswitched game, so each switch has $\vartheta=qp_Z$. Now nobody has read an unflagged point when the signer reaches it, so its value is independent of the whole state. Up to the flag, the two switched games therefore have the same distribution. ∎

### Reading the queries

[Zhandry's](https://eprint.iacr.org/2018/276) compressed oracle is the quantum form of lazy sampling. It behaves exactly as a random oracle does, while keeping a superposition of *databases* $\mathcal{D}$. A database has one *cell* for each point, which is either empty or holds that point's output, and at most $Q$ cells are filled. We use three results of [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270).

- Suppose that, whatever the other cells hold, filling an empty cell with a uniform value changes the truth of a property with probability at most $\varrho$. Then one query adds at most $\sqrt{10\varrho}$ to the norm of the part of the state that has the property (their Theorem 2.4).
- If a classical verifier runs last and makes $n_V$ calls, they agree with the measured database except with probability $2n_V/2^{256}$ (their Corollary 2.7).
- Running the compressed oracle takes time quadratic in $Q$ (their Theorem 4.2).

The first of these is a variant, for one query, of Theorem 5.17 of [Chung, Fehr, Huang and Liao](https://eprint.iacr.org/2020/1305), which gives $\sqrt{10k'\varrho}$ for a layer of $k'$ queries whose cells act separately. So such cells add only $\sqrt{k'}$ times as much as one cell. Our next lemma also treats a whole layer, with 6 in place of 10. But cells can interact, as when one's value is a digest in another's input. We set such values aside in sets $`\mathcal{M}_j`$, and pay for them query by query. For one query at a time, Lemma K4c of [our oracle lemmas](../quantum-proofs/quantum-oracle-kit.md#one-query-at-a-time) has the same 6, as a form of the lifting lemma of [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834).

**Lemma S2.2 (one layer).** Fix distinct points $`\mathfrak{p}_1,\ldots,\mathfrak{p}_{k'}`$, the database at all other points, and sets $`\mathcal{M}_j`$ of values, each of density at most $\vartheta$. Being empty is not a value. Call cell $j$ *marked* if its value lies in $`\mathcal{M}_j`$. Suppose that, for each choice of the marked cells and their values, a property either always holds, or holds exactly when some unmarked cell $j$ has its value in a set $`\mathcal{L}_j`$ of density at most $\varrho$. Let $\mathrm{P}$ be the property's projector, and $\mathrm{cO}$ the compressed oracle's action on the layer. Then

```math
\Vert\mathrm{P}\,\mathrm{cO}\,(1-\mathrm{P})\Vert\le k'\sqrt{12\vartheta}+\sqrt{6k'\varrho}.
```

*Proof.* Start with one cell, and take the answer register in the Fourier basis. Then $\mathrm{cO}=\mathrm{SOS}$. Here $\mathrm{O}$ multiplies each value by a character and fixes the empty value $\mathbf{o}$. The reflection $`\mathrm{S}=1-\mathbf{v}\mathbf{v}^{*}`$, with $\mathbf{v}=\mathbf{u}-\mathbf{o}$, swaps $\mathbf{o}$ with the uniform superposition $\mathbf{u}$. If $\mathrm{O}=1$, the query does nothing. Otherwise $`\mathbf{v}^{*}\mathrm{O}\mathbf{v}=1`$, and for the projector $\mathrm{L}$ on any set $\mathcal{L}$ of values,

```math
\mathrm{L}(\mathrm{cO}-\mathrm{O})=-(\mathrm{L}\mathbf{u}\mathbf{w}^{*}+\mathrm{LO}\mathbf{u}\mathbf{v}^{*}),\qquad\mathbf{w}=\mathrm{O}^{*}\mathbf{u}-\mathbf{u}.
```

The pair $(\mathrm{L}\mathbf{u},\mathrm{LO}\mathbf{u})$ has squared norm at most $`2\,\mathrm{dens}(\mathcal{L})`$, and the Gram matrix of $(\mathbf{w},\mathbf{v})$ has norm 3. So $`\Vert\mathrm{L}(\mathrm{cO}-\mathrm{O})\Vert^2\le 6\,\mathrm{dens}(\mathcal{L})`$. The same bound holds for $(\mathrm{cO}-\mathrm{O})\mathrm{L}$, which is the adjoint of this operator for the conjugate character. We also [check this numerically](../../code/signing/aes-proof-signature-hiding/quantum/cell_bounds.py).

Now let $\mathrm{M}$ be the projector on $`\mathcal{M}_j`$, and replace $\mathrm{cO}$ on cell $j$ by the contraction $\mathrm{B}=\mathrm{MO}+(1-\mathrm{M})\mathrm{cO}(1-\mathrm{M})$. Since $\mathrm{O}$ is diagonal, the difference is $\mathrm{M}(\mathrm{cO}-\mathrm{O})+(1-\mathrm{M})(\mathrm{cO}-\mathrm{O})\mathrm{M}$. Its two terms have orthogonal ranges, so its norm is at most $\sqrt{12\vartheta}$, and the products over the layer differ by at most $k'\sqrt{12\vartheta}$.

The product of the $\mathrm{B}$ preserves the marked cells and their values, so we may fix these. If the property then always holds, there is nothing to bound. Otherwise split $\mathrm{P}$ by the first unmarked $j$ whose value lies in $`\mathcal{L}_j`$. Before the layer that cell's value was outside $`\mathcal{L}_j`$, and $\mathrm{O}$ does not move it, so this part has squared norm at most $6\varrho$. There are at most $k'$ parts, with orthogonal ranges. ∎

Within a layer, the same point may be queried more than once. Because $\mathrm{S}^2=1$, repeated queries to a point compose into one query whose character is the product of theirs. The lemma therefore applies to every basis state of the query registers, each of which involves at most $k'$ distinct points.

### Proof of the theorems

We use these features of the format in S1.

- Addresses name the format, and the two $gid$ are distinct. We treat $sid$ as a fixed function that the adversary knows, and need no property of it.
- Each of the $N\le 2^{12}$ leaves is a chain of three calls, on blocks 0, 1 and 2 of its column, at addresses that name its position $p$.
- Call 0 of the transcript is keyed by the root $rt$, and each later call by the previous digest. The chain first absorbs $(gid,y,m)$ in the clear, where $m$ has 256 bits.
- A challenge and its tests are read from one cell, and the verifier checks every test.
- Parsing is injective and the padding is checked, so the verifier's calls determine a signature's bytes.
- The tape is read from points keyed by $z'$ that contain $tk$. In turn, $tk$ is a chain of four calls from $z'$ over $(bid,gid,y,m,aux,z)$, in the clear.

We also take two facts from Sections 3 and 4 of the main page.

**Fact 1 (from Theorem 1).** Fix $y$, a commitment $\mathcal{W}$ with columns at the positions $\mathcal{C}$, and the transcript up to call $i$. Then there is a set $`\mathrm{Bad}_i`$ of values of that call's cell, of density at most $\varepsilon$. If the verifier accepts, the opened set $J$ lies in $\mathcal{C}$ and no call is bad, then the extractor gives a witness. If $|\mathcal{C}|\le\ell$, then every last call that passes its tests and gives $J\subseteq\mathcal{C}$ is bad.

**Fact 2 (from Theorem 2 and the layout of S1).** If the challenges are functions of the earlier messages, the distribution of the verifier's view does not depend on the witness. Each column is uniform, and its blocks 0 and 2 depend on the tape alone. Given the view and the witness, block 0 of an unopened column has 256 uniform bits, from the rows with spares. Another 128 of its bits are fixed, because both sets have $l_r=3$ L-rows of pads (`lr` in part 4 of S1), and the third has no spare.

Steps 1 to 4 remove the secret keys, and give Theorem 6. Step 5 moves the signers' remaining calls into a table, and steps 6 and 7 extract.

*Step 1: tapes.* Give the signers private answers at the points keyed by a seed or a $z'$. These are the points of key generation, the first call for $tk$, and the tapes. This is a switch with $\vartheta=U/2^{256}$, and we flag two equal seeds or values of $z'$. A new request now gets a fresh tape, unless it has the same $tk$ as another request to that key. We draw these tapes in advance, as a list that new requests use in order.

For Theorem 5, we also switch the other three calls for $tk$ to private answers, one after another. Each switch has $\vartheta=q/2^{256}$, and collisions are flags of total probability at most $3q^2/2^{256}$.

Theorem 6 has no term in $\sqrt{q}$, so it needs another argument. In the game with fresh tapes, the chain's first digest $s$ is unread. The first call reads only $(bid,gid)$, so two requests to one key with the same build and set share $s$, and differ in their lists of three further blocks. We show that no two lists, however they are chosen, collide for many values of $s$. Except with probability $2^{-700}$, the function $H$ has two properties at the last three calls.

1. With the block fixed, no call sends $2^8$ keys to one digest. For a given block and digest, this fails with probability at most $1/256!$.
2. Fix two lists of blocks and one of the calls, so that each $s$ leads to a pair of points. Among the pairs whose points are distinct and collide, no $2^9$ are disjoint. There are $2^{256}$ pairs, so this fails with probability at most $`1/512!<2^{-3800}`$, for each of at most $2^{3082}$ choices.

By the second property, some $2^{10}$ points meet all the colliding pairs of a call. By the first, each point of the last call is reached from fewer than $2^{17}$ values of $s$, and the earlier calls add much less. So two such requests collide for fewer than $2^{27.1}$ values of $s$. Requests that name different builds start from independent digests $s$ and $s'$, and then the first property gives that bound for each $s'$. At most $qq_K/2$ pairs of requests share a key, which gives the term in $qq_K$. That term allows $2^{27}$ where $2^{26.1}$ is needed, and the slack covers the smaller flags and the refusals, which have probability at most $q2^{-250}$. In Theorem 5 they fit in the half of $\mathfrak{l}q^2/2^{256}$ that step 5 leaves over.

*Step 2: leaves.* Apply Lemma S2.1 to the three calls of the leaves in turn, adding the fresh digests to the tape. For block 0, let $`\mathcal{Z}_r`$ be the points whose block matches the column, so $p_Z=2^{-512}$. For blocks 1 and 2, the key must match too, and the block must match under some signer's wires, since $`\mathcal{Z}_r`$ is fixed before the request names its key. So $p_Z\le U2^{-704}$. We take $t_r$ to be the coefficients after the build has read them from the tape, so that $`\mathcal{Z}_r`$ does not depend on $bid$.

*Step 3: the view.* The leaves' digests no longer depend on the columns, so the challenges are functions of the messages. By Fact 2, we can draw the view first, without the witness, and then draw the rest of the rows from a second tape. The distribution is unchanged.

*Step 4: unopened leaves.* The witness now affects only which points are programmed for the unopened leaves. Switch those points back to $H$. Their spares, and the inner digests that we had written, are then unread, so a query hits a given signature's point with probability at most $2^{-256}$.

A union over signatures, of which there is one for each new request, would lose a factor $q$. But a query must also match other bits of the block. The view and the witness fix 128 bits of block 0 and all 512 of block 1. At an unopened position these are a combination, with nonzero coefficients, of the opened values, which are uniform given all that came before. So they are uniform and independent from one signature to the next. The 448 bits of block 2 are values of the masks, which each tape draws afresh. So they too are uniform and independent from one signature to the next, and they are independent of the inner digests.

We raise a flag if seven signatures share the fixed bits of block 0 at one position, an event of probability at most $`N\binom{q}{7}2^{-768}<2^{-110}`$, or if two share a later block, an event of probability at most $Nq^22^{-448}$. The switch acts only on histories without this flag, and after it the switched set is empty. Until the flag is raised, a query on block 0 hits no more than six signatures, and a query on a later block no more than one. Hence $\vartheta=6/2^{256}$, and the switch costs $2\sqrt{6}<5$ in units of $\sqrt{d_QQ/2^{256}}$. This game and the one that switches on every history differ only when the flag is raised.

We have reached the simulator of Theorem 6. The switches so far cost less than $2(\sqrt{U}+3)$ in those units. Since $q\le 2^{30}q_K$, the term in $qq_K$ has a slack of at least $2^{-4.1}q^2/2^{256}$, which covers the new flag.

*Step 5: nodes and transcript.* Apply Lemma S2.1 level by level. In the tree, the children must match, so $p_Z=2^{-512}$. In the transcript, the key must match, so $p_Z=2^{-256}$ for call 0 and $2^{g_i-256}$ for the call after call $i$. With the three switches of step 1, these make up $\mathfrak{a}$. When requests mix the two sets, we treat the $q_1$ short and $q_2$ fast ones separately. Their transcripts cost $78\sqrt{q_1}+51\sqrt{q_2}\le 93.2\sqrt{q}$ in place of $78\sqrt{q}$, which $\mathfrak{a}=2^7$ still covers. Then switch the nodes off the opened paths back to $H$, with $\vartheta=q2^{-512}$. All the switches together have cost at most $\mathsf{b}$.

The signer now reads no secret key, and uses $H$ only for $sid$. It keeps a *table* of the calls that verify its signatures, and of its failed nonces. Its *labels* are the siblings, and the digests of the verifying calls before call $`i_{\mathrm{max}}`$. The label from call $i$ is uniform given an event of probability $2^{-g_i}$, so it equals a given string with probability at most $2^{g_i-256}$, and this is the weight that $\mathfrak{l}$ gives it. We flag two equal labels at one address, which has probability at most $\mathfrak{l}q^2/2^{257}$.

*Step 6: bad databases.* Run $H$ as a compressed oracle with database $\mathcal{D}$. The cell of a call that gives a challenge holds its whole output. For any other call it holds the digest, and the rest of the output, which the format never reads, is a fixed function like $sid$. Points in the table are answered from the game's history $\mathfrak{h}$, and touch no cell.

We read a database backward, as in the classical proof. A *slot* is a place in an input that the format fills with a digest other than $sid$. A call has at most three, and each names the address of the call that should have produced it. A slot that holds a label of that address *resolves* to the table's call, or to nothing if the label is a sibling. Any other slot resolves to the entry of $\mathcal{D}$ with that address and digest if there is exactly one, and otherwise to nothing. A call of the transcript that resolves back to call 0 thus determines $gid$, $y$ and the transcript so far. It also determines a commitment $\mathcal{W}$, the columns that resolve from $rt$, and hence its set $`\mathrm{Bad}_i`$.

The property $`\mathrm{P}_{\mathfrak{h}}`$ holds if some entry of $\mathcal{D}$ has a label of its address as its digest, or lies in its $`\mathrm{Bad}_i`$. The property Col holds if two entries at one address have the same digest.

For a layer of queries, apply Lemma S2.2 at each $\mathfrak{h}$. Let $`\mathcal{M}_j`$ be the values whose digest is in a slot of a queried point or of another entry, so $\vartheta=3Q/2^{256}$. No slot resolves to an unmarked cell, so the marked cells fix every $`\mathrm{Bad}_i`$. An unmarked cell matters only if it hits a label or its own $`\mathrm{Bad}_i`$, so $\varrho=\varepsilon'$. By Cauchy–Schwarz, the layers together add at most $\sqrt{6d_QQ\varepsilon'}+6\sqrt{Q^3/2^{256}}$ to the norm of $`\mathrm{P}_{\mathfrak{h}}`$. Taken query by query, Col reaches norm at most $Q\sqrt{6Q/2^{256}}$.

A request moves no cell. Its new labels are independent of the state, and $`\mathrm{P}_{\mathfrak{h}}`$ changes only if one of them equals one of the at most $4Q$ digests and slots in $\mathcal{D}$. So it adds at most $4\mathfrak{l}Q/2^{256}$ to the squared norm.

To combine the two kinds of increment, let $A$ be the sum of those to the norm so far, and $B$ the sum of those to its square. The norm stays at most $A+\sqrt{B}$, because $(A+\sqrt{B})^2+s\le(A+\sqrt{B+s})^2$. With $x=\sqrt{Q^3/2^{256}}$, the norm of $`\mathrm{P}_{\mathfrak{h}}`$ therefore ends at most $\mathsf{a}-x$. This number is at least $6x$, so $`\mathrm{P}_{\mathfrak{h}}`$ or Col holds at the end with probability at most $(\mathsf{a}-x)^2+6x^2\le\mathsf{a}^2$.

For sequential queries, Theorem 2.4 of Don, Fehr, Majenz and Schaffner can replace our lemma. The values that matter are those in $`\mathcal{M}_1`$ or $`\mathcal{L}_1`$ and those that repeat a digest of $\mathcal{D}$. This gives Theorem 5 with 10 in place of 6.

*Step 7: the forgery.* Run the verifier on an accepted signature, and measure $\mathcal{D}$. Except with probability $2n_V/2^{256}$, each of its calls is in the table or in $\mathcal{D}$. This and the flags make up $\mathsf{f}$. None of the calls is a failed nonce, which the verifier would reject. Outside $`\mathrm{P}_{\mathfrak{h}}`$, Col and the flags, each slot that the verifier computed resolves to its own call, and a call in the table leads back only to calls of the same signature. There are three cases.

- If call $`i_{\mathrm{max}}`$ is in the table, all the calls belong to one issued signature. So do $y$, $m$ and every byte, and this is no forgery.
- Otherwise, if $rt$ is a label, only that signature's $\ell$ opened columns resolve. Then call $`i_{\mathrm{max}}`$ is bad by Fact 1, which we have excluded.
- Otherwise, every call of the transcript is in $\mathcal{D}$ and none is bad, so the extractor gives a witness.

This last game is the inverter $\mathcal{I}$. To invert one image, it plants that image among the $U$ keys. Lemma 4 applies to a quantum inverter because it does not rewind, and makes three classical queries. ∎

### The inverter's cost

The inverter has to answer each query as the last game does. We count its circuits in the units of Jaques et al.: every Clifford gate, T gate and measurement is one gate of depth 1, and an AND into a fresh wire takes 15 gates and depth 8. We charge 6 gates and depth 6 to undo an AND by measurement. [A program](../../code/signing/aes-proof-signature-hiding/quantum/inverter_cost.py) builds the two circuits below gate by gate, checks them on basis states and counts them. The figures here are for suite C, and S13 gives those for the longer points of suite P.

**What must be stored.** The extractor takes the challenges and messages from the forgery, and reads $\mathcal{D}$ only to resolve the columns from $rt$. So only the cells of leaves, nodes and roots need a record. Cells are independent, and a cell that is never measured behaves as a random oracle does, so the inverter answers all the others from its own oracle.

That oracle also supplies most of the table. Let it take a selector beside the point, and return a uniform value for selector 0, a uniform value that passes the call's tests for selector 1, and one that fails them for selector 2. The simulated signer draws the least good nonce from its geometric distribution, and reads the values that it writes at selector 1. A failed nonce is a point that differs from a table entry only in a smaller nonce, and is answered at selector 2. Nothing reads selectors 1 and 2 at a point before the table covers it, so outside the flags these answers have the distribution of fresh values. The exception is the last call of an opened leaf, whose digest was drawn before its column was known, and is stored. The table thus lists the points that verify each signature, at most 232 of $a=832$ bits each, and $\ell$ digests of $n=256$ bits.

**The record.** Hold each cell in the Fourier basis, as in Lemma 1 of [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md). An empty cell is zero, and a query XORs its answer register, after a Hadamard transform, into the cell. Like Zhandry, we keep the nonzero cells in a list sorted by point, so that the memory depends only on its contents. At query $s$ the list has $s$ places, each with a flag, a point and a value, and the last place is empty. The query at $x$ has four steps.

1. XOR $x$ into every place. Compare by a tree over the bits, at two ANDs per bit, to mark the places after $x$ and to learn whether $x$ is present.
2. If $x$ is absent, move all the marked places up by one, at once, through spare registers. The place of $x$ is now the last unmarked one, and holds zero in place of its point.
3. Erase the bit that says whether $x$ was present, using that place's flag. Then erase every flag, by testing its value for zero.
4. If the query is for the record, XOR the answer register into the value at the place of $x$. Run steps 3, 2 and 1 backward, which closes the gap if the value is now zero.

A place takes about $6a+5n$ ANDs, each undone once: $4a$ to compare twice, $2(a+n)$ to move twice, and $3n$ for the flags and the write. With the copies that let all places work in parallel, this is 159,545 gates, or $2^{17.3}$, and the sum over $s\le Q$ is $2^{16.3}Q^2$. The depth is $893+16\log_2s$, which is $2^{10.9}$ near $s=2^{64}$. Lemma 7 of the same page shows that a simulator which fixes its wires before each query needs quadratically many gates, and its Lemma 6 removes them if quantum data too can be addressed in superposition.

**The table.** It is classical, so the gates may depend on it. Every point in it has a field of fresh random bits at a place that its address names: the key, a child's digest or the column's values. No two entries share a field, since each digest fills one slot. Read that field first, and build the binary tree that branches on the bits where the points differ. One AND per branch gives each entry a wire, and exactly one of these is set. CNOT gates from that wire write the entry's point, one for each set bit, into a register that 32 entries share. The registers are XORed together along a tree, the result is compared with the query, and everything is undone. This takes about $a+150$ gates for an entry, and $2^{17.8}$ for a signature.

The depth follows the height of the tree. Among $N'$ entries, a leaf deeper than $\log_2N'+t$ needs $t$ other entries that first differ from it at distinct bits beyond the first $\log_2N'$. That has probability at most $3.5N'2^{-t(t+1)/2}$, which is below $2^{-49}$ for $t=17$ and $N'=2^{102}$, and a higher tree is only slower. A level takes depth 16, there and back, which makes 1,904 for the 119 levels. Copying the bits of the query, writing the entries, XORing the registers and comparing take 654 more, so a lookup has depth about 2,560. We allow $2^{16}$ gates and depth $2^9$ more for reading the address, comparing nonces and steering the answer, which gives $2^{11.6}$. With QRAM, the random field addresses a hash table, and only the comparison and the allowance remain.

**The total.** Each query makes one call of the inverter's oracle, in place of the adversary's call of $H$. The queries of a layer look up the table side by side, and pass through the record one after another. The rest is classical: the simulated signings, which take no longer than the real ones that the adversary waits for, and the reading of the measured record. The main page bounds that work by $2^{120}$ steps, for a classical key term of $2^{-105}$.

### Two extensions

A long message is hashed before it is signed, and a collision with a requested message would give a forgery. Here too, classical requests should cost less than quantum queries. [Hamoudi, Liu and Sinha](https://eprint.iacr.org/2024/360) (their Theorem 6.1) show that $Q$ quantum and $q$ classical queries find a collision of $n$-bit values with probability $O((q^2+qQ^2+Q^3)/2^n)$, which is tight. Their proof weighs a collision by how its points were queried. The next lemma uses the same plan, with explicit constants.

**Lemma S2.3 (collisions with requests).** Let $H'$ be a random oracle with 256-bit outputs, applied as one call and not as a chain. The adversary makes $Q$ quantum queries and $q$ classical ones, the requests, and then names a last point. Two distinct points among the requests and the last point collide with probability at most

```math
\big(Q\sqrt{24}+\sqrt{8(q+1)}\big)^2(Q+q+1)/2^{256}.
```

At $q=2^{94}$ and $Q\ll q$, this is $(Q\sqrt{24/2^{162}}+2^{-32.5})^2$.

*Proof.* Count the last point as a request. Keep a classical list of the requested values, and a compressed database $\mathcal{D}$ for the other points. Our bound for moving a cell to the list loses a factor 2, so we give a collision a weight that halves with each move. A request at a listed point is answered from the list, and changes nothing. A basis state has weight 1 if the list has a repeat, two points with one value, and then keeps that weight. Otherwise its weight is 4 if $\mathcal{D}$ has a collision, or else 2 if a value of $\mathcal{D}$ is in the list, or else 0. Let $\Theta$ be the expected weight, which bounds the probability that we want, and let $\vartheta=(Q+q+1)/2^{256}$.

Take a quantum query, while the list has no repeat. The square root of the weight is $`\mathrm{W}=\sqrt{2}\,\mathrm{P}_{\mathrm{bad}}+(2-\sqrt{2})\,\mathrm{P}_{\mathrm{col}}`$, where the two projectors are on weight at least 2 and on weight 4. On the queried cell, each is constant or projects on a set $\mathcal{L}$ of density at most $\vartheta$. As $\mathrm{O}$ commutes with $\mathrm{L}$, the commutator $[\mathrm{L},\mathrm{cO}]$ is $\mathrm{L}(\mathrm{cO}-\mathrm{O})(1-\mathrm{L})-(1-\mathrm{L})(\mathrm{cO}-\mathrm{O})\mathrm{L}$. Its two terms have orthogonal domains and orthogonal ranges, so by the bound for one cell in Lemma S2.2 its norm is at most $\sqrt{6\vartheta}$. Hence $\Vert[\mathrm{W},\mathrm{cO}]\Vert\le 2\sqrt{6\vartheta}$, and $\sqrt{\Theta}$ grows by at most that.

A request at a new point applies $\mathrm{S}$ to its cell and measures it. If the rest of $\mathcal{D}$ already gives a positive weight, the weight cannot grow. Otherwise the cell has weight 4 on the other values of $\mathcal{D}$ and 2 on those of the list, and the move halves both. For any set $\mathcal{L}$ of values, $`\Vert\mathrm{LS}\psi\Vert^2\le 2\Vert\mathrm{L}\psi\Vert^2+4\,\mathrm{dens}(\mathcal{L})\Vert\psi\Vert^2`$. So $\Theta$ grows by at most $8\vartheta$. The two kinds of increment combine as in step 6. ∎

The simulator of Theorem 6 is given $pk$ and $m$. We expect that a signature also hides those from someone who does not know $pk$, and can sketch why.

**Lemma S2.4 (unknown $pk$; a sketch).** Suppose that the adversary is not given the public keys, that the signer returns only a signature's bytes and not the calls that verify it, that $U\le\mathfrak{l}q$, and that $sid$ is the format's call of $H$ on $(pk,m)$. Then signatures in the short and fast sets can be simulated from just the parameter set and which requests repeat, with error at most

```math
U\,\mathrm{Adv}^{\mathrm{prp}}+U/2^{128}+\mathsf{b}+2\mathsf{f}+4\sqrt{d_QQ\mathfrak{l}q/2^{256}}.
```

*Proof sketch.* After step 5, the bytes of a signature come from the tape alone. Replace each $pk$ by a uniform string, through a reduction to AES that pays for the same lookups as $\mathcal{I}$. Switch the points for $sid$, and then drop the table. Each of these points holds an unread $pk$, $sid$ or digest, so $\vartheta\le\mathfrak{l}q/2^{256}$. ∎

Its oracle terms stay below 1 up to $2^{71.5}$ queries at $q=2^{94}$, and up to $2^{86.5}$ at $q=2^{64}$. The sketch fails for the plain profile, which sends the coefficient $V[d]$ that the verifier would otherwise derive.

### Where it stops

Three improvements would tighten the bounds. A term $Q^2d_Q$ in place of $Q^3$ would help against very shallow adversaries. An inverter that sorts the queries of a layer, and merges them with its record and table in one pass, would pay once per layer where ours pays once per query. And a reduction that needs no record would shrink the key term further. [Baum et al.](https://eprint.iacr.org/2026/164) have one for version 2 of FAEST (their Lemma 59), and [note 000006](../../../000006-faest/README.md#quantum-bounds) takes the same route for version 3. It replaces the public key by a random string, and needs a good share of strings to have no preimage. FAEST arranges that by excluding a quarter of its keys, at a factor 4 in the bound. We could do likewise, or add a third AES block.

Our quantum proofs also leave open stolen seeds, hidden keys and other relations, the plain profile in suite C (Theorem 11Q of [the page on the second form](aes-signature-residue-tail.md) treats it for whole calls), long messages or statements hashed by a chain of calls, faults, requests in superposition, and computing $H$ in a circuit.

The code for this page is in [its own folder](../../code/signing/aes-proof-signature-hiding).
