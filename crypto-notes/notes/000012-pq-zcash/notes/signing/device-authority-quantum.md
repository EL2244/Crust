# Spend authority from a stateless hash-based signer, against quantum queries

A hardware wallet, or *device*, has a seed, a screen and a button. Nearly everything else that it knows comes from the *host*, the computer that drives it, which may be malicious. *Spend authority* is the promise that an account still loses no more than its owner saw on the screen and approved. Can hashes alone keep that promise, for a device that remembers nothing between uses, against an attacker who queries the hash in superposition? We study the device of [the registry design](../systems/registry-specification.md), a shielded ledger that checks a hash-based signature inside each payment's proof, and we call that page "the specification".

An unforgeable signature is only part of the answer. The host decides which keys the device derives, stores its sealed data and supplies what it hashes. So we analyze the whole device, in two steps.

The first step shows that a forger must win one of three searches. It can look for a seed. It can look for a secret derived from a seed. Or it can look for a hash input with a lucky output: one that matches a value inside a signing key, or a message digest for which earlier signatures have already revealed every secret needed. If one guess succeeds with probability $e$, then $T$ quantum queries succeed with probability at most about $4T^2e$, and Theorem 1 combines three such terms. Every hash input inside a signing key names the key and the place, so a guess aims at about one value however much has been signed. With 128-bit values, the bound reaches 1 near $T=2^{63}$.

The second step asks what a signature means. The device rebuilds the message that it signs from the notes and outputs that it shows. So a host that cannot forge needs a hash collision to have one spend shown and another put on chain. Theorem 2 concludes that an account loses at most what was shown, that the payments shown are outputs of the transaction, and that no shielded transaction runs twice. The argument is modular, so another signature scheme can be substituted.

Here is what the two theorems give together, for $2^{30}$ keys that sign up to $2^{64}$ messages each, and up to $2^{103}$ hash calls by honest devices and verifiers, not counting the signing itself. The last column is $\log_2T$ where the bound on theft reaches 1, with the hashes modeled as random oracles ([script](../../code/signing/device-authority-quantum)).

| Parameter set | Bits per value in the key | Bits per digest | Hash calls to verify | Attacker | Bits |
|-|-|-|-|-|-|
| The specification's 640-call set (C640) | 128 | 256 | 640 | classical | 127.5 |
| | | | | quantum | 62.9 |
| | | | | quantum, in $2^{40}$ rounds of parallel queries | 85.9 |
| A wider set (D4u) | 194 | 352 | 1,155 | quantum, in $2^{62}$ rounds | 128.8 |
| A still wider set (Q3u) | 260 | 384 | 2,135 | quantum | 127.4 |

The two wider sets are calculations, for a compression function wider than BLAKE3's. In their codes the first letter names the profile of Section 1 (D for PD, Q for P2), the digit is the number of children of a node, and u or c says whether the one-time keys are uncoded or coded. The last set also has 48-byte keys, since 32-byte derived keys, with $2^{40}$ of them to aim at, would leave 106.9 bits (Section 6).

Theorem 2 takes the witness of each accepted proof as given. It assumes that the ledger lets no note or transparent coin be spent twice, and that the hardware makes no faults. It also assumes that a session with the device acts as one atomic call (Assumption R), and needs the additions to the specification in Section 7. The specification's device reads each item of a request once, and its lemma on atomic calls gives the assumption. Section 8 treats a device that parks data with the host and fetches them again. It gives a rule for such sessions and proves that the rule implies the assumption, for a program that acts as the specification's call does. It is open whether the specification's calls can be written to meet the rule. Both results are for a host that does not see how long the device computes.

Theorem 3 bounds the probability of raising a payment's fee without its secret salt, in a game where that salt is uniform. Section 5 sketches why collision resistance is really needed.

The signatures follow the hypertree of SPHINCS+, by [Bernstein et al.](https://eprint.iacr.org/2019/1086) Giving each hash call its own address is the defense of [Hülsing, Rijneveld and Song](https://eprint.iacr.org/2015/1256) against multi-target attacks. [Hülsing and Kudinov](https://eprint.iacr.org/2022/346) prove SPHINCS+ secure from stated properties of its hash functions. We work directly with oracles, as [Eaton](https://eprint.iacr.org/2017/607) does in a quantum bound for the stateful scheme LMS that stays tight for many keys.

## 1. The model, the keys and the signatures

### The oracles

We use model M of [the oracle lemmas](../quantum-proofs/quantum-oracle-kit.md). BLAKE3's compression function $F(\mathsf{cv},\mathsf{block},t,\mathsf{len},\mathsf{flags})$ is a random oracle with 512-bit outputs, and $h_t(k;m)=F(k,m,t,64,27)$ is one keyed call with tweak $t$. Our signatures let a forger choose the key input, and the signer reads all 512 output bits, so this is [an assumption about BLAKE3](../systems/hash-modes.md). Three more hashes are random oracles as wholes: $\mathrm{H2}$ derives keys, $\mathrm{B2}$ hashes transactions, and $\mathrm{G}$ serves the delivery of payments.

An oracle's input is a *point*, and its whole output there is a *cell*. The first $n_d$ bits of a cell are its *digest*, and $p=2^{-n_d}$. The tweak splits the points of $F$ into *families*. The signature uses family 1 for the nodes of a key, family 2 for message digests and family 10 for the signer's PRF. The ledger uses family 0 for its named hashes (such as $`H_{\mathrm{msg}}`$), their domain keys $`K_{\mathrm{dom}}`$ and its PRF, and families 3 and 4 for trees and hash chains. Families 5 to 9 belong to proofs and play no part here.

The attacker $\mathcal{A}$ makes $T$ quantum queries in at most $D$ parallel rounds, and $D$ always stands for $\min(D,T)$. It exchanges classical messages with a classical challenger $\mathcal{C}$. Control is classical, as in [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md): the width of each round and the order of rounds and messages are chosen classically, which the collision bound of Section 3 requires. A count of bits says where a bound reaches 1, rounded down, unless 1/2 is named. We use three *profiles*. P1 is the specification as written, with 256-bit digests. P2 has 384-bit digests and aims at $2^{128}$ quantum queries. PD has 352-bit digests and aims at $2^{128}$ queries in $2^{62}$ rounds.

### The device's keys

From its seed the device derives a signing key $\mathsf{sk}$ for each network, key branch, index, type and parameter set. There are two types: a *direct* key signs for itself, and a *chain* key only certifies a delegate's key. The device also derives a *contact key*, and a device key $\mathsf{dev}$ for each network, key branch and index. From $\mathsf{dev}$ come the *use keys*, among them a blob key. From $\mathsf{sk}$ come a public identifier $\mathsf{pid}$ and, by calls in family 10, all the secrets of the signature scheme.

Since it keeps no state, the device leaves its records with the host. An account's description is sealed as a *blob* under the blob key, and a payee's under the contact key. Write $`\mathrm{H2}_K(\mathsf{tag},\ldots)`$ for $\mathrm{H2}$ at the point $(\mathsf{tag};K,\ldots)$. Sealing is the deterministic authenticated encryption of [Rogaway and Shrimpton](https://eprint.iacr.org/2006/221):

```math
\mathrm{SIV}(K;\mathsf{tag},\mathsf{ad},z)=\mathsf{mac}\,\Vert\,\big(z\oplus\mathrm{H2}_K(\text{pad},\mathsf{tag},\mathsf{mac})\big),\qquad\mathsf{mac}=\tau\text{ bits of }\mathrm{H2}_K(\text{mac},\mathsf{tag},\mathsf{ad},z).
```

The secret keys are of two kinds. Calls under $\mathsf{sk}$, $\mathsf{dev}$, a blob key or a contact key name no $\mathsf{pid}$, so one guess is tested against every such key of the same purpose. These are the *wide* keys. Calls under the keys below $\mathsf{sk}$ do name a $\mathsf{pid}$, and these are the *named* keys.

Apart from these keys and the signature's own secrets, everything that the device derives is *handed out* to the attacker, since spend authority does not need it secret. That covers an account's view seed $\mathsf{vs}$ and the contributions to it; restore tags and displayed codes; the keys for tags, channels, tokens, account words and sessions; and the seeds of *hot* accounts, which a host holds. It also covers the randomness behind transparent keys and signatures, since the specification leaves that scheme open and our theorems concern shielded accounts. The identifiers of parameter sets are public constants, computed before the game in family 10 under a purpose of their own. We omit the tags with which the device compares its two signing passes (rule D5 of the specification), since they change no message without faults.

### Signatures that open a graph

A signing key is a graph. Each node has a short *label*, which is the hash of a value $x$ and a block made from its children's labels. The root's label is in the public key. To *open* a node is to reveal its hash input. A signature opens nodes from the root down, and the verifier hashes each opened node and compares the result with the label that it read higher up. We call each of these hash calls a *row*. (A signature's total of rows also counts one call for the message digest.)

For a small case, take layers of four nodes, each with a secret $x$ and with all four nodes of the next layer as children. The base-4 digits of a message digest choose one node in each layer, and the signature opens those. Any other string of digits passes through a node that is still shut, so a forger must find an input for one of the labels by itself. After many signatures, though, a new string may pass through opened nodes only. We say that it is *covered*.

A [walk](walk-signatures.md) puts this off by widening the layers, so that a node is named by a window of the last $w$ digits. A [ladder hypertree](ladder-hypertree-signatures.md) then spreads the signatures over $2^{60}$ or more walks. Each of its levels is a public *selector* tree over one-time keys called *ladders*, and a ladder signs the first node, or *head*, of the tree or walk below it. The head is hashed with a counter until the output decodes to a *pattern*, a set of the ladder's nodes, and those nodes are opened.

One proof serves all of these schemes, so we list just what it uses. In a *row scheme*, a key $u$ has a $\pi$-bit identifier $\mathsf{pid}$, parameters $\mathsf{par}=(\text{type},\text{set})$, and a finite directed acyclic graph that does not depend on the type. Node $v$ has an *address* $(t_v,a_v)$, with $t_v$ in family 1, and an *honest point*

```math
\alpha_v=(t_v;\ x_v\Vert a_v\Vert\mathsf{pid};\ B_v).
```

Its label $y_v$ is the first $n$ bits of $F(\alpha_v)$, and the public key is $`\mathsf{ak}=y_{\mathrm{root}}\Vert\mathsf{pid}\Vert\mathsf{par}`$. Five conditions hold.

**G1 (addresses).** Different nodes of a key have different addresses.

**G2 (nodes).** The block $B_v$ is a public function of the children's labels. At a *secret* node, $x_v$ is $k\ge n$ bits of family-10 cells, used for nothing else. At other nodes $x_v$ is fixed, apart from a head's counter, and for uniform labels $B_v$ takes any given value with probability at most $2^{-n}$. Named keys are called at no more than $`N^{*}`$ pairs (purpose, address). Here $`N^{*}`$ is the expected number of honest points of a key, whether or not a signer ever computes them.

**G3 (heads).** At a head, which is never the root, $x$ is a 32-bit counter. A partial function $\mathrm{dec}$ maps cells to patterns of the ladder above. That ladder signs no other head, and its secret nodes belong to no other ladder or walk. Let $`c^{*}`$ be the least counter whose cell decodes. All the points with counter at most $`c^{*}`$ are called honest, $\alpha_v$ is the one at $`c^{*}`$, and its pattern is the *honest pattern*. A uniform cell decodes with probability at least $2^{-16}$, and to any one pattern with probability at most $\pi_h$. Every node of a pattern is secret, and no pattern of a ladder lies properly inside another.

**G4 (signing).** To sign $m$, take as $R$ the first $\rho$ bits of a family-10 cell named by $(\mathsf{ak},m)$, and find the least 32-bit counter $c$ for which $\mathsf{D}=h_2(R\Vert c;\mathsf{ak}\Vert m)$ is *accepted*. Accepted values have density $2^{-g}\ge 2^{-16}$. A uniform accepted value gives a uniform index, which picks one of $M$ walks, and $L'$ independent uniform digits in base $a$, which name one node in each layer of that walk. The walks have window $w$, and their layers 1 to $L'$ are secret. Layer 0 is a single node, which is a head or, in a scheme with no heads, a secret node. The secret nodes named form $\mathrm{path}(\mathsf{D})$. A signature carries $R$ and $c$, and opens $\mathrm{path}(\mathsf{D})$ and some nodes of $\mathrm{Up}$, the set of all non-secret nodes and all nodes of honest patterns.

**G5 (verifying).** The verifier $\mathrm{Vf}(\mathsf{ak},m,\sigma)$ checks $\mathsf{par}$. It computes $\mathsf{D}=h_2(R\Vert c;\mathsf{ak}\Vert m)$ itself, by one *digest call* on the $R$ and $c$ in $\sigma$, and checks that $\mathsf{D}$ is accepted. It has one row for each node of the selector paths, heads and ladder roots that $\mathsf{D}$ names, of each such ladder's pattern, and of $\mathrm{path}(\mathsf{D})$. It decodes a ladder's pattern from the output of the head row below, and rejects if that fails. A row's point has the address and $\mathsf{pid}$ of its node. There is an order of the rows, with each head after all the rows of the ladder above it, that has this property: if all the rows before a non-head row for $v$ are the points $\alpha$ of their nodes, then the first $n$ bits of that row's output are compared with $y_v$.

A forger's *targets* at $v$ form the set $\mathrm{Tg}(v)$ of cells that begin with $y_v$ or, at a head, that decode to the honest pattern. This set has density at most $e_n=\max(2^{-n},\pi_h)$.

The *640-call set* is the main ladder hypertree. It has $n=128$, $k=136$, $\pi=88$, $\rho=224$, $M=2^{60}$ and $(a,w,L',g)=(4,4,75,8)$. Its encoding gives G1, and every non-secret block shows at least two labels, as G2 needs. Each of its ladders signs one head, with a pattern of that ladder's own secret nodes. Lemma 1 of [the hypertree's page](ladder-hypertree-signatures.md) gives G5 and the other clauses of G3 on patterns, for its coded ladders and also for its skip ladders. A walk signature by itself is a row scheme with no heads, in which a selector tree leads to the secret first node of each walk. The main set of [that page](walk-signatures.md) has $M=4^4$ walks, $(a,w,L',g)=(4,4,91,12)$, $n=128$, $k=168$ and $\pi=64$. In its letters, $M=a^h$ and $L'=\ell$. We move its tags to families 1, 2 and 10, and its whole address lies in the tweak.

In any row scheme, a valid signature is either covered or hits a target.

**Lemma 1 (cover or hit).** Let a set $\mathrm{Rl}$ of a key's nodes contain $\mathrm{Up}$, no other ladder node, and some nodes of the walks. Let the oracle answer the honest points of these nodes honestly. Suppose that $\mathrm{Vf}(\mathsf{ak},m,\sigma)=1$, with digest $\mathsf{D}$. Then either $\mathrm{path}(\mathsf{D})\subseteq\mathrm{Rl}$, or some row has a point $\xi$, with the key's $\mathsf{pid}$ and the address of a node $v$, whose value is in $\mathrm{Tg}(v)$ and which is not an honest point of a node of $\mathrm{Rl}$.

*Proof.* In the order of G5, take the first row that is not $\alpha_v$ for a node $v\in\mathrm{Rl}$. If there is none, then $\mathrm{path}(\mathsf{D})\subseteq\mathrm{Rl}$. If it is not a head, then its value begins with $y_v$ by G5, and $\alpha_v$ is the only honest point at its address by G1. If it is a head, then all the rows of the ladder above are at nodes of $\mathrm{Rl}$, and the only secret nodes of that ladder in $\mathrm{Rl}$ are those of the honest pattern. So by G3 the head's pattern lies inside the honest one, and hence equals it. The honest points with counters below $`c^{*}`$ decode to nothing, so $\xi$ is none of them. ∎

### Rules for the device

An account is named by its *policy* $\mathsf{pol}$, the root of a tree of eight leaves that list the keys that may spend. The device signs in three calls. *Approve* signs a payment. *Certify* lets a delegate's key spend until some date. *Sign root* signs an account id $`\mathsf{aid}=\mathrm{H2}_{\mathsf{vs}}(\mathsf{pol})`$ with a Merkle root of *handles*. A handle $\eta$ is the short name of an address, the hash of a *body* that gives it. A payer checks that signature against a *contact id* $\mathsf{cid}$, which hashes $\mathsf{aid}$ and the identity keys of each of the payee's *quorums*, the sets of members who can spend at any date.

The theorems use the following rules, which Section 7 compares with the specification. Most of them say that keys and hash inputs with different purposes are kept apart.

- **R1 (names).** Each input in family 10 names its purpose. Under a named key it also names $\mathsf{pid}$ and the full address, or $(\mathsf{ak},m)$. Different purposes have different $\mathrm{H2}$ tags, and different parameter sets have different identifiers in $\mathsf{par}$.
- **R2, or XK (other uses of the seed).** The seed enters no other function except through listed calls, such as a derivation of transparent keys under a hash of its own. Each of these is one more oracle $\mathrm{Xk}$, whose outputs are handed out. The hashes inside the KEM and transparent signing form an oracle $\mathrm{Ox}$, which the proofs ignore because its inputs are handed-out values.
- **R3 (own key).** A key $\mathsf{sk}$ signs only under the $\mathsf{ak}$ that it gives itself. That $\mathsf{ak}$ is recomputed in the same call, or sealed as in Section 2, or taken from a blob that the device issued and that names this firmware build's *fingerprint*, a hash of what it computes from a public seed. Key generation names the build.
- **R4 (what is signed).** A key signs only the full digest of a hash call recorded in the same request. That call is $`H_{\mathrm{msg}}`$ in approve, $`H_{\mathrm{cert}}`$ in certify, and $\mathrm{H2}(\text{root tag};\mathsf{aid},\text{root},\text{class},I)$ in sign root, for handles of a given class and time interval $I$.
- **R5 (handle roots).** A handle root is a tree of whole $\mathrm{H2}$ or $\mathrm{G}$ digests, with nodes and leaves of different types. Each leaf is a handle, the hash of one, or a hashed padding tag.
- **R6 (widths).** Seeds are uniform. Seeds and wide keys have at least $\kappa$ bits and named keys have $k'$, each cut from bits used for nothing else.
- **R7 (review).** The device's sessions satisfy Assumption R of Section 3. State that it parks with the host, or *pages out*, holds no secret key, $x_v$ or $R$.
- **R8 (encodings).** Inputs of $\mathrm{B2}$, $\mathrm{H2}$ and $\mathrm{G}$ are typed and injectively encoded. This includes every node under a transaction's $\mathsf{txid}$ and $\mathsf{sighash}$, with its payer indices, header fields and transparent digests. Those nodes are whole digests, as are $\eta$, $\mathsf{cid}$, $\mathsf{aid}$, $\mathrm{H2}(\mathsf{vs})$ and the $\mathrm{H2}$ value under leaf 7 of $\mathsf{pol}$.

The rest of this section checks two details, which a first reading can skip: that the wider ladders of Section 6 give row schemes, and that long inputs may be hashed in two stages.

### Ladders of any arity and width

The simplest ladder is the small case above, with one node opened in each layer. A *coded* ladder opens several nodes in each layer. Their blocks are Reed–Solomon shares of the next layer's labels, so whichever nodes are opened, the verifier can interpolate all those labels.

Fix an arity $`a\in\{2,3,4\}`$ and a label width $n$. A block has $a$ slots of $n$ bits at fixed places, and its other bits and unused slots are constants. The levels, selector trees, heads, walks and order of rows are those of Section B of [the ladder hypertree](ladder-hypertree-signatures.md), with $a$ children in place of four. A 4-ary tree of odd height starts with a node of two children, and a ternary level has $3^s$ ladders under $s$ selector rows.

The ladder $\mathrm{CL}(b_1,\ldots,b_J;g)$ opens $b_j$ nodes in layer $j$, and we write CL1 if every $b_j$ is 1. Layer 0 is the ladder root, with $b_0=1$, and layer $j$ has $`W_j=a\,b_{j-1}`$ nodes, where $`b_j<W_j\le 16`$. The nodes of layers 1 to $J$ are secret, and the ladder root is not. For $`i<b_{j-1}`$, let $`A_{j,i}`$ be the block of the labels of nodes $ai,\ldots,ai+a-1$ of layer $j$. Let $f_j$ be the vector of polynomials of degree below $`b_{j-1}`$ with $`f_j(16+i)=A_{j,i}`$, which is just the constant $`A_{j,0}`$ if $`b_{j-1}=1`$. Node $e$ of layer $j-1$ has the block $f_j(e)$, all of which enters its point, and layer $J$ has constant blocks. If some $b_j>1$, we require $a=4$ and $`b_j\in\{1,2,4\}`$ for $`j<J`$. A block is then padded to whole 64-bit words and read as a vector over the field of $2^{64}$ elements, in which the integers 0 to 19 name distinct elements.

The decoder reads, from disjoint bits of a cell, $g$ bits that must be zero and, for each layer, $b_j$ digits in base $W_j$ that must be distinct. The pattern is the set of nodes that they name. The verifier compares the row for digit $ai+s$ of layer $j$ with slot $s$ of $f'(16+i)$, where $f'$ interpolates the blocks of the rows of layer $j-1$ at their digits. The digest $\mathsf{D}$ is read alike, as zero bits, index digits and $L'$ walk digits, with no test of distinctness.

Digits in base 3 are read from bytes. A byte below 243 gives five of them, any other byte rejects, and spare digits are dropped. Let $\gamma=(243/256)^{\text{bytes read}}$ be the probability that no byte rejects, so that $\gamma=1$ in the other bases.

**Lemma (ladders).**

(i) Every pattern has $`\sum_{j\ge 1}b_j`$ nodes, all secret. The probability $\pi_h$ of each pattern, and the probability $\mathrm{acc}$ that a uniform cell decodes, are

```math
\pi_h=2^{-g}\gamma\prod_j\frac{b_j!}{W_j^{b_j}},\qquad\mathrm{acc}=\pi_h\prod_j\binom{W_j}{b_j}.
```

So the clauses of G3 on patterns hold if $\mathrm{acc}\ge 2^{-16}$. Its other clauses describe the hypertree's layout.

(ii) G5 holds, and so does the clause of G2 on blocks.

(iii) With $g_0$ zero bits, $\mathsf{D}$ is accepted with density $2^{-g_0}\gamma$, and a uniform accepted $\mathsf{D}$ gives a uniform index and independent uniform digits. This meets G4 if $2^{-g_0}\gamma\ge 2^{-16}$ and $\mathsf{D}$ is read from one call.

(iv) G1 holds with 81 address bits if there are at most 16 upper levels, each numbering at most 512 ladder nodes and selector rows, and if $M\le 2^{64}$, $`L'<256`$ and $a^w\le 256$.

*Proof.* (i) and (iii). The fields lie on disjoint bits, and the bytes below 243 are in bijection with strings of five ternary digits. So given the zeros and no rejection, all digits are independent and uniform. A pattern is one $b_j$-subset of each secret layer, and comes from exactly $\prod_jb_j!$ strings of digits. Sets of one size do not contain each other properly.

(ii) Order the rows from the top. Each level has its selector rows, its ladder root and its ladder rows by layer, and the walk's head and path come last. So each head comes after the ladder above it. Let all the rows before a non-head row for $v$ be honest. The first row is compared with $`y_{\mathrm{root}}`$. A selector row, ladder root or walk row is compared with the slot of the previous block that holds $y_v$. For a row of layer $j$, the $`b_{j-1}`$ rows of layer $j-1$ hold $f_j$ at distinct points. So $f'=f_j$, and slot $s$ of $`f'(16+i)=A_{j,i}`$ is the label of node $ai+s$. For G2, each block is a public function of the children's labels, and every non-secret block shows a label in the clear.

(iv) An upper node has the address (0, level, number, index), in $1+4+9+64$ bits, where the number names the ladder node or selector row. A walk's node has (1, layer, window, index), in $1+8+8+64$ bits. In an upper node the index keeps the index digits read above the node, and sets the others to 0. In a walk's node it holds all the index digits, which name the walk, and the window holds the last $\min(j,w)$ walk digits that lead to layer $j$, padded with 0. The other fields fix which digits are kept, and with those digits they fix the node. ∎

We [compute](../../code/signing/device-authority-quantum) these values for the ladders of the 640-call set and of the wider sets. Here $4^{11}$ means eleven layers with $b_j=4$, and a count of rows includes the ladder root.

| Ladder | $-\log_2\pi_h$, rounded down | $-\log_2\mathrm{acc}$, rounded up |
|-|-|-|
| $\mathrm{CL}(1,2,4^{11};2)$, in the 640-call set | 128.56 | 9.56 |
| $\mathrm{CL}(1,2,4^{16},3;0)$ | 193.05 | 10.77 |
| $\mathrm{CL}(1,2,4^{17};1)$ | 196.05 | 12.07 |
| $\mathrm{CL}(1,2,4^{22},1;0)$ | 256.13 | 14.00 |
| $\mathrm{CL}(1,2,4^{22},2;0)$ | 259.13 | 14.09 |
| CL1 with $a=4$, $r$ rows and $g$ zero bits | $2(r-1)+g$ | $g$ |
| CL1 with $a=3$, 161 rows and 4 zero bits | 260 | 6.41 |

The hypertrees that Section 6 builds from these ladders all meet the conditions of (i), (iii) and (iv). The ternary sets take $g_0=8$. Their digests read 41 to 43 bytes, so the $g$ of G4 is 11.08 to 11.23.

### Long inputs

An implementation may first digest the long part of an input, and pass only that digest to $\mathrm{H2}$, $\mathrm{G}$ or $\mathrm{B2}$. This is not the injective encoding that R8 asks for. The following format, **LC**, makes it harmless, by keeping every secret out of the first stage.

The first stage is a function $P$, built on one more oracle $\mathrm{ph}$ with 512-bit cells. Cut a string $s$ into blocks $s_1,\ldots,s_r$ of a fixed width, where $r\ge 1$ is fixed by the length $|s|$, and fill the last block with zeros. Put $c_0=0$, let $`c_i=\mathrm{ph}(i,[i=r],|s|;c_{i-1},s_i)`$ be a whole cell, and put $P(s)=c_r$.

A *typed input* of $\mathrm{H2}$, $\mathrm{G}$ or $\mathrm{B2}$ is (tag, counter; keys; rest), where the counter numbers the output cells. Its point is an injective encoding of either

```math
(\text{tag},|\text{rest}|,\text{counter},0;\ \text{keys};\ \text{rest})\quad\text{or}\quad(\text{tag},|\text{rest}|,\text{counter},1;\ \text{keys};\ P(\text{rest})),
```

and the bit that tells these apart is a function of the tag and the length of the rest.

- **LC1.** Every seed, wide key or named key in the input is among the keys, at a place fixed by the tag. The rest is a function of messages, of handed-out values, and of answers to calls outside families 1, 2 and 10 that hold no seed or secret key.
- **LC2.** In SIV, $\mathsf{ad}$ and $z$ lie in the rest, and the pads are handed out.
- **LC3.** The calls that derive use keys from $\mathsf{dev}$ have bit 0. Calls in families 0 to 4 and 10 keep their form.
- **LC4.** $\mathcal{C}$ records its calls of $\mathrm{ph}$, which are open calls and count in $l$ (Section 2). The collision event COL of Section 3 also ranges over these points, and $n_d\le 512$.

Under LC, Theorem 2 is unchanged, and Theorem 1 taken alone gains a collision term on 512 bits. Lemma (long calls), at the end of Section 3, proves this.

## 2. The device bound

### The game

In the game **DEV**, the attacker is the host of many devices. It can create keys and corrupt devices as it goes. The challenger holds the devices, with uniform seeds, and clones count as one device. $\mathcal{A}$ makes the following calls, classically and adaptively.

- Gen creates a key on a chosen device, with a chosen derivation path and parameters. It returns $\mathsf{ak}$ and any labels that the host asks for, such as a cache of ladder roots.
- Run$`(u,m)`$ returns the digest and counter $(\mathsf{D},c)$ that signing would use.
- Sign$`(u,m)`$ returns the signature. An output that is stopped or interrupted counts as a call to Sign. If a counter runs out, Run and Sign refuse, and return the counters found before it.
- Seal and Unseal work under any blob or contact key, and any handed-out value may be requested.
- Corrupt returns a device's seed. $\mathcal{C}$ refuses later calls on that device, which $\mathcal{A}$ can run on its own budget.
- Ver$`(\mathsf{ak},m,\sigma)`$ returns 1 at once on the honest signature of a signed pair, and otherwise runs $\mathrm{Vf}$.

$\mathcal{C}$ may also run any further program on these messages, using Ver, $\mathrm{Ox}$ and ordinary oracle calls outside families 1, 2 and 10. In Section 3 that program is the rest of the device, and the ledger.

$\mathcal{C}$ enforces the caps below. They are parameters of the game, and no device counts anything. Run and Sign are capped only through $l$.

| Cap | What it counts |
|-|-|
| $U_s$ | seeds |
| $U$ | signing keys that some call derives; each parameter set has a cap of its own, and $U$ is their sum |
| $U'\ge\max(U,U_s)$ | wide keys of any one purpose that some call touches |
| $l$ | calls by $\mathcal{C}$ and its devices to $\mathrm{H2}$, $\mathrm{B2}$, $\mathrm{G}$, $\mathrm{Xk}$ and families 0, 3 and 4 |
| $l_V$ | oracle calls by Ver, which are 640 per verification in the main set |
| $V_b$ | calls to Unseal on a (key, tag, $\mathsf{ad}$, string) that was never issued |

A key is *sound* while its device is uncorrupted and at most $q$ distinct messages have gone to Run or Sign under it. The attacker wins by **Forge** if Ver accepts, under a sound key, a message that the key has not signed. It wins by **BlobForge** if an uncorrupted device unseals a (key, tag, $\mathsf{ad}$, string) that was never issued. $`\mathrm{Adv}_{\mathrm{DEV}}`$ is the probability of a win.

Three more quantities enter the bound. For each key take $q$ independent uniform accepted digests. Let $`\mathrm{Cov}_u`$ be the set of accepted $\mathsf{D}$ that they cover, meaning that every secret node of $\mathrm{path}(\mathsf{D})$ lies on one of their paths, and let $p_u$ be its density. Let $\mu$ be the largest number of keys that share a $\mathsf{pid}$. And let $a_0=e_n+2^{-k}$, which bounds the probability that one guess at a node hits a target or finds its secret.

**Theorem 1 (device bound).** Take any row scheme, and devices that obey XK, R1 and R6, encode the inputs of $\mathrm{H2}$ injectively (R8), and make no faults. Put

```math
e_1=U_s2^{-\kappa},\qquad e_2=\mathbb{E}\max\big(U'2^{-\kappa},\ \mu2^{-k'},\ 2^{-\rho}\big),\qquad e_3=\mathbb{E}\max\big(\mu a_0,\ \max_up_u\big),
```

```math
\begin{aligned}f={}&l(e_1+e_2)+l_V(e_2+e_3)+V_b2^{-\tau}\\&+2U^22^{-\pi}N^{*}e_n+U^2N^{*}2^{-(\pi+k')}+4U'^22^{-\kappa}+U(N^{*}+q)\exp(-2^{16}).\end{aligned}
```

Then

```math
\sqrt{\mathrm{Adv}_{\mathrm{DEV}}}\le2\sqrt{DT}\,\big(\sqrt{e_1}+\sqrt{e_2}+\sqrt{e_3}\big)+\sqrt f.
```

When the attacker is classical, $`\mathrm{Adv}_{\mathrm{DEV}}\le T(e_1+e_2+e_3)+f`$. Keys from several parameter sets may be mixed, provided every set places $\mathsf{pid}$ (of a common width $\pi$) and the address at the same positions in a point. In that case $e_n$, $2^{-k}$, $2^{-\rho}$ and $`N^{*}`$ take their largest values across the sets, and each $p_u$ is evaluated in the set to which $u$ belongs.

The three $e_i$ belong to the three searches: for a seed, for a derived key or randomizer $R$, and for a target or a covered digest. The constant term $f$ does not depend on $T$. Its first line counts the guesses that the attacker has the honest parties try for it, and its second counts accidents, such as two equal keys. The signer's own calls in families 1, 2 and 10 appear nowhere. Apart from the negligible last term, the number $q$ of signatures enters only through the cover.

To evaluate the bound we use

```math
e_2\le\max\big(U'2^{-\kappa},2^{-k'},2^{-\rho}\big)+(\mathbb{E}\mu-1)2^{-k'},\qquad e_3\le a_0\mathbb{E}\mu+\mathbb{E}\big(\max_up_u-a_0\big)^{+},
```

```math
\mathbb{E}\mu\le1+\sum_{i\ge2}\min\Big(1,\binom Ui2^{-\pi(i-1)}\Big),
```

with Lemma 2 below for the cover. Take the 640-call set with 256-bit keys, $U_s=U=2^{30}$, $U'=2^{40}$ and $q=2^{64}$. Then $e_1=2^{-226}$, $e_2$ is about $2^{-216}$ and $e_3\le2^{-127.99}$, so the 128-bit labels decide the bound. That term is tight up to a constant, since Grover's search with $T$ queries hits one label with probability about $T^22^{-n}$.

The attacker may also be given $T_c$ classical queries, in any family, that do not count toward its depth. They add to $l$ and $l_V$, by Lemma 3′(ii) of [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md).

### The proof

We remove the secrets from the top down, in three passes, and each pass pays for one search. Two of [the oracle lemmas](../quantum-proofs/quantum-oracle-kit.md) do the quantum work.

K1 is a one-way-to-hiding lemma, like that of [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904). Suppose that a left and a right oracle differ only on a set $S$, and let $\alpha_s$ be the probability that round $s$ of the right world, if measured, has an input in $S$. Then changing worlds moves the square root of any probability by at most $\Delta=2\sqrt{D\sum_s\alpha_s}$. Suppose that in the right world any given point lies in $S$ with probability at most $e$, given the right oracle and all that the attacker has been sent so far. Then $\sum_s\alpha_s\le Te$ and $\Delta\le2\sqrt{DTe}$. If $e$ is itself random, its expectation serves.

K3 does the same for secrets that may be revealed later. The challenger *closes* a set $\mathrm{Cl}$ of points, and may later *release* some of them into a set $\mathrm{Rel}$. In the right world, its *closed calls* on these points go to an independent oracle $H'$, which the attacker sees only on $\mathrm{Rel}$. All its other calls are *open*, including those of Ver and of its further program. We close every set at time 0, before the first query. The cost is then $2\sqrt{DTe}$ again, where $e$ bounds the probability that a given point lies in $\mathrm{Cl}\setminus\mathrm{Rel}$. By condition S2 of K7, we may compute $e$ in an *ideal run* $R_0$ that keeps a private table for each secret, if we add the probability of the *bad* events on which $R_0$ departs from the right world. An open call in $\mathrm{Cl}\setminus\mathrm{Rel}$ is always bad. So each open call costs $e$, with no quantum speedup.

*Proof of Theorem 1.* Let $\mathcal{C}$ stop at the first win. Each pass bounds the probability $P$ of a win by $\sqrt P\le\Delta+\sqrt{P'+\Pr[\text{bad}]}$, where $P'$ belongs to the next game. The passes chain because $(u+\sqrt v)^2+b\le(u+\sqrt{v+b})^2$. In each pass, the cells outside the oracles named are sampled as a table that $\mathcal{C}$ reads without calls, though $\mathcal{A}$'s queries to it still count. After a pass, $\mathcal{A}$ with a wrapper that holds $H'$ on $\mathrm{Rel}$ is again an attacker with $T$ queries in $D$ rounds.

*Pass 1: seeds.* Apply K3 to $\mathrm{H2}$ and $\mathrm{Xk}$. Draw $U_s$ seeds and close all the points keyed by a seed. Corrupt releases those of its device. Two equal seeds are bad. An unreleased seed occurs in no message, open input (by XK) or released point, and a point can match any of $U_s$ seeds. So $e=e_1$, and $\Pr[\text{bad}]\le le_1+U_s^22^{-(\kappa+1)}$.

In $R_0$, the cell from which a key comes is untouched until its first use or a corruption. So the $j$-th new key of a set can take a value drawn at time 0, whichever derivation path the attacker asks for. So can the $j$-th device key or contact key that any call touches, whether or not its index has been generated. This disposes of adaptive key creation. Handed-out values are now independent and uniform, and keys first named after a corruption are not keys of the game.

*Pass 2: derived keys.* Apply K3 to $\mathrm{H2}$, family 2 and family 10, apart from the set identifiers. Everything below the values just drawn is independent of $\mathcal{A}$, so $\mathcal{C}$ computes it at time 0. Level by level, it closes the family-10 points keyed by each $\mathsf{sk}$ and its descendants, at their proper purposes and addresses only. From these it computes $\mathsf{pid}$, every $x_v$ and every label. For both types and every message $m$, it computes $R$ and closes the set $`Z_{u,m}`$ of points $(R\Vert c;\mathsf{ak}\Vert m)$ over all $c$. It closes the points of each $\mathsf{dev}$, and then those of the blob keys and contact keys, whose tags differ from those of pass 1 by R1. The other use keys are handed out, and calls under them are open. Sign releases $`Z_{u,m}`$, and Corrupt releases all the sets of its device. The devices make closed calls, with the true $`\mathsf{ak}_u`$.

The following are bad.

- Two wide keys of one purpose are equal. There are at most five purposes, with $U'^2/2$ pairs each.
- Two named keys are equal at one $\mathsf{pid}$, purpose and address. In $R_0$ identifiers and keys are independent, so each of $U^2/2$ pairs contributes $`2^{-\pi}N^{*}2^{-k'}`$.
- Two public keys are equal. By R1 they then belong to one set, so this lies inside the event $`\mathrm{Bad}_0`$ of pass 3. That pass bounds the probability of Forge or $`\mathrm{Bad}_0`$, so the event is counted once.
- The counter of a head runs out, or that of one of the first $q$ messages of a key. Each of these searches fails with probability at most $(1-2^{-16})^{2^{32}}\le\exp(-2^{16})$. For a later message, both runs refuse alike.
- BlobForge occurs. ($R_0$ refuses every string that was not issued.) Let $z'$ be the string's decryption. If $(\mathsf{tag},\mathsf{ad},z')$ was sealed under this key, then only the issued string is accepted. Otherwise $R_0$ has never read its mac cell, so the call is bad with probability $2^{-\tau}$.

Condition on all the identifiers and roots, which in $R_0$ are functions of other bits than the keys. Each key is a value from pass 1 or bits of an unreleased cell, and is used only as that key. A point can match at most $U'$ wide keys, and at most $\mu$ named keys, because it shows a $\mathsf{pid}$ and an address. Public keys being distinct, a point of family 2 names one key, type and message. Before Sign, the view may hold entries of that message's table, through Run, but nothing of its $R$. So $e=e_2$, and the open calls cost $(l+l_V)e_2$.

In $R_0$ the table of $(u,m)$ is unread until the first call on it. So for $i\le q$, the $i$-th new message of $u$ can take a table $`Y_{u,i}`$ drawn at time 0, and later messages take fresh ones. The first accepted entries of these $q$ tables are independent and uniform. They fix $`\mathrm{Cov}_u`$ before the attacker has chosen any message.

*Pass 3: targets.* Apply K1 to family 1, and to family 2 outside $\mathrm{Rel}$. Sample independently every $\mathsf{pid}$, every $x_v$ and the cells at the honest points, a head's table being cut at its first accepted entry. Overwrite a uniform function at the honest points with these cells. Generating the keys from the bottom up shows that this is the real distribution unless a point repeats. Let $`\mathrm{Bad}_0`$ be the event that two keys share a $\mathsf{pid}$ and that, at one address, they share an honest point or an honest value of one is a target of the other. By G2, each ordered pair of keys contributes $`2^{-\pi}N^{*}\cdot2e_n`$. For the cut tables this uses Wald's identity, the other key's targets being independent.

Now give each point $x$ a set $\mathrm{Tg}(x)$ of targets. In family 2 this is $`\mathrm{Cov}_u`$, if $x$ shows the root, $\mathsf{pid}$ and set of $u$. In family 1 it is the union of $\mathrm{Tg}(v)$ over the at most $\mu$ nodes with the address and $\mathsf{pid}$ of $x$. Sample a bit $b(x)$ that is 1 with the density of $\mathrm{Tg}(x)$, a value $O_1(x)$ uniform in $\mathrm{Tg}(x)$, and a value $O_0(x)$ uniform outside it. The left oracle is $`O_{b(x)}(x)`$, overwritten at the honest points. The right oracle is $O_0$, which never hits a target. So $S$ consists of the honest points and those with $b=1$.

$\mathcal{A}$ gets all the labels, the tables $Y$ and the nodes of $\mathrm{Up}$ at time 0. A node is *released* if it is in $\mathrm{Up}$, if Sign has opened it, or if its device is corrupted. A wrapper answers the honest points of released nodes from the sampled values, and spends the query harmlessly on a spare point outside $S$ (the second of the side conditions that end K7 asks it to count the query). $\mathcal{C}$ answers its own calls at those points in the same way, without the oracle. With the left oracle, this is the game. Let $\mathcal{C}$ halt and raise a flag at the first call of its own that reaches the oracle in $S$.

On the left, Forge without $`\mathrm{Bad}_0`$ raises the flag. Indeed Ver ran $\mathrm{Vf}$, and its digest call lies outside $\mathrm{Cl}$, by pass 2 and because public keys are distinct. If the digest is in $`\mathrm{Cov}_u`$, that call has $b=1$. Otherwise its path has a secret node outside the $q$ paths, which is unreleased because $u$ is sound, and Lemma 1 gives a point $\xi$. Outside $`\mathrm{Bad}_0`$ this is no honest point of another key. So it reaches the oracle, and it is an unreleased $\alpha_v$ or has $b=1$.

On the right we may drop the halt, which only raises the probabilities that we are bounding. The oracle $O_0$ depends only on the identifiers, the sampled cells and $Y$, and the run never reads $b$. Nor has it read $x_v$ while $v$ is unreleased: the devices answer by name, Ver's shortcut reads only released nodes, and the labels are independent of the secrets. So $\mathcal{C}$ may draw $x_v$ when it releases $v$. At any round, the state of $\mathcal{A}$ and its wrapper depends only on $O_0$, the data given at time 0 and the messages so far. Given these, $b$ and the unreleased $x_v$ are still fresh. An input that reaches the oracle is no honest point of a released node, so it lies in $S$ only if it has $b=1$ or holds the $x_v$ of an unreleased node. This has probability at most $\max(\mu a_0,\max_up_u)$. Hence $\sum_s\alpha_s\le Te_3$, and the flag has probability at most $l_Ve_3$.

For a classical attacker, the two worlds of each pass are identical until a bad event or a query to a hidden point. ∎

### Variants and limits

The same proof covers three other ways to build the device.

- *Honest hot accounts.* Let $U_h$ hot seeds stay secret, put $e_h=U_h2^{-\kappa}$, and count their keys in $U$ and $U'$. Repeat pass 1 on these seeds. A hot seed may equal another one or a device's seed, so this adds $\sqrt{e_h}$ to the sum of square roots and $le_h+(U_h/2+U_s)e_h$ to $f$.
- *A signing key from family 10.* If $\mathsf{sk}$ comes from a family-10 call keyed by the seed, pass 1 closes those points too.
- *A sealed public key.* Before signing, the device checks a 256-bit *seal*, which is a family-10 call on $\mathsf{ak}\Vert\mathsf{ak}$ with its own purpose, keyed by a key $\mathsf{km}$ that comes from $\mathsf{sk}$. Key generation seals only the key's own $\mathsf{ak}$, and pass 2 closes the points of $\mathsf{km}$ for every input. The key $\mathsf{km}$ is the fifth wide purpose, or is a named key if $\mathsf{pid}$ is compared first. Then R3 holds without a blob, except with probability $2^{-256}$ per try. A seal counts as a blob in BlobForge and in $V_b$.

The theorem does not give strong unforgeability, and does not cover two firmwares that derive the same key. Nor does it cover secrets that are paged out, for which SIV would have to hide as well as authenticate.

Another assumption of the theorem is that the hardware makes no faults. The signer in the specification does each computation twice and outputs only results that agree, and Proposition 10 of [the ladder hypertree](ladder-hypertree-signatures.md) treats one fault per session, of the kinds in its Section H. It takes the tags that compare the two passes from a random function that neither the attacker nor a faulty pass can read, whereas under rule D5 a pass derives its own. With the random function's tags, the output is a prefix of the honest output, except with probability $2^{-128}$ per session. If faults are of a milder kind, sessions are padded and no roots are shared, the same proposition also bounds forgery in the static game of that page. The extension of this to DEV is open. A pass with a fault queries the oracle at points related to secrets, while pass 3 exploits the fact that the challenger never reads a secret that has not been released.

### The cover, for many keys

The forger attacks whichever key has been unluckiest, so we need the largest $p_u$. A union bound over $2^{30}$ keys would give away 30 bits. But a hypertree key's cover is an average over very many walks, so it hardly varies from key to key. The next lemma uses this, after cutting off the rare walks that are heavily covered.

Let $X$ be the covered fraction of one walk after $r$ uniform strings of digits. To cover a target string $z$, follow one of the $r$ strings while it agrees with $z$, and at a mismatch hop to another that agrees on the whole window. A *route* $\iota$ says which string is followed at each layer, and $`E_\iota(z)`$ is the event that this works, as in the proof of Theorem 1 of [walk signatures](walk-signatures.md). For independent uniform targets $z_1,\ldots,z_s$, put

```math
m_s(r)=\sum_{\iota_1,\ldots,\iota_s}\Pr\big[E_{\iota_1}(z_1)\wedge\cdots\wedge E_{\iota_s}(z_s)\big].
```

**Lemma 2 (cover for many keys).** We have $\mathbb{E}X^s\le m_s$, and

```math
m_1\le P(r)=r\,a^{-w}\Big(\frac1a+\Big(1-\frac1a\Big)(r-1)a^{-w}\Big)^{L'-w}.
```

Put $\bar m=\min(1,m_1)$, and let $\langle\cdot\rangle$ average over $r$ drawn from $\mathrm{Bin}(q,1/M)$. For any cutoff $t>0$ and any $y>0$, put

```math
\mu_1=\langle\bar m\rangle,\qquad b=\big\langle\min(m_2,t\bar m,t^2)\big\rangle\frac{e^y-1-y}{yt},\qquad\mathrm{ex}=U\Big\langle\min\Big(\bar m,\frac{m_2}{4t}\Big)\Big\rangle.
```

Then, for any $a'$,

```math
\text{(i)}\qquad2^g\,\mathbb{E}\max_up_u\le\min\Big(U\mu_1,\ \min\Big(t,\ \mu_1+\frac{t\ln U}{My}+b\Big)+\mathrm{ex}\Big),
```

```math
\text{(ii)}\qquad2^g\,\mathbb{E}\big(\max_up_u-2^{-g}a'\big)^{+}\le\mathrm{ex}+[t>a']\,\frac{Ut}{eyM}\exp\Big(-\frac{My}{t}(a'-\mu_1-b)\Big).
```

*Proof.* $X^s$ is the probability that $s$ targets are all covered, and a covered target satisfies some $`E_\iota`$. The sum that gives $P(r)$ is done in the proof cited.

Now $2^gp_u$ is the mean of the values $X_i$ of the key's $M$ walks. It is at most $A_u$, the mean of $Y_i=\min(X_i,t)$, plus the mean of $(X_i-t)^{+}$. Since $(x-t)^{+}\le\min(x,x^2/4t)$, the second means sum over all keys to at most $\mathrm{ex}$ in expectation. Also $A_u\le t$.

Put $c=y/t$. Give each walk its own infinite list of strings, of which it uses the first $r_i$. Given the lists, $f_i=\exp(cY_i)$ is nondecreasing in $r_i$. The counts are multinomial, so $\mathbb{E}\prod f_i\le\prod\mathbb{E}f_i$: the expectation of the other factors does not increase with $r_1$, so Chebyshev's association inequality splits off $f_1$, and the step repeats. The lists are independent, and $e^{cY}\le1+cY+Y^2(e^y-1-y)/t^2$ on $[0,t]$. Hence $\ln\mathbb{E}\exp(cMA_u)\le cM(\mu_1+b)$. For (i), apply Jensen's inequality to $\sum_u\exp(cMA_u)$. For (ii), sum $x^{+}\le\exp(cMx)/(ecM)$ over the keys. ∎

We [compute](../../code/signing/device-authority-quantum) $m_1$ and $m_2$ by the recursion in Lemma 3 of [the ladder hypertree](ladder-hypertree-signatures.md). It sums over the routes that it calls proper, and its proof shows that $`E_\iota`$ is empty for the others. For the 640-call set at $q=2^{64}$, the worst of $2^{30}$ keys has an expected cover of at most $2^{-130.8}$, which is below the $2^{-128}$ of a label. Lean proves that a fixed target is covered with probability at most $P(r)$, for $1\le w\le L'$ (`cover_bound_all` in [the walk's proofs](../../lean/signing/walk-signatures)).

## 3. From signatures to spend authority

### What a signature binds

A transaction has $m$ shielded *parts*, each with its own proof, and perhaps transparent inputs and outputs. The device approves a *range* $[\mathsf{lo},\mathsf{hi}]$ of parts by signing $`\mathsf{msg}=H_{\mathrm{msg}}(\mathsf{sighash}\Vert[\mathsf{lo},\mathsf{hi}])`$. A chain of hashes leads from that message to the notes spent:

```math
\mathsf{msg}\to\mathsf{sighash}\to\mathsf{eff}_i\to w_0\to E\to\lambda\to\mathsf{cm}\to\mathsf{pk}\to\mathsf{pol}.
```

Here $`\mathsf{eff}_i`$ digests the effects of part $i$, which include its outputs, the amount $\mathsf{pub}$ that it sends to the transparent pool, and $w_0$. This is the bottom of the *fee ladder*, a hash chain $`w_j=H_{\mathrm{lad}}([j]\Vert w_{j+1})`$. Publishing $w_j$ pays the fee $\mathsf{f}(j)$ out of the value $v_0$ of output 0, and the top $w_k=E$ sets the *cap* $\mathsf{f}(k)$. The *effect commitment* $E$ hashes a salt $\theta$, the range and the policy, and it *pins* the leaf $\lambda$ of each note that the part spends. A leaf hashes the note's commitment $\mathsf{cm}$, which hashes its asset $a$, its value $v$ and its address $`\mathsf{pk}=H_{\mathrm{pk}}(\mathsf{nk}\Vert\mathsf{pol})`$. The device and the prover each open this chain, and without a collision they must open it in the same way.

A spend publishes *identifiers*, which serve as its nullifier and come from the key $`\mathsf{mk}=H_{\mathrm{mk}}(\mathsf{nk}\Vert\mathsf{rcm}\Vert\lambda)`$. An input slot that spends nothing publishes those of a *dummy key*, derived from $`\mathsf{th}=H_{\mathrm{th}}(\theta\Vert w_0)`$. A *link* $\mathsf{lk}$ commits to the value carried from one part to the next.

We cite the specification's rules by their labels. Rule B balances a part. Rule A demands a leaf of $\mathsf{pol}$ that is in date, and a signature on $\mathsf{msg}$. The signers are either the leaf's two *direct* keys, or a delegate $\mathsf{sub}$ that the leaf's *chain* key has certified until the date $\mathsf{until}'$. Dates are in *epochs* of 4,096 blocks. Rules C0 to C7 are consensus, and D0 to D6 are the device's. Under D4 the device shows, for each range, account and asset, the *loss*: the inputs, less the account's own outputs, plus the caps.

The device also shows where the value goes. It lists the payees and the caps. Each transparent input and output carries a *payer index*, and a range answers for those with an index in $`\mathcal{Q}=\{\mathsf{lo},m+\mathsf{lo}\}`$. The device lists these outputs, and adds the line "unknown or fee",

```math
\text{unknown}=\max\big(0,\ \textstyle\sum\mathsf{pub}+\text{transparent inputs}-\text{transparent outputs}\big),
```

taken over the range and $\mathcal{Q}$. Last, it shows the outflow on each link at an end of the range, and *names* the neighboring part only if that part is opened in the same call. So the unknown line and an unnamed outflow show an amount but no recipient.

### The game and the hypotheses

We work in the specification's game $`G_{-1}`$, in which the attacker hands over the witness of each accepted proof. $\mathcal{C}$ runs the device's calls on top of DEV, with signatures checked inside the proofs. The user presses the button whenever asked, and each such *confirmation* is logged with its display. An *approval* is one range of one approve call, by a device that was uncorrupted at the time. The attacker holds the transparent keys, so a call with $m=0$ signs nothing that counts.

With the call Show, $\mathcal{A}$ presents a chain, its witnesses and openings of notes. $\mathcal{C}$ checks C1 to C6, but in place of the proofs (C3) it checks their witnesses. It evaluates $\mathsf{mk}$, the identifiers and the dummy keys of the opened notes and logged parts. It records all its oracle calls, with their whole cells. **COL** is the event that two different recorded points of families 0, 3 and 4, $\mathrm{B2}$, $\mathrm{H2}$ or $\mathrm{G}$ have equal digests, even across oracles.

A *note of* $\mathsf{pol}$ is an opening $(\mathsf{nk},\mathsf{pol},\mathsf{rcm},a,v,\mathsf{sp})$ of a leaf appended to the ledger. A policy is *enrolled* if a device, uncorrupted at the time, computed it from the preimages of all eight leaves. Let $e(t)$ be the epoch of block $t$. An enrolled policy is *honest at* $t$ if, at the time of Show, two things hold. Each of its key leaves with $`\mathsf{from}\le e(t)<\mathsf{until}`$ holds a sound key. And each certificate $(\mathsf{sub},\mathsf{pol},\mathsf{until}')$ with $`e(t)<\mathsf{until}'`$ that was issued under a chain key of such a leaf names a sound key. In this section a sound key must also belong to the signature scheme that the leaf names.

Two hypotheses say that nothing is spent twice. **X1** is that transparent inputs are spent once. **DS** is that, outside COL, no two accepted spends in a chain pin the same $\lambda$. Lemma 13(e) of [the ledger's quantum bounds](../quantum-proofs/quantum-layer-ledger-bounds.md) proves DS if validators build and list the trees of old nullifiers as its (T1) and (T2) require.

The third hypothesis concerns sessions. A transaction may not fit in the device's memory. The specification's device reads it as a stream, each item once (rule D0). Another device might show the data and fetch them again to sign, and its host could change them in between. To prevent this, such a device keeps a running hash of what it has seen, and reads anything again only in a *sweep*, which replays that hash and must match it. We state the hypothesis so that it covers both.

**Assumption R (review).** A session that reads anything twice, or pages anything out, keeps in RAM a chain of uncut $\mathrm{H2}$ digests over the items that it first reads, shows or pages out, and reads them again only in sweeps matched against that chain. Let Rv be the event that a matched sweep delivers anything but the true chain value, items and long values.

Here messages go in both directions, and include the buttons, timeouts and errors that $\mathcal{A}$ chooses. The handed-out values include the session key, any randomness that the session draws (unless the signature's own game keeps it secret), and what it writes to media other than the host.

(i) Rv is a test on messages and handed-out values, and implies COL.

(ii) Before Rv, and excluding the fixed screen and message that end it, the screens, confirmations, refusals and outputs of a session, together with its calls under keys not handed out, form a prefix of those of the *atomic call*. The atomic call is the specification's call extended by the additions of Section 7, run on the same seed, randomness, buttons and first reads. Calls that derive the session key are not part of the comparison. Every confirmation confirms the display that was logged with it.

(iii) The chain's calls are open calls on messages and handed-out values. Until Rv, Forge or BlobForge, the session's other messages and the point at which it is cut are computed from earlier messages, handed-out values and the answers to those calls of DEV that the prefix makes.

Since a call at a recorded point counts only once, a sweep over true data contributes nothing. Any other call in a sweep counts toward $l$, or toward $l_V$ if it is a call of $\mathrm{Vf}$.

Under rule D0 nothing is read twice or paged out, so there is no chain and no sweep, and Rv cannot occur. For a device that follows rules D0 to D6 with the additions of Section 7 and makes no faults, and a host that does not see how long it computes, the lemma on atomic calls in Section 8 of the specification gives (ii) and (iii). For a device that pages, the atomic call leaves out D0's refusal of a request that does not fit.

### The theorem

Parts (a) to (d) follow Theorem 2 of the specification. Part (d′) says where the money goes, and needs one more definition, because value may pass along a link from one approved range to the next. Fix a set $\mathcal{P}$ of policies, each honest wherever it occurs in an $E$. Call a set $J$ of approvals *closed* if their transactions are in the chain, $J$ has at most one for each $(\mathsf{sighash},\mathsf{lo})$, and the ranges of $J$ contain every part under $\mathcal{P}$ and every neighboring part that an approval in $J$ names. Such a range need not have any part under $\mathcal{P}$.

**Theorem 2 (spend authority and non-malleability).** Assume DS, X1, XK, R3, R4, R7 with Assumption R, R8 with LC, and no faults. For (d′) assume R5 too. Outside Forge, BlobForge and COL, the following hold in every chain shown.

(a) *Every spend was approved.* Let $\mathsf{pol}$ be honest at $t$. Let a part $i$ in block $t$ pin a note of $\mathsf{pol}$, or show an identifier of such a note, or have $\mathsf{pol}$ in its $E$, or show the $w_0$ or a dummy identifier of a logged part of $\mathsf{pol}$. Then it was opened, with the same $`\mathsf{eff}_i`$ and preimage of $E$, in an approval of the same $(\mathsf{sighash},\mathsf{lo},\mathsf{hi})$. There is such an approval by the device of every sound key of the policy leaf used, or by that of the certified delegate, and there is at least one.

(b) *The fee is within the cap.* That part's level $j$ is at most the logged $k$, and $\mathsf{f}(j)\le\mathsf{f}(k)\le v_0$.

(c) *Nothing is replayed.* No $\mathsf{txid}$ or $\mathsf{sighash}$ with $m>0$ occurs twice.

(d) *The loss is at most that shown.* Take the parts described in (a), and one asset. The *real loss* of $\mathsf{pol}$ is the value of its notes that they pin, less the value, after fees, of the logged own outputs that they append. It is at most the sum of $\max(0,\text{loss shown for }\mathsf{pol})$ over the distinct messages executed, for any choice of one approval per message.

(d′) *The lines shown account for it.* Closed sets exist. For each closed $J$ and each asset, the real losses of the policies in $\mathcal{P}$, with own outputs logged by any approval, sum to at most

```math
\sum_J\max\big(0,\ \text{payees}+\text{caps}+\text{transparent outputs}+\text{unknown}+\text{unnamed outflow}-\text{loss outside }\mathcal{P}\big).
```

Each term is an amount that the approval showed under D4. At either end of a range, the outflow shown is taken to be at least 0, and at least the net carry of the asset out of the range. The last term is the loss shown for accounts outside $\mathcal{P}$.

Moreover, the payees and transparent outputs shown are outputs of the transaction, each under one message. A payee's $\mathsf{cm}$ opens only to the $(a,v)$ shown. If a handle $\eta$ was shown, then its $\mathsf{pk}$ lies in the only recorded body that hashes to $\eta$. Suppose instead that a contact id was shown, or was confirmed when the contact was sealed. If a device computed that id from $(\mathsf{vs}',\mathsf{pol}')$, and each quorum in it holds an identity key that is still sound at the payer's approval, then $`\mathsf{pk}=H_{\mathrm{pk}}(\mathsf{nk}\Vert\mathsf{pol}')`$ comes from a handle built in a confirmed call of sign root.

The probability of a violation is at most $`\mathrm{Adv}_{\mathrm{DEV}}+\mathrm{col}(T,D,l;p)`$. Here, with $X=T+l$,

```math
\mathrm{col}=\big(u+2.06\sqrt{eu}+4.74e\big)^2,\qquad e=\sqrt{lXp},\qquad u=\min\Big(\tfrac23\sqrt{6p}\,\big(X^{1.5}-l^{1.5}\big),\ \sqrt{12DTXp}\Big),
```

and for a classical attacker $\mathrm{col}=X^2p/2$. In both terms, $l$ and $l_V$ include the calls $T_c$ that the last part of the proof names.

With no honest calls and no limit on depth, col is $\frac83T^3p$, which has the familiar shape of quantum collision search. Its other terms pay for the challenger's $l$ classical calls.

*Proof.* Calls are atomic by Assumption R.

*Hashes open in one way.* Outside COL, a recorded digest comes from one point. So two recorded evaluations of a named hash, the PRF or a chain with equal outputs are the same evaluation. Their last points are equal, and we recurse on the chaining value, as in Lemma K of the specification. A first block carries the start flag and its own $`K_{\mathrm{dom}}`$, which separates $\mathsf{cm}$ from $\lambda$ although both hash 120 bytes. A chain's blocks carry their domain, their number and a flag for the last, and block 0 fixes the length of $E$. The PRF is the only one-block hash of 16 bytes. No such output is a digest of $\mathrm{H2}$, $\mathrm{G}$ or $\mathrm{B2}$.

By R8, an equal $\mathsf{txid}$ or $\mathsf{sighash}$ gives equal $m$, expiry, branch id, transparent items, payer indices and $`\mathsf{eff}_i`$, and equal fields and $w_0$ under each $`\mathsf{eff}_i`$. Two descents of a fee ladder to one $w_0$ agree level by level, as in Lemma 5 of [subset-closed stamps](../recursion/subset-closed-stamps.md). A level $j>k$ would equate an output of $`H_{\mathrm{lad}}`$ with an $E$. So $j\le k$, and $w_0$ determines $k$ and the preimage of $E$.

*(a)* Each case leads to $\mathsf{pol}$ in $E$. An identifier determines its key. An output of $`H_{\mathrm{mk}}`$ is no PRF output, and so no dummy key. A slot that shows a note's identifier is therefore a spend with that $(\mathsf{nk},\mathsf{rcm},\lambda)$. The leaf $\lambda$ determines $\mathsf{cm}$, $\mathsf{pk}$ and $\mathsf{pol}$, and rule S4 puts $\mathsf{pol}$ in $E$. A dummy identifier determines $\mathsf{th}$ and so $w_0$, which determines $E$.

Rule A's path to $\mathsf{pol}$ follows the recorded tree, so its leaf is a recorded one. That leaf is in date, since $`\mathsf{from}\le e(h)\le e(t)\le e_{\mathrm{exp}}<\mathsf{until}`$, where the proof refers to block $h$ and $`e_{\mathrm{exp}}`$ is the epoch of expiry. If its keys are direct, then each sound one signed $\mathsf{msg}$, as there is no Forge. Otherwise its sound chain key signed the certificate's digest, and by R4 it did so in certify, for this $(\mathsf{sub},\mathsf{pol},\mathsf{until}')$. Since $`e(t)\le e_{\mathrm{exp}}<\mathsf{until}'`$, the key $\mathsf{sub}$ is sound, and it signed $\mathsf{msg}$.

By R4 again, any key, even an identity key, signs an output of $`H_{\mathrm{msg}}`$ only in approve, for a range that its device opened. That range has the same $(\mathsf{sighash},\mathsf{lo},\mathsf{hi})$, and $`\mathsf{lo}\le i\le\mathsf{hi}<m`$. So D1 opened part $i$, and recomputed its $E$, its fee ladder and its $`\mathsf{eff}_i`$ under $\mathsf{sighash}$. A key may serve several accounts, because $E$ fixes $\mathsf{pol}$.

*(b)* We have $j\le k$ already. The fee schedule is increasing, and is fixed by $`\mathsf{eff}_i`$ and the branch id. Rule O checks that $\mathsf{f}(k)\le v_0$.

*(c)* Two occurrences have the same effects and the same preimages of each $E$. If there is a transparent input, they contradict X1. Otherwise, by C1a, the sum $\sum(\mathsf{pub}+\mathsf{f})$ over the parts is the fee plus the transparent outputs. These are nonnegative amounts, and the fee is positive by C1b, so the sum is positive. Sum rule B over the parts in its coordinate 0, which holds the native coin. Links open in one way and cancel, and by C1b none enters the first part or leaves the last. Every witness meets rule O, so each output 0 is worth at least its fee. Hence $\text{inputs}=\text{outputs}+\sum\mathsf{pub}\ge\sum(\mathsf{f}+\mathsf{pub})>0$. Some slot is therefore a spend, pinned in both occurrences, which contradicts DS.

*(d)* $E$ fixes each part's range, and D1 checks that all the parts of a range name it. So the approved ranges of a transaction are equal or disjoint. By D1 again, a device that approves a range holds a blob for the policy of each of its parts, so every approval of a message shows a loss for each of those policies. The device saw the true pins and values, since $\lambda$ and $\mathsf{cm}$ open in one way. Its own outputs are in $`\mathsf{eff}_i`$, and are appended with a fee of 0 or $\mathsf{f}(j)\le\mathsf{f}(k)$. An own output that only another approval logged is worth at least 0 after its fee, by (b). So for each account, an execution loses at most the loss shown, taken with its sign. By (c), each message is executed once.

*(d′)* Any approval of an accepted $\mathsf{sighash}$ has the witness's $`\mathsf{eff}_i`$, $w_0$ and $E$, so $\mathsf{lo}$ fixes $\mathsf{hi}$. Take one approval for each approved $(\mathsf{sighash},\mathsf{lo})$ in the chain. This set is closed, by (a) and because a named neighbor lies in a range of the same confirmed call: a call opens only the parts of its ranges, and its confirmation logs all of them.

One value needs care. A range's incoming link is in none of its $`\mathsf{eff}_i`$, so the device's opening of it may differ from the witness's. Fix an asset, and let $I$ and $O$ be a part's net carries in and out in that asset. Adding rule B over the coordinates that hold the asset gives, in both views,

```math
I=\text{outputs}-\text{inputs}+O+\mathsf{pub},
```

where $\mathsf{pub}$ counts only for the native coin. The pins, the outputs, $\mathsf{pub}$ and the outgoing link with its flag are the same in both views, and open in one way. So the device's $I$ is the true one, whichever opening it was given.

By C1b, the true carries have $I(i+1)=O(i)$. Rule D3 allows only own outputs, payees and outputs of value 0. So the losses shown for a range's accounts sum to

```math
\text{payees}+\text{caps}+\textstyle\sum\mathsf{pub}+O(\mathsf{hi})-I(\mathsf{lo}).
```

Transparent inputs are nonnegative, so $\sum\mathsf{pub}$ is at most the unknown line plus the transparent outputs. Now sum over $J$. A link with both ends in ranges of $J$ cancels, and any outflow shown for it only raises the bound. A link with one end in $J$ was not named, so its term, $O(\mathsf{hi})$ or $-I(\mathsf{lo})$, is at most the unnamed outflow shown. Move the accounts outside $\mathcal{P}$ to the right-hand side, and bound the real losses as in (d). The sets $\mathcal{Q}$ of different ranges are disjoint, so each transparent output is shown under one message.

A handle opens in one way, and the sealed token that the host supplies with it fixes only a channel key. A contact is genuine, as there is no BlobForge, and its $\mathsf{cid}$ opens in one way. By D6 the payer's device checks the signatures of a full quorum in the call that it approves, so its Ver accepted a signature under a sound identity key. By R4, that key signed this $(\mathsf{aid},\text{root},\text{class},I)$ in sign root, on a blob with $`\mathrm{H2}_{\mathsf{vs}}(\mathsf{pol})=\mathsf{aid}`$, and hence for $(\mathsf{vs}',\mathsf{pol}')$. By R5, the path that the payer's device hashed from its body follows the recorded tree down to a leaf, and from there to a handle. So the body is the one that sign root built under D6.

*The probability.* Let $\mathcal{C}$ halt at the first Forge, BlobForge or Rv, and recall that Rv implies COL. Until then the devices sign under their true public keys, by R3. Call by call, the program of $\mathcal{C}$ is one that DEV allows. The values that Section 1 does not hand out are the seeds, the wide and named keys and the signature's secrets. The specification's calls export none of them, and use them only to derive keys and handed-out values, to sign, to seal and unseal, and to compare the two signing passes. So $\mathcal{C}$ gets its own keys from Gen, its signatures from Sign and its blobs and contacts from Seal and Unseal, and computes all else from the request and handed-out values. It checks foreign signatures by Ver. Its KEM and transparent work lie in $\mathrm{Ox}$, and its session chains are open calls on messages and handed-out values.

Two computations do call the signature's families. Recovery builds the keys of hot accounts, which takes [231,005 calls](../../code/signing/ladder-hypertree-signatures/reference/counts.out) for a key of the 640-call set, and the fingerprint takes [5,361](../../code/signing/ladder-hypertree-signatures/reference/tests.out) for a build. Both are functions of handed-out or public values, so a classical wrapper of $\mathcal{A}$ can compute each once, after time 0, with the same distribution of messages. It also computes the messages of clause (iii) of Assumption R. Its calls count in $T_c$, and so in $l$ and $l_V$. No event reads them, since a hot policy holds no key of the game and has no blob.

For COL, leave out families 1, 2 and 5 to 10, $\mathrm{Xk}$ and $\mathrm{Ox}$. The challenger's other calls, including those for $`K_{\mathrm{dom}}`$ and keyed $\mathrm{H2}$, are at most $l$ classical queries for whole cells. So the collision bound for a quantum and a classical budget applies, which is Lemma 3C of [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md), with $p_0=p$ and $e_0=0$. A union bound finishes the proof. ∎

Versions of parts (a), (d) and (d′) are proved in [Lean](../../lean/quantum-proofs/quantum-layer-ledger-bounds) for a model of the rules (`ApprovalLoss.wBinding`, `ApprovalLoss.key_loss`, `ApprovalLoss.dest_chain` and `ApprovalLoss.dest_log`), assuming DS and X1 and in the absence of Forge and COL. That model uses a single hash for both $E$ and the fee ladder, imposes (b) as a rule, assigns each policy to a single account, and has no identifiers, handles or contacts. It assumes that the logged approvals passed the device's check and, for `dest_log` and `closed_of_covers`, that a call is logged with all its ranges and that each transparent input under one of the user's own keys was signed in a logged call. In `key_loss` and `dest_log` honest keys sign no certificates; `covers_cert` and `closed_of_covers` carry `chain_loss` and `dest_chain` to delegates. The bound of `key_loss` sums over all the logged approvals under an honest key, not one for each message.

The theorem starts from the screen. It does not say which account or contact a displayed name, 66 bits of account words or a 33-bit contact code stands for. It leaves aside transparent accounts, delivery and the rules for receiving, the specification's guarantee that notes stay spendable (its Theorem 2(e)), and its options for checking a signature outside the payment's proof. It treats $\mathrm{B2}$ as an oracle of its own, although in P2 and PD that hash may share a compression function with $h_t$. The step from witnesses to proofs is the subject of [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md).

### Another signature scheme

The seeds and blobs can be dealt with once, leaving an ordinary signature game.

**Modular form.** Take any signature scheme for $n_d$-bit messages that is checked inside the proof, and devices as in Theorem 1. Let its $\mathsf{sk}$ be used only through the oracles of its own game. These are Gen, Sign and whatever else the device emits, such as Run, a cache or partial outputs, with a hedged signer's randomness fresh or repeated as the host can force. A *run* is a message with its randomness, and a key is now sound while its device is uncorrupted and it has made at most $q$ different runs. The seal of Section 2 is left out, since its key comes from $\mathsf{sk}$. So in Theorem 2 the device meets R3 by recomputing $\mathsf{ak}$ or by a blob. Let $\mathsf{sk}$ be a uniform string cut from one cell of $\mathrm{H2}$, and let the scheme's calls avoid $\mathrm{Xk}$ and the $\mathrm{H2}$ tags of seeds and wide keys. COL leaves out the scheme's own families, but includes any digest of a public key, and the scheme's calls within COL's range count in $l$. Then, with $e_2'=U'2^{-\kappa}$, there is a forger $\mathcal{B}$ with

```math
\sqrt{\mathrm{Adv}_{\mathrm{DEV}}}\le2\sqrt{DT}\Big(\sqrt{e_1}+\sqrt{e_2'}\Big)+\sqrt{\mathrm{Adv}_{\mathrm{SIG}}(\mathcal{B})+l(e_1+e_2')+V_b2^{-\tau}+4U'^22^{-\kappa}}.
```

Here $`\mathrm{Adv}_{\mathrm{SIG}}`$ is the probability of an existential forgery under chosen messages, for $U$ independent keys and adaptive corruptions that reveal $\mathsf{sk}$. A key that passes $q$ runs counts as corrupted, and the calls of its further runs are charged to the forger as classical queries.

*Proof.* Make passes 1 and 2 on $\mathrm{Xk}$ and those tags only, with everything else that the scheme calls held fixed. The scheme's calls never land in a closed set, so only the $l$ other calls are charged as open calls. After pass 1, the $j$-th new signing key is a uniform string drawn at time 0. It occurs in the input of no closed call, since pass 2 now closes only the points of device keys, blob keys and contact keys. A point matches at most $U'$ of these, so $e=e_2'$. The bad events are two equal seeds, two equal keys of one of these three purposes, an open call at an unreleased point, and BlobForge, and the terms under the root cover them.

In the ideal run that remains, $\mathsf{sk}$ is read only by the scheme's oracles, until its device is corrupted. So $\mathcal{B}$ can run it. It takes the $j$-th key of its own game for the $j$-th signing key, and passes on the calls to that key. At Corrupt it corrupts the keys that the device has made, and writes each $\mathsf{sk}$ into its cell before it releases the points of the seed. A Forge is then a forgery under a key of that game which is uncorrupted and within its $q$ runs. ∎

$\mathcal{B}$ runs $\mathcal{A}$ and $\mathcal{C}$ once, with oracle access to all the hashes and to the private tables, for which a $2T'$-wise independent function serves if $T'$ counts all the calls to them (K6). That takes about $4T'^2$ multiplications, unless the machine has a random function of its own, as in class X of the quantum tower theorem. It makes $T$ quantum queries in $D$ rounds and $l+l_V$ classical ones, and is charged for the calls of runs past a key's $q$. It also makes $T$ lookups among at most $5U'$ entries, which are the released seeds, the released keys of three purposes and the cells that hold an $\mathsf{sk}$. Each lookup has logarithmic cost with quantum-accessible memory, and is otherwise a scan. If the scheme's security is not proved by counting queries, the attacker's time must be bounded too. For the [preimage-proof signature](one-call-device-signatures.md), [its quantum analysis](preimage-proof-signature.md) bounds $`\mathrm{Adv}_{\mathrm{SIG}}`$, and for any other scheme that bound is a hypothesis.

### Long inputs cost nothing more

It remains to justify the format LC of Section 1. Let Rep be the event that $\mathcal{C}$ has evaluated $P(s)=P(s')$ with $s\ne s'$, and let $\mathcal{C}^\circ$ be the challenger that halts at Rep, with no win.

**Lemma (long calls).** Under LC the following hold.

(i) Rep implies that two different recorded points of $\mathrm{ph}$ have equal cells, and hence COL.

(ii) Before Rep, different typed inputs of $\mathcal{C}$'s calls to one oracle have different points.

(iii) The probability of a win against $\mathcal{C}^\circ$ obeys the bounds of Theorem 1 and of the modular form, where $\mathcal{B}$ also gets $\mathrm{ph}$. $`\mathrm{Adv}_{\mathrm{DEV}}`$ exceeds it by at most $\mathrm{col}(T,D,l;2^{-512})$, which gives 170.1 bits at $D=T$ for the loads of Section 6.

(iv) Theorem 2 holds with R8 read on typed inputs. In its bound, $`\mathrm{Adv}_{\mathrm{DEV}}`$ may be read as the probability of a win against $\mathcal{C}^\circ$, so no term is added.

*Proof.* (i) Suppose that no two different recorded points have equal cells. Then the last points of the two chains are equal, and so are their lengths, last blocks and previous chaining values. Repeating this gives $s=s'$.

(ii) Equal points have equal tags, lengths, counters, bits and keys. They also have equal rests or equal values of $P$, which $\mathcal{C}$ evaluates before the call.

(iii) By (i), Lemma 3C bounds $\Pr[\text{Rep}]$, with $p_0=2^{-512}$ and all oracles but $\mathrm{ph}$ left out. For $\mathcal{C}^\circ$, run the three passes with $\mathrm{ph}$ sampled as a table, and let $\mathcal{C}^\circ$ send $\mathcal{A}$ each handed-out value that it uses, pads included. By LC1 and LC2, every argument of $P$ is then a function of the tables of the pass and of the view in the sense of K3, which holds the messages and the answers to open calls. This includes the decryption $z'$ in Unseal. So the inputs of $\mathrm{ph}$ and the halt at Rep read no unreleased secret, and do not read $b$. Keys appear unhashed in their points (by LC3 for the use keys). So the closed sets of passes 1 and 2 are still fixed at time 0, and a point matches as many keys as before.

The passes use the distinctness of $\mathrm{H2}$ inputs three times. The point of a use key belongs to no other typed input, by LC3. In pass 1 a new derivation path names an unread cell, since by (ii) $\mathcal{C}$ has not called its point, and $\mathcal{A}$'s queries do not reach an unreleased table. And in BlobForge, if $(\mathsf{tag},\mathsf{ad},z')$ was not sealed under the key, then by (ii) its mac point is that of no Seal. Pads are cells under another tag (R1), independent of the macs and keys in $R_0$, so $R_0$ has still not read the mac cell. Pass 3 reads $\mathrm{H2}$ and $\mathrm{ph}$ only as tables.

(iv) Outside COL there is no Rep, so by (ii) equal recorded digests give equal typed inputs. That is all that the proof of Theorem 2 takes from injective encoding. A violation therefore implies COL, or else a Forge or BlobForge with neither Rv nor Rep before it, which is a win against $\mathcal{C}^\circ$. Lemma 3C bounds COL at the same $p_0=p$ with the points of $\mathrm{ph}$ included. ∎

Lemmas 1 and 2 and Theorem 3 use no long call. The figures of Section 5 that rest on Lemma S are stated for calls with bit 0.

## 4. Who can raise the fee

The fee ladder lets a host raise a fee with no new signature or proof, because these depend on the bottom $w_0$ of the chain and not on the level. If a payment is stuck at level 2, the host publishes $w_3$, and validators hash it down to $w_0$. A miner would like to take that step too, and would have to invert a hash or guess the salt $\theta$ in the top value $E$. Those who hold $\theta$, or the key that derives it, can reach the cap by design: the host, the prover, co-signers, viewers and former delegates. Here we bound an attacker who holds neither, when the salt is uniform.

In the game, $\mathcal{A}$ creates up to $N$ fee ladders, choosing everything in $E$ but the salt, among the values that rule L, the class 0 and the allowed shapes admit. For each one, $\mathcal{C}$ draws a $\theta$ of $`k_\theta\le n_d`$ bits and returns $w_0$ and $\mathsf{th}$. The attacker may ask for any $w_j$ with $j\le k$, and $J_i$ is the highest level that it has been given on ladder $i$. It wins with a level $j$, where $`J_i<j\le8`$, and a value that hashes down from there to that ladder's $w_0$.

One detail of the layout matters. $E$ takes at most six blocks, and $\mathsf{th}$ and $`H_{\mathrm{lad}}`$ take one each. The first block of $E$ starts with seven 64-bit words that describe the part, so it may have room for only $s$ bits of $\theta$. An attacker could tabulate that block. The secret then lies in the next point, which holds the block's digest and all the rest of $\theta$, since $\theta$ directly follows the seven words. The seven words take fewer than $2^{36}$ values, from 12 shapes, 9 caps, $2^{20}$ ranges and $2^8$ strings of kinds. Let $\nu$ be the expected largest number of $s$-bit prefixes that share a digest, the maximum being over those values, and let $\nu=1$ if all of $\theta$ fits. A guess at the point that completes $\theta$ then succeeds with probability at most $`p'=\nu2^{-k_\theta}`$.

**Theorem 3 (fee raise).** With this layout of $E$, the probability $\mathrm{Adv}$ of a win satisfies

```math
\sqrt{\mathrm{Adv}}\le\big(2\sqrt{DT}+30\sqrt T+3\big)\sqrt{Np'}+\big(2\sqrt{DT}+3\big)\sqrt{Np}+\sqrt{8N^2p'}.
```

For a classical attacker, $\mathrm{Adv}\le N(T+8)(p'+p)+8N^2p'$.

The first term pays for finding a hidden point of a ladder, and the second for finding some other preimage. For the second we use K2 of [the oracle lemmas](../quantum-proofs/quantum-oracle-kit.md): if each point has targets of density at most $e$, chosen independently of the oracle, then $g$ points that the attacker outputs include a hit with probability at most $(2\sqrt{DT}+\sqrt g)^2e$.

*Proof.* If $\theta$ does not fit in the first block, sample the cells of all first blocks as a table. The challenger reads that table without calls. The bound on $\mathrm{Adv}$ is concave in $\nu$, so we may average over the table at the end.

Unlike the keys of Theorem 1, a salt is drawn in the middle of the game, when $\mathcal{A}$ may already have queried its points. Lemma K3c of [closing atomic runs](../quantum-proofs/closing-atomic-runs.md) extends K3 to this case. It covers a *run* of closed calls made while $\mathcal{A}$ is idle. If the $j$-th point takes any given value with probability at most $p_j$, over the run's fresh randomness and answers, then $N$ runs add $2\sqrt{TN}\sum_j\sqrt{p_j}$ to $\Delta$. Creating a ladder is a run of at most 15 points: the blocks of $E$, the steps of the ladder and $\mathsf{th}$. Each holds $\theta$ or a fresh answer, so $p_j\le p'$ and the runs add $30\sqrt{TNp'}$. Giving out $w_j$ releases the ladder's points below level $j$.

The ideal run $R_0$ draws the values $w_0,\ldots,w_8$ of every ladder at time 0, and takes $w_k$ for $E$. It is bad if two ladders share a point of $E$, the point of $\mathsf{th}$ or the value at some level, which makes 16 events for each of $N^2/2$ pairs. It is also bad if one of the at most eight calls that check the attacker's answer lies in $\mathrm{Cl}\setminus\mathrm{Rel}$. These are the only open calls. An unreleased point holds $\theta$ or an output that is in no message, and a given point can match only one point of each ladder. So $e=Np'$.

It remains to bound a win in $R_0$. Hash the answer down, and take the highest level up to $J_i$ at which it agrees with ladder $i$. The call that gives this value is not at a released point of ladder $i$, by the choice of level, nor at one of another ladder, outside the bad events. So the oracle, which is independent of the ladders, has hit one of the $N$ values at that level. K2 with $g=8$ gives the second term. A classical query comes either before or after a ladder's run, so it pays $p'$ only once for each ladder. ∎

In P1 a 256-bit salt has $s=64$, and $\nu\le1+2^{-93}$. With $2^{40}$ ladders the bound gives 214.9 bits classically and 105.9 against quantum queries. With $2^{64}$ ladders it still gives 93.9, far above the signature's 62.9. In P2 we take 96-byte blocks and a 384-bit salt, so that $s=320$ and $\nu\le6.01$. In PD a 256-bit salt fits in an 88-byte block. At $2^{40}$ ladders, P2 gives 169.2 bits against quantum queries of any depth, and PD gives 151.9 against queries in $2^{62}$ rounds ([script](../../code/signing/device-authority-quantum)).

The step to real payments is a sketch. A raise needs no proof, so soundness plays no part. But $\theta$ is in the witness of the payment's proof, so that proof must first be simulated, as in Theorem 3 of the specification. The device also derives $\theta$ from a key and a nonce, so passes like those of Theorem 1 must make it uniform. That asks the host not to repeat the nonce, or a level published for one transaction may serve for another (Section 10 of the specification). The passes close the points of the keys above $\theta$, among them $\mathsf{vs}$, the nodes of a key tree and the part key. A pass on $U''$ keys of $\kappa$ bits adds $2\sqrt{DTU''2^{-\kappa}}$ to the square root of the bound, besides constant terms. So in P2 these keys need 48 bytes, as $\theta$ does: $2^{40}$ keys of 32 bytes would leave at most 106.9 bits.

## 5. Which hashes must resist collisions

The signature gets by with 128-bit labels, because a forger must hit values that the signer fixed. One might hope for the same in Theorem 2, and do without the term col. But our device has no randomness, and a host that holds $\mathsf{vs}$ can predict what it will hash in a transaction. The host can also vary those values, through its nonces, the way that it splits amounts, and other people's parts. So it can search for both halves of a collision by itself.

### What a collision would buy

Here is the simplest such attack on our design. The host prepares many variants of a harmless payment, which differ in a nonce, and many variants of a theft, which differ in a memo. It finds one of each with the same $\mathsf{sighash}$. The user approves the harmless one, and its signature serves for the theft. A collision anywhere from $`\mathsf{eff}_i`$ up to $\mathsf{msg}$ does as well.

The table sketches the other attacks. Each is a generic search in an ideal hash, at 1 to 100 calls per trial. With 256-bit digests a collision takes about $2^{128}$ classical trials, or $2^{85.3}$ by the algorithm of [Brassard, Høyer and Tapp](https://arxiv.org/abs/quant-ph/9705002), which needs quantum-accessible memory.

| Collision in | How it is used | Parts of Theorem 2 that fail |
|-|-|-|
| $E$ after its first block, or $`H_{\mathrm{lad}}`$ | $E$ names no output, and the host may try any salt. It finds the same $w_0$ for other notes of equal total value, and the transaction runs twice on one signature. | (a), (c), (d) |
| $`H_{\mathrm{lad}}`$ against $E$ | The fee ladder gains a level above its cap. | (b) |
| $\mathsf{cm}$, and also $\mathsf{lk}$ or a second $\mathsf{cm}$ | A payer sends the account a large note that also opens to a small value. When it is spent, the device is shown the small value, and the rest leaves by a link or an output with two openings. | (d) |
| $\lambda$, and also $\mathsf{lk}$ | The same, with a leaf that opens to two notes. A leaf's first block holds no block hash, and a miner can fix the leaf's position. | (d) |
| $\mathsf{pol}$ of a shared account | Honest keys are fixed by seed and index. So a corrupt member can prepare a leaf that has an honest key and collides with a leaf of its own keys. | (a) |
| The running hash of a session that pages | The host has one item shown, and supplies another in a sweep. | (a), (d), (d′) |

The last row is why a session keeps whole digests. Unkeyed and cut to 128 bits, its hash would fall to $2^{64}$ classical trials.

These sketches match col up to constants for $`l<2^{85}`$. Beyond that there is a gap. At $l=2^{107}$, col gives 73.2 bits against quantum queries, while a search for a second preimage of the $`\mathsf{eff}_i`$ of any of $2^{94}$ requests, if all are still usable, takes $2^{81}$.

For handles, contact ids and handle roots, and for the certificates of corrupt delegates or shared accounts, we use collision resistance without claiming that it is needed. Collisions in $\mathsf{pk}$, $\mathsf{mk}$, the identifiers, $\mathsf{th}$ or the value under leaf 7, or in $\mathsf{cm}$ or $\mathsf{lk}$ alone, threaten other guarantees. They could create value, destroy a note or block a payment (see Theorems 1 and 2(e) of the specification).

### Where second preimages are enough

Some values are out of the host's hands. A *single* account, which has just one member, is a function of the seed and a derivation path. Its hashes are targets fixed in advance, like the labels of a key.

**Lemma S (static targets).** Let $\mathcal{C}$ evaluate a set $\mathrm{St}$ of points at time 0, independently of $\mathcal{A}$, with outcome $z$. Give each other point $x$ a set of at most $m(z)$ digests of $\mathrm{St}$, determined by $x$ and $z$, and put $`m=\mathbb{E}\,m(z)`$. Let $\mathcal{C}$ record at most $l$ calls outside $\mathrm{St}$. The probability that a recorded call outside $\mathrm{St}$ has a digest in its set is at most $(2\sqrt{DT}+\sqrt l)^2mp$, or classically $(T+l)mp$.

*Proof.* Given $z$, the oracle is uniform outside $\mathrm{St}$. Follow the proof of K2, and let $\mathcal{C}$ halt at its first call in the set $S$ of that proof, as in Lemma 3′(ii) of [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md). A hit implies that halt, which on the right has probability at most $lmp$. ∎

Collisions inside $\mathrm{St}$ add a constant term. The cells of the signature's families, from which the public keys come, are sampled first. We can let $\mathrm{St}$ hold every single account that the seeds can derive. Or we can first make pass 1 of Theorem 1, which adds $2\sqrt{DTe_1}+\sqrt{le_1+U_s^22^{-(\kappa+1)}}$ to the square root of the bound. Each account that is touched then takes a view seed and keys drawn at time 0, so only the $U$ accounts in use count. We [compute](../../code/signing/device-authority-quantum) the better of the two, in P1 with $U=2^{30}$ and $l=2^{77}$.

- *The policy.* Whether an account has a chain key depends on an index that the attacker picks. So $\mathrm{St}$ holds both trees, with nine leaves between them. Inner nodes have a domain for each level, with at most five nodes, so $m=9U$. This gives 222.6 bits classically and 109.9 against quantum queries, where col gives at best 128.4 and 84.8.
- *An address.* By itself, a second opening of $\mathsf{pk}$ lets the attacker publish a victim's identifiers only if both openings have the same $\mathsf{nk}$. The point shows $\mathsf{nk}$, so $m\le1+2^{-8.8}$ if $\mathrm{St}$ holds at most $2^{124}$ values of it. This gives 255.9 and 126.9 bits against such an opening. Other ways to publish those identifiers, such as finding a dummy key equal to a note's $\mathsf{mk}$, still fall under col.
- *A certificate for an honest delegate.* Here the order of the fields matters. The specification hashes $\mathsf{sub}\Vert\mathsf{pol}$ in one block and the date in a second. The last call then names no account, so $m=2^{32}U^2$, and against quantum queries col is the better bound. Take $`H_{\mathrm{cert}}([\mathsf{until}']\Vert\mathsf{sub}\Vert\mathsf{pol})`$ instead, and let $\mathrm{St}$ hold both calls of every triple. Rule A forces the victim's $\mathsf{pol}$, and the two calls show 192 and 64 bits of it. So $m=2^{32}U(1+2^{-5})$, where the last factor counts policies that share those bits. This gives 193.9 and 95.9 bits, with a constant term of $2^{-101.9}$.

### Would a salt help?

A signer can turn collisions into second preimages by salting what it hashes, as in the randomized hashing of [Halevi and Krawczyk](https://doi.org/10.1007/11818175_3) (CRYPTO 2006). [Grilo, Hövelmanns, Hülsing and Majenz](https://eprint.iacr.org/2020/1361) analyze such a salt against quantum queries by adaptive reprogramming, for hash-and-sign and the message compression of XMSS. Here the salt would have to protect a whole chain of calls.

**Lemma T (target collisions).** Let $\mathcal{C}$ make $N$ runs of $h$ calls, during which $\mathcal{A}$ is idle. The first point of a run holds $\sigma$ fresh random bits, and each later point holds the previous digest. Let $l$ count all the calls of $\mathcal{C}$, those of the runs included. With $X=T+l$, the probability $P$ that one of the runs' digests is also that of a recorded call at a different point satisfies

```math
\sqrt P\le2\sqrt{XN}\,\big(2^{-\sigma/2}+(h-1)\sqrt p\big)+\big(2\sqrt{DT}+\sqrt l\big)\sqrt{hNp}+N\sqrt{2^{-\sigma}+h^2p}.
```

*Proof.* By K3b of the oracle lemmas, resampling the oracle at $N$ fresh points, each of which takes any value with probability at most $e$, costs $2\sqrt{XNe}$. Do this for the first call of every run, then the second, and so on. In each pass the later calls are open, and the outputs become the next pass's randomness. All $hN$ digests can now be drawn at time 0, and K2 gives the second term. The last term pays for repeated points and for collisions among the targets. ∎

We expect that a 192-bit salt from the device in each part would make targets of $E$, the fee ladder, $`\mathsf{eff}_i`$, $\mathsf{sighash}$ and $\mathsf{msg}$. A device with only a seed has to derive that salt, so it is random only after pass 2. The host also sees the salt of a draft that is never confirmed, so every request counts as a run. With $h=16$, the lemma gives 104.9 bits against quantum queries for $2^{40}$ requests, and 92.9 for $2^{64}$. But $\mathsf{cm}$, $\lambda$, $\mathsf{lk}$ and shared policies would still need collision resistance, so Theorem 2 would keep col and its 84.8 bits.

## 6. Parameters

Unless we say otherwise, $U_s=U=2^{30}$, $U'=2^{40}$ and $q=2^{64}$. Keys have $\kappa=k'=256$ bits and the randomizer has $\rho=224$, or 384 and 288 in P2. [A script](../../code/signing/device-authority-quantum) computes the tables.

### The 640-call set under load

The attacker can make the honest parties work for it, so the bounds depend on how much work we allow them. We take five *loads*, each with $V$ requests to devices and $V_b=V$, and $l$ includes the calls of $\mathrm{ph}$. Load B has the caps of [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md). Loads C, D and E have $V=Uq$, which is enough to use up every key. A request at load C makes $2^8$ calls and one verification, too few for an approval. At load D every request is of the largest size, with $2^{16}$ verifications, and at load E it costs as much as at load B.

| Load | $V$ | $l$ | $l_V$ | $l_Ve_3$ | col at $T=0$ |
|-|-|-|-|-|-|
| A | $2^{44}$ | $2^{52}$ | $2^{52}$ | $2^{-75.9}$ | $2^{-147.5}$ |
| B | $2^{64}$ | $2^{77}$ | $2^{77}$ | $2^{-50.9}$ | $2^{-97.5}$ |
| C | $2^{94}$ | $2^{102}$ | $640V$ | $2^{-24.6}$ | $2^{-47.5}$ |
| D | $2^{94}$ | $2^{119.3}$ | $2^{119.3}$ | $2^{-8.6}$ | $2^{-12.8}$ |
| E | $2^{94}$ | $2^{107}$ | $2^{107}$ | $2^{-20.9}$ | $2^{-37.5}$ |

The last two columns are constant terms. With 128-bit macs, $l_Ve_3$ is the largest part of $f$, since it counts every verification as an attempt at forgery. With $l_V=V_b=0$, $f$ falls to $2^{-80.7}$, which comes from keys that share a $\mathsf{pid}$ and have $`N^{*}=2^{74.25}`$ honest points each.

The load barely moves the point at which the whole bound reaches 1. Here are the bits.

| Attacker | Theorem 1 | col, loads A and B | col, load C | col, load D | col, load E | Theorem 1 plus col |
|-|-|-|-|-|-|-|
| Classical | 127.9 | 128.4 | 128.4 | 128.4 | 128.4 | 127.5 |
| Quantum | 62.9 | 84.8 | 75.7 | 66.8 | 73.2 | 62.9 |
| Quantum, $2^{62}$ rounds | 63.9 | 95.2 | 88.4 | 70.7 | 83.4 | 63.9 |
| Quantum, $2^{40}$ rounds | 85.9 | 106.2 | 106.1 | 92.7 | 105.0 | 85.9 |

The first and last columns of figures hold at every load, except that load D takes 0.1 off the last two rows. At load B the sum reaches 1/2 at $2^{126.7}$ classical queries, or $2^{62.4}$ quantum ones.

### More keys, and more signatures

The number of signing keys hardly matters to the cover. Lemma 2(i) bounds it by $2^{-130.9}$ for one key, $2^{-130.8}$ for the worst of $2^{30}$ and $2^{-130.5}$ for the worst of $2^{40}$. Simply adding the cover to $a_0$ gives $e_3\le2^{-127.8}$, and Lemma 2(ii) improves that to $2^{-127.99}$. The number of signatures matters much more. Take $V=q$ requests like those of load C, enough to use up one key. At $q=2^{65}$, Theorem 1 gives 112.7 bits classically and 55.3 against quantum queries, and at $q=2^{66}$ these fall to 85.7 and 41.8. With $V=Uq$, which uses up every key, $l_Ve_3$ is $2^{-8.3}$ at $q=2^{65}$. At $q=2^{66}$ it exceeds 1, and the bound says nothing.

A key with fewer walks averages less. The walk signature's main set has only 256, and is meant for $q=2^{12}$, so somebody has to count its signatures. Its cover is at most $2^{-159.9}$ for one key and $2^{-137.7}$ for the worst of $2^{30}$. At load A that still leaves 127.9 and 62.9 bits, which fall to 114.0 and 56.0 at twice the budget.

Seeds and wide keys do pay for their number, because one guess is tested against them all. With 128-bit seeds, the term for a generic search among $2^{30}$ of them would give about 98 bits classically and 48 against quantum queries, where a single seed gives 128 and 63. At 256 bits, the $2^{40}$ wide keys give 215.9 and 106.9. That is ample in P1, but it would be the limit in P2, where the specification widens the seeds and not these keys. Much of that loss is real in DEV: an attacker on our design can guess $\mathsf{sk}$, look up its $\mathsf{pid}$ among $2^{30}$ public keys, and test the guess against a signature of the key found. Grover's search finds a right guess in about $2^{113}$ steps. So in P2 we widen all the keys to 48 bytes.

### Wider sets

From here on, bits are against quantum queries, in $2^{62}$ rounds for PD and at any depth for P2. For 128 bits, the term $4DT2^{-n}$ asks for labels of just over 192 bits in PD, and just over 258 in P2. With every term counted at load B, the bound gives 128.0 bits at $(n,n_d,\kappa,k')=(193,323,241,201)$ in PD and $(259,387,306,266)$ in P2, and less if any one of these is lowered. Here $\rho=k'$, $k=n+8$, $\pi=88$, $\pi_h=2^{-n}$ and $\tau=256$, and the cover adds $a_0/16$ to $e_3$. So P2's 384-bit digests fall just short. At every load col gives 127.5 bits in P2, against 143.2 in PD.

A row should still be one hash call, so that call must take a block of labels, $k+\pi$ bits and an address, for which we allow 82 bits. BLAKE3 has room for 822 bits. A profile's *unit* is a function of the same shape, which takes three digests and 54 bits of tweak. It has room for 1,110 bits in PD and 1,206 in P2. One block of BLAKE2b has room for 1,280 bits with its salt and personalization (unit U1), or 1,536 if the whole chaining value is free (unit U2). Both profiles' units fit in U1, which is the wide call that [the quantum tower theorem](../quantum-proofs/tower-quantum-theorem.md) takes. In a circuit a block of BLAKE2b takes 3.1 times the room of a block of BLAKE3, [616 words against 196](../../code/quantum-proofs/depth-bounded-quantum-soundness/check_model.out).

These sets are calculated at load B, each against its own profile's attacker. The signer's calls are those expected at nodes and for the message digest, in one of its two passes. They leave out the calls in family 10 that derive secrets and subkeys, which the 104,887 calls per pass of [the 640-call set](ladder-hypertree-signatures.md) include. With secrets cut from 512-bit cells, as in that signer, these would add 26% to 52%: 73,000 calls for D4u and 109,000 for Q3u.

| Set | $n$, $k$, $\pi$ | Ladder | $M$ | $L'$ | Input bits | Rows | Signer's calls | Theorem 1 | At $U=2^{40}$ |
|-|-|-|-|-|-|-|-|-|-|
| PD, D4u | 194, 197, 55 | CL1, 93 rows, 10 zero bits | $2^{64}$ | 95 | 1,110 | 1,155 | 201,000 | 128.8 | 128.2 |
| PD, D4c | 200, 208, 96 | $\mathrm{CL}(1,2,4^{16},3;0)$ | $2^{64}$ | 94 | 1,218 | 912 | 166,000 | 129.0 | 129.0 |
| PD | 200, 208, 96 | $\mathrm{CL}(1,2,4^{17};1)$ | $2^{64}$ | 96 | 1,218 | 925 | 194,000 | 132.0 | 132.0 |
| P2, Q3u | 260, 268, 72 | ternary CL1, 161 rows | $3^{40}$ | 161 | 1,202 | 2,135 | 211,000 | 128.9 | 128.4 |
| P2 | 260, 268, 72 | ternary CL1, 161 rows | $3^{39}$ | 170 | 1,202 | 2,143 | 187,000 | 128.9 | 127.3 |
| P2, Q4c | 259, 267, 80 | $\mathrm{CL}(1,2,4^{22},2;0)$ | $2^{64}$ | 128 | 1,517 | 1,199 | 389,000 | 128.4 | 128.2 |
| P2 | 256, 264, 80 | $\mathrm{CL}(1,2,4^{22},1;0)$ | $2^{62}$ | 135 | 1,450 | 1,195 | 356,000 | 126.9 | 125.3 |

In every set the message digest $\mathsf{D}$ has 8 zero bits. The 4-ary sets have $w=4$ and a top level of $2^{10}$ ladders. Below it come four levels of 64 ladders and six of 32, or two and eight if $M=2^{62}$. The ternary sets have $w=5$, a top level of $3^6$ ladders and eleven levels of 27, one of which grows to 81 if $M=3^{40}$.

Coded ladders save rows but need wider calls. D4u and Q3u fit their profiles' units, while D4c needs U1 and Q4c needs U2. Adding col leaves the PD figures as they are, and brings Q3u and Q4c to 127.4 at $U=2^{30}$. The last column matters because $2^{30}$ is only one key per seed, and a host can have a device derive 64 delegate keys with no confirmation. A few more digits can win back what the cover loses there: the second ternary set keeps 128.4 bits with $L'=174$.

Rows count hash calls only. A circuit also packs labels across the inputs of a unit, and for Q3u it splits 425 bytes into ternary digits, 32 for each of the 12 ladders and 41 for $\mathsf{D}$.

## 7. What the specification must add

The theorems are about the specification with rules R1 to R8, the format LC and the changes below. None of them adds a hash call to the circuit.

- *Sessions (R7).* Rule D0 meets this, with nothing read twice. A device that pages instead follows the rule of Section 8, and has a session key $\mathsf{ks}$ with tags of its own.
- *Own key (R3).* The key tag meets this, provided that the build's fingerprint enters the derivation of $\mathsf{sk}$, so that a build with another fingerprint derives other keys and refuses the tag. It is the hypertree's 256-bit token, which we read as the seal of Section 2, a call in family 10. So $`\mathrm{Adv}_{\mathrm{DEV}}`$ in Theorem 2 is for the variant with a sealed public key, and the check of the tag is an Unseal that comes before Sign.
- *Names (R1).* Calls under a named key name $\mathsf{pid}$. The signer's PRF and the identifiers of parameter sets lie in family 10, under different purposes. Those 32-bit identifiers must differ, which is checked once for each table of circuits.
- *Widths (R6).* In P2, all the wide, use and named keys have 48 bytes, as do $\mathsf{nk}$, $\theta$ and the keys above it (Section 4). The whole digests that R8 lists have 48 bytes in P2 and 352 bits in PD. The chain for $E$ keeps its order of fields, in blocks of 96 bytes in P2 and 88 in PD, as Theorem 3 assumes.
- *Macs.* In P2 and PD, blobs and contacts have $\tau=256$. The seal on a public key can stand in for a blob's mac, but not for a contact's. Theorem 2 does not use the macs of tokens.
- *Certificates.* The date is hashed first, for the bound of Section 5.

Our statements also differ from those in Section 13 of the specification, which assumes properties of fixed hash functions. Working with oracles, we can allow adaptive corruption where it has static. In return we cap the honest work, count collisions between different hashes, and ask that keys be uncorrupted when the chain is shown. Its assumption on signatures also allows a fault in each session, and our theorems exclude faults.

## 8. The review rule

A small device cannot hold a large transaction. The specification's device reads each piece once, keeps what later steps need, and refuses a request that does not fit. This section is for a device that pages instead. It reads each piece from the host, shows it and forgets it, and after the confirmation it fetches the pieces again to sign them. If no rule compared the two reads, the host could have one payment shown and another signed.

The problem is a familiar one. [Klinec and Matyas](https://eprint.iacr.org/2020/281) meet it in signing for Monero, and authenticate each piece that their device leaves with the host, under a key that names the piece. [Arapinis, Gkaniatsou, Karakostas and Kiayias](https://eprint.iacr.org/2019/034) give a formal model of a hardware wallet together with its host and its user.

We use a hash chain. Suppose that the device reads three items $s_1,s_2,s_3$, and keeps only $h_3$, where $h_i$ hashes $`h_{i-1}`$ and $s_i$. To see $s_2$ again, it asks the host for $h_1$, $s_2$ and $s_3$, hashes forward, and compares the result with $h_3$. A host that passes this sweep with any other $s_2$ has found a collision.

That is most of the idea, but it is not enough. If our device had only the chain, its host could try three things that need no collision.

- *Stale data.* The device pages out a running total, and later a new one. Both are in the chain, so the old one passes a sweep. So does an item that is offered as one of another kind. Items need kinds, names and indices (RR1 and RR4 below).
- *A stolen press.* The host stalls, the user presses again, and a device that keeps that press confirms the next screen unseen. Redrawing just before a press does the same. Such races are known from browsers, and the usual cure is a delay ([Huang et al.](https://www.usenix.org/conference/usenixsecurity12/technical-sessions/presentation/huang), "Clickjacking: Attacks and Defenses", USENIX Security 2012). RR0 has one.
- *A session that gives away secrets.* If a secret decides where a sweep or a screen comes, the host learns some of it by seeing how far a session gets. If a check may stop at the first wrong byte, the host learns the mac of a forged blob one byte at a time (RR7 and RR8).

### Steps and values

A call is a program $\Pi$ on the device's RAM, with six kinds of step that reach outside it. An *input* reads a named value for the first time. It reads from the host or from a *trusted path*, a medium such as a card that the host cannot write. A *put* pages a value out under a name, and a *get* asks for an input or a page again. A *show* draws a screen, a *button step* waits for a press, and an *output* releases a result.

A *message* is any string sent to the host, and a *fetch* is one that asks for an input or for the bytes of a sweep, whose ends it names. A *verdict* is the decision to go on or refuse at a check in the specification's call. It is taken on whole values and at a known place, and a refusal ends the session. The session's *leak* consists of its reads from the host and outputs to it, its verdicts, and any cancel, buttons, timeouts and errors of a trusted path.

We sort values by who may learn them. A value is *computed from* some data if a program fixed by the build, given only those data and the oracles, returns it in every run without faults, until the event Rv of the lemma below.

- A value is *known* if it is computed from the earlier leak and from the strings that the chain has absorbed so far. The host has these anyway.
- A value is *disclosable* if it is computed from known values, strings on a trusted path, and the following data, which the program asks for by name among those that the session has derived: public keys, the contents of accounts, $\mathsf{vs}$ and its contributions, viewing keys, the random values in notes, salts, displayed codes, account words and restore tags; the outputs of the keys for tokens, words, tags and channels; and the pads of blobs and contacts that have been read or output. The list leaves out some of what Section 1 hands to the attacker, since a real device must still protect hot seeds and transparent keys.
- Everything else is *secret*. That includes the seed and its words, the wide keys and $\mathsf{km}$, everything below $\mathsf{sk}$, the tags of D5, the values $\mathsf{ks}$ and $\mathsf{rnd}$ below, hot seeds, and transparent keys with their ancestors. The bytes of a signature, blob or seal are secret until they are output.

A *secret call* is a call under a secret key, apart from those that derive or use $\mathsf{ks}$.

### The rule

**RR0 (session).** There is one session at a time, with one call in it. (Opening a payment channel is part of approve.) A session starts from a constant idle screen with RAM cleared, and drawing that screen ends it. Evictions and wipes of RAM are steps of $\Pi$, and no step writes the seed or the firmware.

The screen otherwise changes only by a show, which redraws all of it, and only after a button step under the old screen. An output through the screen is also a show. A button step takes the first press that begins after all the buttons have been up for a time $t_0$ under the screen now drawn, by the device's clock. Other presses are dropped. A confirmation is a button step, and directly follows its show. The user types only in the calls that generate, import or wipe a seed, which have no items and lie outside the lemma below.

A *paging layer* holds the state of the chain: the tip and held pairs of RR1 and RR3, indices of pages, the pending get with the bytes kept for it, and whether a sweep is running. Whatever the data, $\Pi$ reads only the tip from this layer, and changes it only as follows. An input, show or put extends the tip by its item, a put also overwrites or drops the index recorded for its name, and a get records itself as pending. The layer uses no secret but $\mathsf{ks}$.

In this section the *atomic call* is $\Pi$ with the same chain, but with each get answered from a table, by the first read, the last put or "absent". It must *conform*: on all inputs and oracles, its screens, confirmations, verdicts, secret calls with their typed inputs, and outputs with their destinations are those of the specification's call, in order. That call is as in Section 8 of the specification, with the additions of our Section 7 and without the refusal of requests that do not fit. It is one fixed program, which takes the buttons as inputs. It also takes the choices and $\mathsf{rnd}$ of RR2, where a choice only selects among the outputs that the confirmation fixed, and $\mathsf{rnd}$ is used only by a signer with randomness.

**RR1 (chain).** The chain of whole digests is $h_0=\mathrm{H2}(\text{sess0};\text{call},\text{build})$ and $`h_i=\mathrm{H2}(\text{sess};h_{i-1},s_i)`$, where the build names the firmware and hardware. Each input, show and put adds, in one step, an injectively encoded *item*

```math
s_i=(\text{kind},\ \text{name},\ \text{whether sealed},\ \mathsf{len},\ \mathsf{val}).
```

The kind says which of the three it was, and $\mathsf{len}$ is the length of the string absorbed, as counted by the device. The field $\mathsf{val}$ is that string if it is no longer than a digest, and otherwise $\mathrm{H2}(\text{sessL};\text{string})$. A show that is an output has an empty $\mathsf{val}$, and no confirmation follows it. The counter $i$ never falls or wraps, and $(i,h_i)$ is the *tip*.

**RR2 (first reads).** The names, order and sources of the inputs follow from earlier items. Each name is read once, and every bit used is absorbed. Reading back from a trusted path is an input. A confirmation fixes a set $\mathrm{Out}$ of outputs, as a function of the seed, the earlier items and $\mathsf{rnd}$. The value $\mathsf{rnd}$ is the session's only randomness, if it has any, and is drawn once after the confirmation and kept in RAM. Until $\mathrm{Out}$ ends, the only first reads are *choices* that pick a part of it, such as which export to send. None is read within a pair of signing passes, or after $\mathsf{rnd}$ is drawn.

**RR3 (sweeps).** Apart from the seed, firmware, buttons, clock and $\mathsf{rnd}$, all else from outside RAM comes by a get, in a sweep $(a,b]$ that the layer chooses. A sweep makes exactly $b-a$ steps of the chain, from a value $h_a$ to the tip or to a *held pair* $(b,h_b)$, which was once the tip or was met in a matched sweep. Every byte fetched is hashed, only hashed bytes are used, and a long string that is used is read whole. The sweep is *running* until all of this has matched.

**RR4 (answers).** $\Pi$ takes no step while a get is pending. A get lists inputs or pages by kind, name and range of bytes, and each is served by a sweep that runs while the get is pending. One sweep may serve several gets in turn, so $\Pi$ may receive the answer of an item that is not sealed while the sweep is still running. An input is answered by the item of that kind and name, and a page by the item at the index recorded for its last put. If the get was named before the sweep began, and the sweep ends at the tip, then two more answers are allowed after the match. One is the last page of that name in the sweep. The other is "absent", if $a=0$ and no item has that kind and name. Only answers reach $\Pi$. Of a sweep, the layer keeps only pairs and the bytes for the pending get.

**RR5 (silence).** While a sweep is running there is no show, button step, output, verdict, item, other sweep or use of a secret. A mismatch, error or timeout draws the idle screen and sends one fixed message. The time $t_0$ and every deadline are constants of the build. A deadline runs only while the device waits for the host, a trusted path or a button, and the clock is read for nothing else but the wait of $t_0$. A cancel is a button or a read from the host. An error is a test on known values, or is reported by the medium of a trusted path.

**RR6 (items).** The value of an item, meaning its whole string before any sealing, is disclosable.

**RR7 (messages).** (i) Every fetch is known, as is every field of an item but $\mathsf{val}$. So is whether and where each message, show, button step and access to a trusted path occurs.

(ii) A value that is not known when it is written is sealed. A fixed injective map of the build pads it to the length that $\mathsf{len}$ fixes, and it is replaced by $\mathrm{SIV}(\mathsf{ks};\text{sessS},\mathsf{ad},\text{value})$, with $`\mathsf{ad}=(h_{i-1},\text{kind},\text{name},\mathsf{len})`$ and a whole digest as mac. The key $\mathsf{ks}$ comes from the seed by $\mathrm{H2}$ under a tag of its own, and has $\kappa$ bits and no other use. The chain absorbs the sealed string, which is unsealed only after the match. Unless the value was read from a trusted path, it is a function of the seed, the build, the earlier items and $\mathsf{ad}$.

(iii) Apart from outputs and verdicts, the messages are fetches, items with their strings, chain values and fixed strings. Which one is sent is known, down to the index of the item or chain value. A verdict is sent as one of two fixed strings.

**RR8 (verdicts).** Every verdict is one of the following. It may be the output of Unseal, Ver or the seal check of Section 2 on disclosable inputs. It may be a test on disclosable values. Or it may be a comparison of the two signing passes, carried out separately for each piece, with one verdict preceding the output of each piece. A pass is allowed to stop producing pieces after its counter searches have spent a number of tries that is set by the build and is no more than $2^{32}$. Even then it sends the same messages, and the comparison fails on the first piece that is missing.

The last clause allows the padding in Section H of [the ladder hypertree](ladder-hypertree-signatures.md). The sealing in RR7(ii) is there for privacy, since the host need not know every disclosable value. Theorem 2 does not rely on it, and hands $\mathsf{ks}$ to the attacker.

### What the rule gives

**Lemma (review).** Let a device obey RR0 to RR8, and R8 with LC, and make no faults. Let Rv be the event that a matched sweep uses a false $h_a$, item or string.

(a) Rv implies COL. Before Rv, the screens of a session (except the idle screen that ends it), together with its confirmations, verdicts, secret calls and outputs, form a prefix of those of the atomic call with the same seed, $\mathsf{rnd}$, buttons and first reads. A button step takes a press that began after its screen had been on display for $t_0$; hence each confirmation began while the screen it confirms was displayed.

*Proof.* All the calls of the chain, including those for long strings and $P$, are recorded. Whenever no sweep is running, this invariant holds. The RAM of $\Pi$ is that of the atomic call, and the tip and the held pairs are true. Each recorded index is that of the last put of its name, and the bytes kept for a pending get are the table's. Steps other than a get are the same in both runs. An input, show or put hashes the same item onto the true tip, a put overwrites or drops its index, and $\Pi$ cannot write the layer in any other way. So these steps keep the invariant.

While a sweep runs, the tip stands still and only the messages of RR7(iii) are sent, by RR5. A mismatch ends the session, and with it whatever $\Pi$ computed from false answers. So a sweep that fails leaves a prefix. Suppose that it matches. Its end $(b,h_b)$ is true, so outside COL its last point is the point that made $h_b$. By R8 its $s_b$ and $`h_{b-1}`$ are true, and we repeat this $b-a$ times. The length says whether $\mathsf{val}$ is a string or a digest, and a long string is unwound in the same way. All the bytes used are hashed, by RR3. So Rv implies COL, and before Rv the pairs met in a sweep are true.

Each answer that RR4 allows is then the table's. A name has one input, by RR2, and a recorded index is that of the last put. A sweep to the tip, watched from its start, sees every later put, and one from 0 sees all the items. SIV inverts on a true string. $\Pi$ may have computed with some answers before the match, but they were true, and no answer outlives its get in the layer.

The claim on presses is RR0. No press survives a redraw, and a confirmation directly follows a show of its own session. By conformance those screens are the display that $\mathcal{C}$ logs, and by RR2 the items under them fix what the confirmation releases. ∎

[Lean](../../lean/quantum-proofs/quantum-layer-ledger-bounds) proves the claim about prefixes, for any host, any choice of sweeps and any program that reads each name once, with hashes that are injective on the recorded points (`device_run_atomic` and `session` in `ReadChain.lean`). Two sessions with a compressing hash use every kind of read (`Ex.runs`, `Ex.runs'`). The model has no timing of presses, no secrets and no probabilities.

Part (a) gives the implication in clause (i) of Assumption R and, by conformance, clause (ii). The rest of the assumption says that a session gives no secret away, and we prove it in the following model. A session's *events* are its messages, its reads from the host, its shows, button steps and verdicts, and its accesses to a trusted path. The attacker sees these events in order, screens included, but not the time between them. It chooses the reads from the host, the buttons, the timeouts and the errors of trusted paths. It is handed $\mathsf{ks}$, $\mathsf{rnd}$ once it is drawn, and the strings on trusted paths, which are outputs of the game's calls or values of its own.

**Lemma (review), continued.** Assume also XK, R1, R3 and R4.

(a′) In this model, Assumption R holds for every call that the game of Section 3 runs. (That game draws the seeds itself, so no call generates, imports or wipes one.) Sign is called only after a confirmation that fixes the signature as an output. The oracle calls of the programs that compute known and disclosable values count in $T_c$. The caps $l$ and $l_V$ also count at most one run of the specification's call for each screen, confirmation, verdict and output of a session, and one at its end.

*Proof.* We show that $\mathcal{C}$ and the classical wrapper of $\mathcal{A}$, which send each other what they compute, can produce the events of a session one by one, until Rv, Forge or BlobForge. They use only earlier events, handed-out values and calls of DEV. The oracles are fixed functions, so the events depend on the device's other calls only through the values computed, and those calls need not be made.

*Running the specification's call.* Call the screens, confirmations, verdicts, secret calls and outputs of a call its *acts*. By (a), the acts of the session so far are a prefix of those of the atomic call. The atomic call is a program that has used only the reads, buttons and choices made so far, so it has the same prefix however they are completed. Complete them by fixed defaults. By conformance, the specification's call on the completed inputs begins with the same acts. The proof of Theorem 2 writes that call as a program on top of DEV. To find an act that the attacker sees, $\mathcal{C}$ runs this program up to that act, and makes a call of DEV only when an act uses its answer. The arguments of such a call (a derivation path, a message to sign, a string to seal or unseal) appear in the typed inputs of secret calls at or before that act, or, for the ciphertext in Unseal, follow from them and the pad. So they do not depend on the defaults, and each call of DEV is one that the session makes. In the specification's call both signing passes follow the confirmation (D5), so by conformance they do in the session, and by R4 they sign the digest that the confirmed call computed. $\mathcal{C}$ keeps its records, so a repeated call is counted once. It draws $\mathsf{rnd}$ itself, at the place where RR2 does.

*The induction.* Suppose that the events so far have been produced, and that $\mathcal{C}$ holds the true items, strings and chain values up to the tip. Then the wrapper has the leak and the absorbed strings, so it can compute every known value. It can also compute every disclosable value. Public keys come from Gen, pads are handed out under LC2, and the other data in the list are handed out by Section 1 or computed from handed-out values and reads. By RR7(i) and the known place of verdicts, the wrapper learns the kind of the next event.

- A read from the host, a button, a timeout or an error of a medium is chosen by $\mathcal{A}$. By RR0 and RR5 the clock acts only through these, and any other error is a test on known values. A read from a trusted path returns a string that $\mathcal{A}$ has.
- A fetch or a fixed string is known. An item with its string, or a chain value, is named by a known index, by RR7(iii). It is one that $\mathcal{C}$ holds or has just hashed from the host's bytes.
- An input, a show or a put adds an item, and a put sends it to the host. Its fields other than $\mathsf{val}$ are known. Its value is the string read, or is disclosable by RR6, and if it is sealed the wrapper seals it under $\mathsf{ks}$. $\mathcal{C}$ extends the chain. A show that is an output has an empty $\mathsf{val}$.
- An output, on any medium, is an act, and $\mathcal{C}$ finds it as above.
- A verdict is, by RR8, a test on disclosable values, or the answer of a call of DEV on such values, or a comparison of the passes. In the specification's call without faults the two passes compute the same function of the same data. So a comparison fails only where the tries are used up. A pass searches only for the counter of the digest, for those of the heads on its path and for those of the fingerprint, which are public. The build fixes the order of these searches, and the answer of Sign holds the counters found. So that place follows from the answer of Sign. Key generation builds only the top level, which has no head, so there it follows from the fingerprint alone.

A sweep's fetches name its ends and its bytes, all of which are hashed, by RR3. So $\mathcal{C}$ makes the sweep's calls on the host's bytes, sees whether it matches the true $h_b$, and compares the bytes with the true ones. Hence Rv is a test on messages and handed-out values, and the chain's calls are open calls on such values. While a sweep runs on false bytes, those bytes are in the leak, the definition of known values still applies, and RR5 allows no act. A session ends by a refusal, a mismatch, an error, a timeout, a cancel or the end of $\Pi$, each of which is an event, or because $\mathcal{A}$ stops answering. So the cut is computed with the events.

$\mathcal{C}$ finds each output by a run of the specification's call, and also runs that call up to the last act seen at each confirmation and at the end of the session. So whenever an output is released, $\mathcal{C}$ has recorded one run of that call, on a complete request, whose acts include the logged display, its confirmation and that output. This run supplies the device's openings, which the proof of Theorem 2 compares with the witness. Calls on defaults are further open calls, and count in $l$, or for Ver in $l_V$. The wrapper's calls depend only on values that $\mathcal{A}$ may have, so they are classical queries of the attacker, in any family. ∎

Real hosts also have clocks. Assume the attacker's view also contains the time of each event. The proof still works if each interval is computed from earlier events, disclosable values and the answers to the calls of DEV made so far in the session. For the hypertree signer, this requires code whose running time is independent of secrets. The one exception is the counter searches, whose lengths are public or contained in Sign's answer.

The proof above also yields Assumption AR in [the quantum analysis of the preimage-proof signature](preimage-proof-signature.md). This holds for a device conforming to the specification's call with that signer, a build conforming in that page's sense, and its rules A6 to A8. Rule A6 replaces R3. The signer's $\mathsf{ask}$, $\mathsf{cn}$, $\mathsf{kc}$, masks and trace are secret, while Gen and Sign are taken from the modular form. RR8 must additionally permit two things: the checks of A8, which pass when there are no faults, and the stop at the cap on tries. We interpret RR7(i), and the known place of a verdict, as referring to the run without that stop. $\mathcal{C}$ generates the events of that run and truncates it at the stop. The position of the stop is determined by the accepted nonces in the entire output of Sign and by the order in which the build tries them. That order is computed only from $\mathsf{rnd}$ and from values that appear in that output or are already known. That signer's calls lie in two further families, 11 and 12 (its rule A4). Computations on disclosable values must not use families 5 to 8 or 12, or the specification's $`H_{\mathrm{agg}}`$, and any calls they make in family 11 are counted in $l_V$.

### What remains open

Rules RR0 to RR8 and conformance are conditions on a program, as the specification's D0 to D6 are, and Theorem 2 covers a device only if its firmware meets one set or the other. It is open whether the specification's calls can be written for a device that pages so that they meet the first, and for such a device Assumption R remains a hypothesis of Theorem 2. Against a host that times the device, it also needs the condition on intervals above. The rule does not cover the calls that generate, import or wipe a seed. It protects spend authority only: what refusals reveal about a user's payments, and what a write to a trusted path that is cut short does to a backup, lie outside it. A sweep costs one hash call for each item that it passes, and more for long strings, so the cost of a session depends on how a build lays out its sweeps.

The figures of Sections 5 and 6 use nothing of this rule beyond Assumption R, at loads that include the calls counted in (a′). So a simpler rule that gave the assumption would inherit them. Apart from repeated calls, the count in (a′) can multiply a request's calls by the number of its screens, confirmations, verdicts and outputs. A device that pages may therefore reach a load with smaller requests than Section 6 names. For the 640-call set, load D leaves room for a factor of only $2^{6.4}$ in $l$, or $2^{8.6}$ in $l_V$, before a constant term reaches 1.
