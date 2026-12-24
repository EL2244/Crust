# One hash-based signature from a quorum of devices

A careful user keeps funds under $n$ devices, of which any $t$ can spend. [Tachyon](../../01-tachyon.md) authorizes spends with Schnorr signatures, which are linear, so a quorum can make one ordinary signature together, as in [Komlo and Goldberg](https://eprint.iacr.org/2020/852)'s FROST. Can a hash-based signature give [threshold custody](../../goals.md#r12) in the same way?

Each device could simply sign on its own. But we check signatures inside the *wallet proof*, the zero-knowledge proof of a spend, and $t$ signatures put $t$ verifiers in its circuit. Here $t$ devices make a single ordinary [walk signature](walk-signatures.md), and they never evaluate a hash under multiparty computation. For 2-of-3 they need no dealer. For other quorums, three or four devices deal the keys jointly and then erase them. We prove both constructions unforgeable against classical attackers in the random-oracle model, if at most one device is corrupt at setup, fewer than $t$ signers are ever corrupt, the devices have private, authentic channels between them, approvals stay within a budget, and no nonce is repeated.

The gain is small. A 2-of-3 signature takes 97 hash calls in the circuit where two separate ones take 150, which changes neither the time nor the size of our wallet proof unless it is nearly full, and it hides $t$. The price is an interactive setup that passes a 93 MB table through every device, a host that stores this table, and signers that must keep a record and count their approvals.

## Dealing out the layers

A walk signature lives in a layered graph. Start from a tree in which every node has four children, so that a path is a string of digits from 0 to 3. Now fold the tree, by merging the nodes of a layer that were reached by the same last $w$ digits. Each node has a secret, and a public *label* that hashes this secret with the labels of its children. The root's label is the public key. To sign, we hash the message with a randomizer $R$, read the digest as a path, and *open* the nodes on that path by revealing their secrets. A forger needs a digest whose path runs entirely through nodes that earlier signatures have opened.

Computing a label takes only the node's own secret and the public labels beneath it, so different layers can belong to different parties. Take three seeds, let seed $i\bmod 3$ generate the secrets of layer $i$, and give each of three devices a different pair of the seeds. Any two devices hold all three, and can sign. One device alone lacks every third layer.

With two thirds of the secrets, a corrupt device may seem to be most of the way to a forgery. But take a toy graph with six digits and $w=3$, and a device that lacks layers 0, 3 and 6. A signature on the path 012301 opens the root, node 012 of layer 3 and node 301 of layer 6. Between them these nodes name all six digits, so the device can sign no other path. After a second signature, on 233120, it can mix the halves and sign 012120 and 233301 as well. That makes four paths out of 4,096, where an outsider has two. Owning the layers in between does not let the device jump, because their labels still fix where each digit leads. (A device that lacks layers 2 and 5 instead gets the last digit for free, and one that lacks layers 1 and 4 the last two. That is a fixed factor however long the path.)

Our real graph has 95 digits and $w=6$. Its first two digits choose one of 16 separate copies, and only one digest in $2^{12}$ counts (Section A). After $2^{11}$ random paths have been opened, a fresh digest lets a corrupt device forge with probability at most $2^{-139}$. We call this bound the *cover term*, and say that it has 139 bits. For an outsider it would have 179.

The argument relies on two things, and most of the protocol is there to provide them.

**The labels must be honest.** A device cannot check the labels of the layers that it lacks, and a corrupt peer could splice in a subgraph of its own. So in a setup *ceremony* every device passes through the whole table of labels, computing the layers that it holds, and all attest that they saw the same table. Between them, the two honest devices have computed every label.

**No signer may choose the path.** A corrupt signer who could predict $R$ would search for harmless-looking payments whose paths open just the nodes that it needs. So $R$ comes from a *common coin*, a random value that the signers produce together. For 2-of-3, each signer's share of the coin is the value of a secret polynomial, and the third device deals the means to check it, once, in advance.

## What it costs

The devices are driven by an untrusted computer, the *host*, which stores the labels and makes the wallet proof. A *visit* is one connection of a device to the host, and an *approval* is the user's consent on the device. We count work in BLAKE3 compressions, and call a compression in a circuit a *hash call*. The table compares our 2-of-3 signature with two separate walk signatures, sized for about the same cover term. Each approval by either honest device can open a path, so 1,024 approvals per device make the $2^{11}$ paths above. The counts come from [a prototype of both constructions](../../code/signing/threshold-walk-signatures), and Section G gives the basis of each figure.

| 2-of-3, at 1,024 approvals per device | One joint signature | Two separate signatures |
| --- | --- | --- |
| Cover term, per key | 139 bits | 140 bits |
| Hash calls in the wallet proof | 97 | 150, and a few to select the keys |
| Visits per signature | 3 | 2 |
| Compressions per visit, on average | 4,100, 10,400 and 6,300 | 26,000 |
| Compressions per device at setup | 6.6 million | 5.8 million |
| Setup | interactive, with 93 MB of traffic per device | each device alone |
| A device keeps | a 288-byte record and a counter | its seed |
| The host keeps | 93 MB | 4 kB per device |

Saving 53 hash calls matters only when the wallet proof is nearly full. A proof with room for 1,983 calls, holding only the signatures, takes 0.14 s on one core either way, and the verifier's work and the on-chain bytes are the same. The joint signature's other gain is that it hides $t$, which separate signatures do only if every user pads to the largest quorum.

## Where it stops

**The signers keep state.** A [stateless signer](../../conventions.md#terms) holds only its seed. Ours hold a record that cannot be derived from a seed, and they must count their approvals, because every opened path helps the forger. For 2-of-3 the cover term is 156 bits at 512 approvals per device, 139 at 1,024, 117 at 2,048, and only 10 at $2^{15}$. The coin sets a limit too. The table's costs are for polynomials of degree 4,095. After 4,096 approvals a corrupt co-signer can predict our coin, and it forges with at most 32 more (Section F). Only the counter enforces this budget, so repeated rollbacks or clones can overrun it, and after $2^{20}$ signatures the host alone forges with about $2^{12}$ hashes. For $t$-of-$`n`$, rolling back or copying a device also repeats its nonces, which lets corrupt signers steer paths and forge. So neither construction meets the goal that [a device keeps no memory that matters](../../goals.md#r39). Separate walk signatures have a budget too, while FROST has none.

**Setup tolerates one corrupt device.** Two take the key, whatever $t$ is, and an abort does not reveal who caused it. FROST's two-round setup tolerates $t-1$ corrupt parties, and whoever receives a bad share knows who sent it. Our private channels carry every seed, so what passed over them must stay private for the life of the key. Our shares cannot be refreshed or revoked, and $t$-of-$`n`$ signers who lose the table must move their funds.

**Quorums must be small.** For $t$-of-$`n`$, each secret is split into $\binom{n}{t-1}$ parts. The signers' keys, the work at setup and our bound all grow with this number. At 1,024 approvals per device, in the better of our two layouts, the cover term times this number has 130 bits for 5-of-9 and 122 for 6-of-11. Setup then takes 126 and 450 million compressions per ceremony device (Section G).

**Labels have 128 bits.** That is half the width of the digests in [our security profile P1](../../conventions.md#security-bounds). For one 2-of-3 key at the budget in the table, which covers all restores and replacements together, the whole bound gives 126 bits (Section D). Over $2^{30}$ keys it falls to 108 bits, by a union bound that is heuristically loose (Section G.1). One second preimage at the root forges every message, and anyone who holds the public key can search for it until the funds are spent. Grover's algorithm would find it in about $2^{64}$ queries.

**The proof is classical.** Unlike the single signer's theorems, ours has no quantum form. Its proof reads the list of past queries, to open commitments and to see that a coin is fresh. Heuristically a quantum search halves the bits of the cover term too. That term falls below 128 bits after about 1,500 approvals per device, and after 2,048 we estimate that a corrupt device needs about $2^{60}$ quantum queries (Section G.1).

**The proof is for ideal hashes.** The wallet proof takes the signature as a witness, so signing must come before proving, and the circuit computes a fixed hash function. Carrying our theorem over to fixed functions is open (Section G).

## Related work

Our $t$-of-$`n`$ signing follows the PRAWNS scheme of [Boneh et al.](https://eprint.iacr.org/2026/2142) (Sections 3.4 and 5), who derive the secrets of a hash-based signature from a threshold PRF. Their Remark 4 suggests making the randomizer by a threshold VRF, or by commit and reveal, as our $t$-of-$`n`$ coin does. [Kelsey, Lang and Lucks](https://eprint.iacr.org/2022/241) distribute stateful schemes such as LMS and XMSS with the help of a trusted dealer. Their dealer splits each one-time key's randomizer, with a check value for each signer, and leaves a masked share of both with an untrusted helper (their Section 3.5). The masked polynomials that our host keeps for the 2-of-3 coin play the part of these check values for all sessions at once. The check on the shares of our 2-of-3 coin is the unconditionally secure signature of [Hanaoka, Shikata, Zheng and Imai](https://doi.org/10.1007/3-540-44448-3_11), which [Swanson and Stinson](https://eprint.iacr.org/2011/104) analyze in their Section 7.

Other routes use multiparty computation ([Cozzo and Smart](https://eprint.iacr.org/2019/1060); [Adomnicăi](https://eprint.iacr.org/2025/2290); [Muñoz, Agudo, López and Morales](https://eprint.iacr.org/2026/1804)), compress separate signatures into one proof ([Khaburzaniya, Chalkias, Lewi and Malvai](https://eprint.iacr.org/2021/1048)), or let the signature grow with the number of signers ([Carozza and Couteau](https://eprint.iacr.org/2024/1897)). [Kudinov and Nick](https://eprint.iacr.org/2025/2203) survey the hash-based options, and Section F relates our constructions to two impossibility results. With curves, [Gouvêa and Komlo](https://eprint.iacr.org/2024/436) extend FROST to rerandomized keys, and [Kondi, Orlandi and Roy](https://eprint.iacr.org/2023/216), [Feng et al.](https://eprint.iacr.org/2024/358), [Komlo and Goldberg](https://eprint.iacr.org/2024/466) and [Braun et al.](https://eprint.iacr.org/2026/1978) make joint nonces without state.

A walk signature opens entries of a stored table that a hash of the message selects, under a randomizer that stays hidden until the quorum has agreed. [Note 000008](../../../000008-threshold-mpc-in-the-head/README.md) defines selection signatures, which have this shape, and signs them with Potluck, the protocol of [note 000006](../../../000006-faest/README.md). Its theorem covers one opening of each table, which honest-majority multiparty computation prepares afresh for every signature. The nearer instance is in the selection class of [note 000010](../../../000010-single-framework/README.md): LMS and XMSS with a dealer, where each leaf signs once. The hidden randomizer is that of Kelsey, Lang and Lucks. Here one table, built without hashing under multiparty computation, serves the whole budget of signatures, which neither theorem covers.

## A. The single-signer scheme

The real scheme adds two things to the toy. The first $h$ digits of a path are never forgotten, so they select one of $4^h$ separate *instances*, which share the load of opened paths. And the signer *grinds* a counter until $g$ bits of the digest are zero, which makes each of a forger's attempts $2^g$ times as costly. Our main parameters here are $(L,h,w,g)=(96,2,6,12)$, where $L$ is the number of layers. A circuit is fixed by $L$ alone. The [single signer](walk-signatures.md)'s main parameters are $(96,4,4,12)$, so one circuit verifies both, and it does not show whether a quorum signed.

**Graph.** Fix $L\le 121$, $1\le h\le 12$, $1\le w\le 10$ and $g\le 16$, the ranges that the single signer's encoding allows, and put $\ell=L-1-h\ge\max(w,2)$, $M=4^h$ and $`[4]=\{0,1,2,3\}`$. For $d\in[4]^{L-1}$ and $0\le j\le L-1$, the node visited at layer $j$ is

```math
v_j(d)=\big(j;\ d_1,\ldots,d_{\min(j,h)};\ d_{\max(1,j-w+1)},\ldots,d_j\big).
```

The node $`v_{j+1}(d)`$ depends only on $v_j(d)$ and $`d_{j+1}`$, which gives $v_j(d)$ four distinct *children*. Layer 0 is the root, and "above" means nearer to it. Layers $0,\ldots,h-1$ hold *selector* nodes. For $0\le i\le\ell$, layer $h+i$ is *instance layer* $i$, and has $M4^{\min(i,w)}$ nodes. There are $N$ nodes in all, 5.8 million at the main parameters, and each node $v$ has its own 58-bit tweak $t_v$.

**Labels.** The node hash $F$ is one keyed BLAKE3 compression with a 128-bit output. It takes a tweak, a 64-bit key identifier $pid$, a 192-bit slot for a secret, and a *block* of four labels. Each instance node has a 168-bit secret $x_v$, and $x_v=0$ at selector nodes. From the last layer up, $B_v$ lists the labels of the children of $v$, with $B_v=0$ at layer $L-1$, and the label of $v$ is

```math
y_v=F(\alpha_v),\qquad\alpha_v=(t_v,pid,x_v,B_v).
```

We call an input of a hash function a *point*. The *table* is the list of all labels. The public key is $`ak=(y_{\mathrm{root}},pid,h,w,g,\text{type})`$, 256 bits in all, where the type fixes $L$ and what the key may authorize.

**Signatures.** The digest $G(R,c,ak,m)$ takes a 224-bit randomizer $R$, a 32-bit counter $c$ and the message $m$, which is the *sighash*, a hash of the transaction. A digest is *accepted* if $g$ fixed bits are zero, and $2(L-1)$ other bits are its digits $d$. The *path of $(R,m)$* is given by the digits at the least accepted counter. A signature consists of $R$, $c$ and the pairs $(x_v,B_v)$ along the path.

The verifier $`\mathrm{Vf}(ak,m,(R,c,(x_j,B_j)_j))`$ checks the type, checks that the digest is accepted, and sets $`y=y_{\mathrm{root}}`$. For $j=0,\ldots,L-1$ it checks $`F(t_{v_j(d)},pid,x_j,B_j)=y`$ and, unless this is the last layer, sets $`y=B_j[d_{j+1}]`$. That takes $L+1$ hash calls. The input of $F$ here is the *verifier's point at layer $j$*. Short of a second preimage, it is the honest one.

**Lemma 1 (path lemma).** Let the table be computed as above from any secrets, and let $\mathrm{Vf}$ accept under its key $ak$, with digits $d$. For every $j$, either the verifier's point at layer $j$ is $`\alpha_{v_j(d)}`$, or at some layer $j'\le j$ it is a point $\xi\ne\alpha_v$ with tweak $t_v$, identifier $pid$ and $F(\xi)=y_v$, where $`v=v_{j'}(d)`$.

*Proof.* Let $j'$ be the first layer at which the verifier's point differs from $`\alpha_{v_{j'}(d)}`$. If there is none, or $j'>j$, the first case holds. Otherwise the hash of this point is compared with $`y_{\mathrm{root}}`$ if $j'=0$, and else with slot $`d_{j'}`$ of the true block of $`v_{j'-1}(d)`$, which is $`y_{v_{j'}(d)}`$. ∎

A single signer derives all $x_v$ and $R$ from one seed. Our constructions change only where $x_v$, $pid$ and $R$ come from.

## B. Covering a subset of the layers

A corrupt device needs old paths to pass through its target's nodes only in the layers that it lacks. We bound the probability of this within one instance first. From one such layer to the next, the target can *stay* on the same old path, if the new digits happen to agree. Or it can *hop* to another old path, which must then agree with it on a whole window of $w$ digits.

Fix a target $u\in[4]^{\ell}$, and let $`I_j=\{\max(1,j-w+1),\ldots,j\}`$ be the window at layer $j$, so that $I_0$ is empty. A string $s\in[4]^{\ell}$ *covers* instance layer $j$ if it agrees with $u$ on $I_j$. For a set of layers $`J\subseteq\{0,\ldots,\ell\}`$, write $`J\setminus\{0\}=\{j_1<\ldots<j_{\kappa}\}`$, $j_0=0$ and $`g_k=\min(j_k-j_{k-1},w)`$. Let $\chi_k=1$ if $j_k>w$, and $\chi_k=0$ otherwise.

**Theorem 2 (cover bound).** For $r\ge 1$ independent uniform strings $s^1,\ldots,s^r$, the probability that every layer of $J$ is covered by some string is at most

```math
P(r,J)=r\prod_{k=1}^{\kappa}\Big(4^{-g_k}+\chi_k\,(1-4^{-g_k})(r-1)4^{-w}\Big).
```

*Proof.* Let the *zone* $`A_k=\{j_k-g_k+1,\ldots,j_k\}`$ be the new part of the window at $j_k$. It lies in $`(j_{k-1},j_k]`$, and $`A_k\subseteq I_{j_k}\subseteq I_{j_{k-1}}\cup A_k`$. Suppose that all layers of $J$ are covered. Let $i_0$ index a string that covers the largest $j_k\le w$, and so agrees with $u$ on all of $1,\ldots,j_k$, or any string if there is no such layer. For $k\ge 1$, if $`s^{i_{k-1}}`$ agrees with $u$ on $A_k$, we stay, and set $`i_k=i_{k-1}`$. Otherwise we hop to a string $i_k$ that covers $j_k$, and then $`i_k\ne i_{k-1}`$ and $j_k>w$.

So for some sequence $`\iota=(i_0,\ldots,i_{\kappa})`$ that changes only where $j_k>w$, the following event $`E_{\iota}`$ occurs. At a stay, $s^{i_k}$ agrees with $u$ on $A_k$. At a hop, $s^{i_k}$ agrees on the $w$ positions of $`I_{j_k}`$, and $`s^{i_{k-1}}`$ disagrees somewhere on $A_k$.

Fix $\iota$ and one string. The sequence may leave this string and return, so we must check that no digit is counted twice. The conditions on the string come in runs: a window where we enter by a hop (absent at the start), the zones where we stay, and a *failure zone* where we leave (absent at the end). Inside a run these sets are disjoint, since each $A_k$ lies after $`j_{k-1}`$. Now let a run end with the failure zone $A_k$, and let the next run enter at $k'>k$. If $`\min I_{j_{k'}}\le\min A_k`$, then $`A_k\subseteq I_{j_{k'}}`$, and $`E_{\iota}`$ is empty. Otherwise the window lies after $`j_{k-1}`$, while all agreement sets of earlier runs end by $`j_{k-1}`$.

So unless $`E_{\iota}`$ is empty, the string's agreement sets are disjoint. Its failure zones are disjoint from each other. Given all the agreements, a failure zone must disagree on one of at most $g_k$ remaining free positions, which has probability at most $1-4^{-g_k}$, independently over zones. The strings are independent, so

```math
\Pr[E_{\iota}]\le\prod_{\mathrm{stay}}4^{-g_k}\prod_{\mathrm{hop}}(1-4^{-g_k})4^{-w}.
```

Sum over the $r$ choices of $i_0$ and, at each $k$, over one stay and $\chi_k(r-1)$ hops. ∎

The proof works for any alphabet size in place of 4.

**Classes.** Fix a number $\psi$ of classes, one for each seed, with $1\le\psi\le\ell+1$. The constructions use 2 or 3. Instance layer $i$ and its nodes have *class* $i\bmod\psi$, and $J_Z$ is the set of layers of class $Z$. A string $d\in[4]^{L-1}$ is *$`Z`$-covered* by a list of strings if every class-$`Z`$ node on its path lies on the path of a listed string. For $q$ paths, the cover term $\bar{p}$ is defined by

```math
\bar{p}_Z=2^{-g}\sum_{r=1}^q\binom{q}{r}M^{-r}(1-1/M)^{q-r}\min\big(1,P(r,J_Z)\big),\qquad\bar{p}=\sum_{Z=0}^{\psi-1}\bar{p}_Z.
```

**Corollary 3 (all instances).** A fixed $d$ is $Z$-covered by at most $q$ independent uniform strings with probability at most $`2^g\bar{p}_Z`$.

*Proof.* Adding strings only helps, so take $q$ of them. A string meets $`v_{h+i}(d)`$ exactly if it shares the first $h$ digits of $d$, and its last $\ell$ digits cover layer $i$ for $`u=(d_{h+1},\ldots,d_{L-1})`$. The number $r$ of strings that share the first $h$ digits is binomial, their other digits are independent and uniform, and $r=0$ covers nothing, since $J_Z$ is not empty. Apply Theorem 2. ∎

To see the size of these bounds, take the main parameters and $q=2^{11}$, so that a typical instance has $r=128$ paths. Past the first window, every three layers divide the bound by about 22 for a device that lacks one class of three, and by about 49 for an outsider.

## C. Constructions

Both constructions begin with the same ceremony. Several of their rules look fussy, and Proposition 13 shows what goes wrong in our constructions without them.

**Functions.** $K(key,label,\ldots)$ is a hash with a 256-bit key, and $H(label,\ldots)$ is unkeyed. The argument $label$ separates their uses and fixes the type of the output. This is 256 bits by default, 168 bits for $\mathsf{node}$, 224 for $\mathsf{coin}$ and 64 for $\mathsf{pid}$. For $\mathsf{pt}$, for polynomial coefficients and for the scalar $\Delta$ below it is an element of the prime field $\mathbb{F}$ of size $\phi=2^{255}-19$. A field element is encoded as the integer below $\phi$, and a device rejects any other 256-bit string offered as one.

**Fixed data.** The firmware fixes one set $(L,h,w,g,\delta,q_0)$, of a type that authorizes only sighashes, and no call takes these values from the host. Here $\delta$ is the degree of the coin's polynomials and $q_0$ is a cap on approvals. The string $ctx$ names the construction, $t$, $n$, the layout of the ceremony, the signer roles and all other data on which an address depends. Every user approves it on their device, and a device that receives a header (step 4 below) refuses it unless it has this $ctx$ and the firmware's parameters. A *role* is a position in a key's ceremony or list of signers. A signer's role can pass to a new device.

**Channels.** A message *over the private channel* goes privately and authentically between two named roles of one key, and such messages are counted by sending role. All other messages go through the host.

**Counter.** At a $\mathrm{Confirm}$ call the user sees the quorum $S$ and the message $m$, and a successful call is an approval. A signer counts its approvals and refuses after $q_0$. A *life* of a role starts when a device stores a record for it, or is restored, cloned or rolled back, and the count may then restart. With at most $\lambda_0$ lives, a role approves at most $q_0\lambda_0$ times.

**Responses.** If no counter gives an accepted digest, a $\mathrm{Respond}$ call outputs nothing.

**Terms.** Each node secret is the XOR of $\theta=|\mathcal{E}|$ *terms*, one for each *term name* $E\in\mathcal{E}$. Construction 1 has a single name. In Construction 2 the names are all $(t-1)$-subsets of the signers $`\{1,\ldots,n\}`$.

### C.1 The ceremony

There are $n_0$ devices, and each pair $X,Y$ has a pair seed $`\sigma_{XY}`$. These supply the *class seeds* in one of two layouts.

- The *triangle* has $n_0=3$, $\psi=3$ and $`\sigma_Z=\sigma_{XY}`$, where $X,Y,Z$ are the devices $0,1,2$ in any order. So each class is named after the device that lacks it.
- The *square*, for Construction 2 only, has $n_0=4$, $\psi=2$, $`\sigma_0=\sigma_{01}`$ and $`\sigma_1=\sigma_{23}`$. A device now lacks every second layer, which improves the cover term.

In both, each class has two holders, and each device holds all classes but one, its *missing* class. The *tag* from $X$ to $Y$ on a message is $`K(\sigma_{XY},\mathsf{tag},X,Y,msg)`$. Each device $X$ runs these steps once and in order, and stops for good if a check fails.

1. *Seeds.* Send a fresh 256-bit share to each peer over the private channel. Set $`\sigma_{XY}=H(\mathsf{seed},\{X,Y\},\text{the two shares in role order})`$.
2. *Identifier.* Draw a fresh 256-bit $r_X$ and output the commitment $H(\mathsf{idc},X,r_X)$. After receiving a commitment for every peer, output $r_X$. On receiving their openings, check them and set $`pid=H(\mathsf{pid},r_0,\ldots,r_{n_0-1})`$.
3. *Barrier.* Output tags on $(\mathsf{ready},pid)$ to all peers. Continue only on valid tags from all peers on the same message.
4. *Table.* For each held class $W$, set the *term keys* $`k_{W,E}=K(\sigma_W,\mathsf{term},E)`$, and give each node $v$ of that class the secret $`x_v=\bigoplus_{E\in\mathcal{E}}K(k_{W,E},\mathsf{node},E,v)`$. Build a copy of the table from the last layer up: take the layers of the missing class from the host, and compute and output every other layer from this copy of the layer beneath. Build the list $\Theta$ of *key commitments* in the same way. Its entries are $H(\mathsf{cmt},W,\sigma_W)$ in Construction 1 and $`H(\mathsf{cmt},W,E,k_{W,E})`$ in Construction 2. Set $ak$, the table's hash $\Lambda=H(\mathsf{tab},ak,ctx,\Theta,\text{table})$, and the *header* $hd=(ak,ctx,\Theta,\Lambda)$.
5. *Attest.* Output $\Lambda$ and tags on $(\mathsf{table},\Lambda)$. *Accept* on valid tags from all peers on the same message.

The barrier makes sure that the honest devices have fixed their seeds and one identifier before any of them computes a label. Two devices with different missing classes can then build the table in alternation, and the others can run step 4 later in one pass. A device needs memory for only one layer of one instance, $16\cdot 4^w$ bytes, because the four nodes that differ in their oldest digit share four children, and can overwrite them.

### C.2 Construction 1: 2-of-3 without a dealer

The three devices of a triangle are the signers. After accepting, $X$ draws a *token key* $\eta$ and stores the *record* $(X,\sigma_Y,\sigma_Z,\eta,hd)$. A *token* is a receipt for an approval, which the device leaves with the host so that it need remember nothing about the session between visits. A *session* is a pair $(S,m)$, and for $`S=\{X,Y\}`$ it is hashed to the field element $z=H(\mathsf{pt},ak,S,m)$.

**The coin.** We want each session to have just one $R$, so that replaying it opens nothing new, and we want neither signer to know that $R$ before the other approves. So $X$'s *share* is the value $\rho_X=f(z)$ of a secret random polynomial of degree at most $\delta$. Someone who has seen up to $\delta$ values of $f$ knows nothing about its value anywhere else.

Now $Y$ must be able to check this share without being able to compute it. It holds a MAC key, made of a polynomial $b$ and a scalar $\Delta$, under which the MAC of $\rho$ at $z$ is $b(z)+\Delta\rho$. The third device $Z$ knows both $f$ and the MAC key, so it can publish the MACs for all sessions at once, as the polynomial $b+\Delta f$. That would give $f$ away to $Y$, so $Z$ adds a mask $e$, which $X$ removes at one point per session. Finally, a corrupt $Z$ could forge these MACs, so the share also carries a tag under the one seed that $Z$ lacks.

All these polynomials come from the seeds. For an ordered pair $(X,Y)$, the polynomials $`f_{XY}`$ and $`e_{XY}`$, of degree at most $\delta$, have coefficients $K(\sigma_Y,\mathsf{f},X,Y,i)$ and $K(\sigma_Y,\mathsf{e},X,Y,i)$. The polynomial $`b_{XY}`$ and the scalar $`\Delta_{XY}`$ come in the same way from $\sigma_X$. So $X$ knows $f$ and $e$, $Y$ knows $b$ and $\Delta$, and $Z$ knows all four.

**Calls.** Every call reads key data from the record only, and a call that takes $S$ checks that the device is in it.

- $\mathrm{Deal}$ at $Z$ outputs $`\Gamma_{XY}=b_{XY}+\Delta_{XY}f_{XY}+e_{XY}`$ and $`\Gamma_{YX}`$. The host stores them.
- $\mathrm{Confirm}(S,m)$ at $X$, once the user approves, outputs $`\rho_X=f_{XY}(z)`$, the mask $`e_{XY}(z)`$, the tag from $X$ to $Y$ on $(\mathsf{share},z,\rho_X)$, and the token $K(\eta,\mathsf{tok},z,\rho_X)$.
- $\mathrm{Respond}(S,m,\rho_Y,\text{token},\rho_X,\text{tag},\gamma)$ at $Y$ needs no approval. It checks the token on $(z,\rho_Y)$, the tag from $X$, and $`\gamma=b_{XY}(z)+\Delta_{XY}\rho_X`$. (An honest host sends $`\gamma=\Gamma_{XY}(z)-e_{XY}(z)`$.) It sets $R=K(\sigma_Z,\mathsf{coin},S,z,\text{both shares in role order})$. It outputs $R$, $c$ and the secrets of class $X$ on the path of $(R,m)$, and those of class $Z$ too if $`Y<X`$.
- $\mathrm{Layer}(i,\text{labels})$ needs no approval, and outputs layer $i$ of a held class, computed on the given labels. It serves to rebuild a lost table.
- $\mathrm{Replace}(Y)$ gives role $Y$ to a new device, the *newcomer*. An $X$ with a record, once the user approves the role and the newcomer's channel, sends $(\sigma_Z,hd)$ and whether $X$ is complete (defined below) over the private channel. The newcomer needs such messages from both $X$ and $Z$, with equal headers, and checks both seeds against $\Theta$. It then stores a record with a fresh $\eta$. The role's old holder is not revoked.

A signature takes three visits: $X$ approves, $Y$ approves and responds, and $X$ responds. The host adds the blocks $B_v$.

**Completion.** A device shows addresses only when it is *complete*. The devices first run three test sessions, one for each pair, on messages $H(\mathsf{test},r)$. The host draws a fresh 256-bit $r$ for each session, after it has stored the $\Gamma$, and both devices compute the message from it. So none is a sighash, short of a collision between two 256-bit hashes whose inputs the host chooses. Users approve these as tests, and they count as approvals. Once its $\mathrm{Respond}$ has passed with each peer, a device outputs tags on $(\mathsf{stored},\Lambda)$, and it is complete after valid such tags from both peers. A newcomer is complete if both senders are, or else after test sessions and tags as above.

### C.3 Construction 2: t-of-n from a distributed dealer that erases

With the class seeds as signing keys, 3-of-5 would need ten classes (Proposition 12). A coalition would then lack only every tenth layer, and the cover term at $2^{11}$ paths would fall from 139 bits to 47. So we keep two or three classes and split every secret instead. The ceremony devices are only a dealer, and the signers hold term keys. The key named $E$ goes to every signer outside $E$. Any $t$ signers then hold all terms of a secret, and any $t-1$ lack one. The coin is a commit-and-reveal of nonces.

**Enrollment.** After accepting, a ceremony device sends each signer $j$, over the private channel, $hd$ and its keys $`k_{W,E}`$ for all $E\not\ni j$. Signer $j$ enrolls once. It checks that the headers from the $n_0$ ceremony roles agree, and that it got a key matching $\Theta$ for every class $W$ and every $E\not\ni j$. It reads a copy of the table that its user agrees to keep, and checks it against $\Lambda$. It stores the header and keys as its record, with a fresh token key $\eta$, and acknowledges over the private channel. After an acknowledgment from each of the $n$ signer roles, a ceremony device sends a completion message to every signer over the private channel, and then erases everything, the keys of its private channels included. A signer is complete after a completion message from each of the $n_0$ ceremony roles.

**Calls.** A signer also keeps a nonce key $\nu$ and a counter $next$. $\mathrm{Reset}$ draws a fresh $\nu$ and sets $next=0$, and is run at installation and after every restore. Let $`S=\{j_1<\ldots<j_t\}`$, let $`\vec{a}=(a_1,\ldots,a_{t-1})`$ be 256-bit strings, meant to be the commitments of all signers but the last, and let $sid=H(\mathsf{sid},ak,S,m,\vec{a})$. A *session* is $(S,m,\vec{a},R_t)$. A call that takes $S$ checks that it is a $t$-subset of $`\{1,\ldots,n\}`$ that contains the device, and that $\vec{a}$ has $t-1$ entries.

- $\mathrm{Commit}(i)$ at $j$ needs no approval, and outputs $H(\mathsf{com},j,K(\nu,\mathsf{nonce},i))$.
- $\mathrm{Confirm}(S,m,\vec{a})$ at $j_t$ outputs $R_t=K(\eta,\mathsf{last},sid)$ and the token $K(\eta,\mathsf{tok},sid,R_t)$.
- $\mathrm{Confirm}(S,m,\vec{a},R_t,i)$ at $j_k$, for $`k<t`$, checks that $`next\le i<2^{64}-1`$, so that a 64-bit $next$ cannot wrap, and that $a_k$ is its own commitment number $i$. It sets $next=i+1$, and outputs $R_k=K(\nu,\mathsf{nonce},i)$ and the token on $(sid,R_t)$.
- $\mathrm{Respond}(S,m,\vec{a},R_1,\ldots,R_t,\text{token})$ at $j$ needs no approval. It checks the token, and that $a_k=H(\mathsf{com},j_k,R_k)$ for all $`k<t`$. It sets $R=H(\mathsf{coin},sid,R_1,\ldots,R_t)$. For each instance node $v$ on the path of $(R,m)$, of class $W$, it outputs the terms $`K(k_{W,E},\mathsf{node},E,v)`$ for those $E$ with $j=\min(S\setminus E)$. Their XOR suffices.
- $\mathrm{Replace}(j)$ at a signer $i\ne j$ with a record is approved as in Construction 1. It sends $hd$, the keys $`k_{W,E}`$ with $i,j\notin E$, and whether $i$ is complete over the private channel. The newcomer needs equal headers from $t$ signer roles other than $j$, and a key matching $\Theta$ for every $W$ and $E\not\ni j$. It then stores a record with a fresh $\eta$, sends no acknowledgment, and is complete if all $t$ senders are.
- $\mathrm{Export}$, once the user approves, outputs the record. It is the way out if the table is lost.

Commitments are collected on earlier visits. Then $j_t$ approves, the others approve in turn, the last of them responds at once, and the other $t-1$ signers are visited again to respond. That makes $2t-1$ visits, against $t$ for FROST after preprocessing.

## D. The security game

The adversary plays the host, runs many keys at once, and corrupts devices as it goes. We ask that it cannot forge, that honest signers agree on their key, and that none of them shows an address before they all have their records.

**Game $\mathrm{TForge}(U,V,Q,q_1)$.** $F$, $G$, $H$ and $K$ are independent random oracles, queried classically. The adversary starts at most $U$ ceremonies (*keys*), of either construction, and makes at most $V$ device calls, where each ceremony step, clone and restore is a call. It schedules the messages on private channels and supplies all other inputs. It loses once it, all devices and the final verification have together made more than $Q$ queries. We assume $U\le V\le Q\le 2^{128}$, $2\le t\le n$ and $t,\theta\le 2^{30}$.

The adversary may corrupt a role at any time. It then gets the state of every device that holds or held the role, and controls them. $\mathrm{Export}$ corrupts the role, and so does naming the adversary as its newcomer. In Construction 1 a key has three roles, with $t=2$ and $n=3$. In Construction 2 it has $n$ signer roles and $n_0$ ceremony roles. After erasure a ceremony role has no state and no channels, so it sends nothing more, even when corrupted. Fresh values are truly random and independent between roles, and a physical device with several roles is corrupted role by role. The adversary may also clone a complete honest signer, or restart its count of approvals. In Construction 2 a clone is a restore, which runs $\mathrm{Reset}$, and $next$ never decreases under one $\nu$. A copy that keeps $\nu$ is outside the game, and gives a forgery (Proposition 13).

A key is *valid* as long as at most one ceremony role was corrupted (before its erasure, in Construction 2), at most $t-1$ signer roles are corrupt, and every signer role has made at most $q_1$ approvals while honest. Other keys may be fully corrupt. The adversary wins on a valid key with $\tau$ corrupt signer roles if

- (a) it outputs $`(m^{*},sig^{*})`$ accepted by $\mathrm{Vf}$ under the $ak$ of an honest record, and fewer than $t-\tau$ honest roles approved a session with message $`m^{*}`$; or
- (b) two honest records differ in their headers; or
- (c) an honest device is complete while some honest signer role has no record or, in Construction 2, has never checked a copy equal to the table from which $ak$ was built.

Clause (a) is the notion that [Bellare, Tessaro and Zhu](https://eprint.iacr.org/2022/833) call TS-UF-1. Their stronger notions, such as TS-SUF-2, also require the approvals to belong to one session, and we do not prove those. The game treats backups of a record as ideal private storage. It does not model whether a user keeps the checked table, how the private channels are realized, or how an address is computed from $(ak,ctx)$. Single-signer keys share the space of identifiers, but are not targets here.

**Theorem 4 (unforgeability).** Let $\delta\ge q_1$ and $`\mu_U=\min(1+U^22^{-60},\,3+U^32^{-124})`$. For each key take $\bar{p}$ at $q=(n-t+1)q_1$ paths. With $\theta\bar{p}$ and $\theta$ maximized over keys, the probability of winning $\mathrm{TForge}(U,V,Q,q_1)$ is

```math
\mathrm{Adv}\le UQ\,\theta\bar{p}+Q\,\mu_U\big(2^{-128}+(\theta+1)2^{-167}\big)+Q^22^{-255}+VQ\,2^{-222}.
```

The first term is the search for a covered path. It takes $(n-t+1)q_1$ paths because each approval by a signer outside a coalition of $t-1$ can open one. The second is for second preimages of labels and guesses at node secrets, where $\mu_U$ allows for keys that share an identifier. The third is for collisions, and the last for all other lucky guesses. For one 2-of-3 key at the main parameters, with $q_1=2^{10}$ and up to $2^{64}$ device calls, the bound [reaches 1/2](../../code/signing/threshold-walk-signatures/estimates.out) at $2^{126.3}$ queries, where the second and third terms are about 0.3 and 0.2.

With at most $\lambda_0$ lives per role, the counter enforces $q_1=q_0\lambda_0$. In Construction 2 this covers only lives that begin with $\mathrm{Reset}$, or that leave $(\nu,next)$ as they are on the one device that holds them. A cap of $q_0=1{,}024$ gives the figure above for one life, with no restore and no replacement. For two lives the cover term has 117 bits and the bound reaches 1/2 at $2^{116}$ queries. For three the figures are 103 bits and $2^{102}$, all rounded down. Without a counter the theorem still holds for the actual number of approvals, but no honest party knows that number.

**Transactions.** The game counts approvals of a sighash, while users approve transactions and tests. Suppose that the sighash is one more 256-bit use of $H$, which the devices and the final verification compute from the transaction. Then Theorem 4 holds with the same bound when clause (a) counts approvals of the transaction whose sighash is $`m^{*}`$. Indeed, the event Coll of Section E.1 covers two transactions with one sighash, and we let it also cover a sighash that equals a test message. There are still at most $Q^2/2$ pairs, each equal with probability at most $1/\phi$.

**Randomness from a seed.** A role may derive its shares, $r_X$ and $\eta$ by $K$, under new labels, from a random 256-bit seed that serves no other role and no other ceremony, aborted ones included. That seed is one more parent in Section E.1, and the last term of Theorem 4 has room for it. A 128-bit seed would add $Q2^{-128}$ for each role. In Construction 2 a ceremony role must erase its seed too, and $\nu$ must not come from a seed that a restore brings back.

## E. Proof of Theorem 4

We bound eleven bad events, and show that the adversary cannot win without one of them. Section E.1 disposes of lucky guesses and collisions. Section E.2 shows that the honest devices then agree on one true table, and that a forger must use its true secrets and cannot guess them. Section E.3 shows that a session opens at most one path, and that this path is random. All that is left to the forger, in Section E.4, is to find a covered digest.

The events are taken in the order Guess, Coll, Void, Forge, Stale, Second, Hit, Mac, Pre, Early, Cover, and each is bounded jointly with the absence of the earlier ones. Events for a key count only while it is valid. Oracles are sampled lazily. A *silent* evaluation is one made by the analysis, which changes nobody's view and is not counted in $Q$.

### E.1 Hidden values

Since corruption is adaptive, we follow each secret separately until the moment when the adversary is entitled to it. In this section a *secret* $\omega$ is one of the values below. It is *exposed* from the stated time, or once the *parent* from which it is derived is exposed.

| Secret | Parent | Exposed |
| --- | --- | --- |
| The lower role's share of $`\sigma_{XY}`$ | none | when $X$ or $Y$ is corrupted (before erasure, in Construction 2) |
| $`\sigma_{XY}`$ | that share | at the same time |
| $`k_{W,E}`$ | $\sigma_W$ | once it has been sent to a signer role and that role is corrupt (Construction 2) |
| A term $`K(k_{W,E},\mathsf{node},E,v)`$ | $`k_{W,E}`$ | when it, or an XOR that contains it, is output |
| $r_X$, $\eta$, $\nu$ | none | when it is output or the role is corrupted |
| A nonce | $\nu$ | when it is output or the role is corrupted |

A *use* of $\omega$ is a query that an honest holder makes with $\omega$, taken from its memory or received over the private channel from an honest holder. For a term, the uses are the $F$-queries that an honest holder makes with $x_v$. Every other query, by anyone and at any time, is *foreign* to $\omega$. Before exposure, the protocol reads $\omega$ only in uses and in private messages to honest holders.

The *ideal run* for $\omega$ answers uses by a private random function of the rest of the input, which for a term is the input without $x_v$. It stops at exposure, or at a query at the point that defines $\omega$ that is foreign to the parent. An honest holder's own derivation of $\omega$ only feeds uses and private messages. So the run never reads $\omega$, which is uniform and independent of it. And it equals the real run until a foreign query contains $\omega$, or for a term $x_v$, where a use would.

**Guess** occurs if, before a 256-bit secret is exposed, a foreign query contains it as the key of $K$, or in its slot of a $\mathsf{seed}$, $\mathsf{idc}$, $\mathsf{pid}$, $\mathsf{cmt}$ or $\mathsf{com}$ input, or, for a nonce, in any of the $t$ slots of a $\mathsf{coin}$ input. A query at the defining point that is foreign to the parent is a Guess for the parent, so it suffices to bound each secret in its ideal run. That gives $Q2^{-256}$, or $tQ2^{-256}$ for a nonce. A key has at most $16+3\theta$ such secrets from its ceremony, and a call creates at most the two secrets $\eta$ and $\nu$, or one nonce. The total is at most $(16+3\theta+t)VQ2^{-256}$.

**Coll** occurs if two queried points of $H$ collide, and they have the same $label$, with a 256-bit or field output. Its probability is at most $`Q^2/(2\phi)<Q^22^{-255}`$.

**Void** occurs if, when an honest device outputs $r_X$ or approves in Construction 2, one of the commitments in force has no queried preimage for its role, and a later query supplies one. There are at most $t+1$ targets per call, so its probability is at most $(t+1)VQ2^{-256}$.

**Forge** occurs if an honest device accepts a tag or token under an unexposed key, although no holder of the sending role (for a token, no holder of $\eta$) has output it on that message. Let the devices reject all such inputs. This run equals the real one until Forge, and without Guess it has not read the value in question. A call checks at most three values, so the probability is at most $3V2^{-256}$.

**Stale** occurs if a value $R_t$, when an honest last signer first computes it, equals the last slot of an earlier $\mathsf{coin}$ query. Without Guess that value is fresh, so the probability is at most $VQ2^{-256}$.

### E.2 The barrier and the true table

The host can feed false labels to the honest devices, so we first define the table that they ought to build.

The *barrier time* of a key is the first time that an honest device passes step 3. Without Forge, every ceremony device that is honest then (all but at most one) has sent its ready tag. So these devices have fixed their seeds and the same $pid$, and none has begun step 4. The *true* seed $\sigma_W$ is the value of an honest holder, and two honest holders agree. The true seeds and $pid$ define the true keys, secrets, points $\alpha_v$, labels $y_v$, polynomials, $\Theta$ and $ak$.

A class is *closed* if its seed is unexposed at the barrier time. The corrupt device's missing class is closed, and if no device is corrupt then all classes are. A node is *protected* if its layer is at or above the last layer of a closed class. A corrupt device can compute the labels beneath that layer before the barrier, so we will not rely on them.

**Shared identifiers.** A query of $F$ names a tweak and an identifier, so it aims at one node in every key with that identifier. We must show that the adversary cannot make many keys share one.

Draw a list of $4U$ uniform 64-bit values in advance. When an honest $X$ outputs $r_X$ and all commitments have queried preimages, these preimages form a $\mathsf{pid}$ input, which we call the *identifier point* of $X$. If this point is unevaluated, give it the next value of the list. A key is *regular* if, at its barrier time,

- it has had no Forge;
- $n_0-1$ honest devices have computed $pid$ at their identifier points, and these points have values from the list; and
- none of their $n_0-1$ pairs (point, own slot) was used by an earlier regular key.

Without Guess, Coll, Void and Forge, every key that reaches the barrier is regular. Indeed, the openings equal the queried preimages, and a query at the point before $r_X$ is output is a Guess. A repeated pair means equal $r_X$ in two keys, which makes one of the commitment queries a Guess.

For each node $v$ of a regular key, let $n_v$ count the $F$-queries with tweak $t_v$ and that key's identifier.

**Lemma 5 (queries per node).** Summed over all regular keys, $\mathbb{E}\big[\sum_vn_v\big]\le Q\mu_U$.

*Proof.* A query is counted at most once for each regular key with its identifier. Let $\mu$ such keys share a value, and let $\lambda$ entries of the list equal it. A point has $n_0$ slots, and a key uses $n_0-1$ distinct pairs at points with its own number of slots, so $\mu\le\lfloor 3\lambda/2\rfloor$. This is at most $1+\lambda(\lambda-1)$, and at most $3+\binom{\lambda}{3}$. (Check $\lambda\le 3$, after which it grows by at most 2 per step and both bounds by at least 3.) On average, the list has fewer than $(4U)^22^{-64}$ ordered colliding pairs and fewer than $`(4U)^32^{-128}/6<U^32^{-124}`$ colliding triples. ∎

**Second** occurs if, for a protected node $v$ of a regular key, $\alpha_v$ was queried before the barrier time, or some queried $\xi\ne\alpha_v$ with tweak $t_v$ and identifier $pid$ has $F(\xi)=y_v$.

**Lemma 6 (second preimages).** $`\Pr[\mathrm{Second}]\le(2^{-128}+2^{-168})\,\mathbb{E}[\sum_vn_v]`$.

*Proof.* Fix a key, and condition on the full history at its barrier time. Evaluate silently all true term keys, all secrets of classes that are not closed, and all unprotected labels. No honest device has used or sent a term key yet. So without Guess, the points that define the terms of closed classes are distinct and unqueried, and these $x_v$ are independent and uniform.

Draw a uniform candidate label $`y'_v`$ for every protected node, and define points $`\alpha'_v`$ from these labels. A node of a closed class has a uniform 168-bit secret in its point. Any other protected node lies above the last closed layer, so its block consists of four independent candidates. Hence an earlier query with tweak $t_v$ equals $`\alpha'_v`$ with probability at most $2^{-168}$, and its value equals $`y'_v`$ with probability $2^{-128}$.

Now evaluate the true table silently from below, using $`y'_v`$ whenever the point is new, which is correct lazy sampling. If no $`\alpha'_v`$ is old, then $`y_v=y'_v`$ throughout. Each later query at a new point gets a fresh value, which equals $y_v$ with probability $2^{-128}$. Sum the conditional probabilities over queries and keys. ∎

**Lemma 7 (records are true).** Without the events up to Forge, a ceremony device that accepts while honest has built the true table and $\Theta$. Every honest record holds true seeds or keys, and the same header, with the true $ak$ and $\Theta$. The adversary does not win by clause (b) or (c).

*Proof.* Let $X$ accept. Some holder $Y$ of its missing class is honest or has erased honestly. Its tag is authentic, so $Y$ computed the same $\Lambda$, and hence the same table and header. Every layer and every entry of $\Theta$ was computed by $X$ or $Y$ from true secrets. So $\Theta$ is true, and so is the table, by induction from below. Two honest devices that accept have the same $\Lambda$, since each attests once and checks the other's tag.

A signer at enrollment hears from all $n_0$ ceremony roles. Each sent its message before erasure, so at most one was corrupt. A newcomer hears from $t$ signer roles. In both cases some sender was honest, and the header is true, by induction over replacements. The true point of each entry of $\Theta$ was queried by $X$ or $Y$, so a false seed or key that matches it is Coll. So is a false table that matches $\Lambda$.

For (c) in Construction 1, a $\mathsf{stored}$ tag from an honest role is authentic, and a newcomer has heard from both other roles. In Construction 2, all ceremony roles but one send completion only after every signer role has acknowledged, and a complete newcomer has heard from an honest complete signer. ∎

Call **False** the event that an honest role stores a false seed or key. By Lemma 7 it adds nothing to the earlier events, so we may stop a run there for free.

**Hit** occurs if a query that is foreign to an unexposed term of a node $v$ of a regular key has the form $F(t_v,pid,x_v,\cdot)$.

**Lemma 8 (guessing a secret).** $`\Pr[\mathrm{Hit}]\le\theta 2^{-167}\,\mathbb{E}[\sum_vn_v]`$.

*Proof.* Fix a term $\omega$ and take its ideal run, stopped also at Forge and Coll, so that all uses come after the barrier time and carry $pid$. List the foreign queries with $(t_v,pid)$ in order, and let $\pi_i$ be the probability that the list reaches length $i$. Since $x_v$ is the XOR of $\omega$ and other terms, each entry hits with probability at most $2^{-168}$ given the ideal run. So some entry hits with probability at most $2^{-168}\sum_i\pi_i$.

The $\pi_i$ belong to the ideal run, while $n_v$ counts real queries. If the first $i-1$ entries miss, the real run makes the next one too, so $\Pr[n_v\ge i]\ge\pi_i(1-Q2^{-168})\ge\pi_i/2$. Hence $`\sum_i\pi_i\le 2\,\mathbb{E}[n_v]`$. A node has $\theta$ terms. ∎

An honest device may compute labels on false blocks, in step 4 or in $\mathrm{Layer}$. These queries are uses in Lemma 8 and are counted in Lemma 6, so they need no separate treatment.

### E.3 The common coin

In Construction 1 a corrupt signer might pass off a wrong share, or predict the honest one.

**Mac** occurs if an honest $Y$'s check of $\gamma$ passes with $`\rho_X\ne f_{XY}(z)`$, while $\sigma_X$ is unexposed.

**Pre** occurs if a query $`K(\cdot,\mathsf{coin},\{X,Y\},z,\ldots)`$ has $`f_{XY}(z)`$ in the slot of $X$, while $\sigma_Y$ is unexposed and role $X$ has not approved at $z$.

**Lemma 9 (shares).** $\Pr[\mathrm{Mac}]\le V/\phi$ and $\Pr[\mathrm{Pre}]\le 2UQ/\phi$.

*Proof.* Fix a pair and drop its indices. Stop at exposure or Guess of the seed in question, at Forge and at False. No polynomial is read before the barrier time, when the true seeds are fixed.

For Mac, the pair $(b,\Delta)$ is uniform and independent of $f$ and $e$. So is $(\beta,\Delta)$, where $\beta=b+\Delta f$. Every $\mathrm{Deal}$ outputs $\beta+e$, and a check with $\rho=f(z)$ only tests whether $\gamma=\beta(z)$. A check with $\rho\ne f(z)$ passes exactly if $\Delta=(\gamma-\beta(z))/(\rho-f(z))$. Take the one run that rejects all such checks, for every pair whose $\sigma_X$ is unexposed. It never reads their scalars $\Delta$, and equals the real run until Mac. Each call names one pair, and succeeds with probability at most $1/\phi$.

For Pre, sample $f$ and $\Gamma$ uniformly at the start, and set $e=\Gamma-b-\Delta f$. This is the right distribution, since $(b,\Delta)$ is independent of $(f,e)$. The run reads $f$ only through the output values $f(z_i)$, because $e(z_i)=\Gamma(z_i)-b(z_i)-\Delta f(z_i)$. Role $X$ is honest and outputs these only in $\mathrm{Confirm}$, so there are at most $q_1\le\delta$ of them. Fix all other randomness. A history is then consistent with exactly those $f$ that take the recorded values. The polynomials are in bijection with their values at any $\delta+1$ distinct arguments, so $f(z)$ is uniform at a new $z$. A query names one $S$, and hence two polynomials per key. ∎

Each honest approval now fixes the one hash input from which its $R$ can come, the *coin point* $\zeta$. In Construction 1 this is $`(\sigma_Z,\mathsf{coin},S,z,f_{XY}(z),f_{YX}(z))`$, with true values in role order. In Construction 2 it is $(\mathsf{coin},sid,R_1,\ldots,R_t)$, where $R_k$ for $`k<t`$ is the first queried preimage of $a_k$. If one of these is missing, $\zeta$ is undefined.

Fix a key and a set $E$ of $t-1$ signer roles, which will be the forger's coalition, and follow the game while all roles outside $E$ are honest. A session is *$`E`$-activated* at its first approval by a role outside $E$, and takes $\zeta$ from that call. At most $q=(n-t+1)q_1$ sessions are $E$-activated.

**Lemma 10 (coin).** Without the events up to Pre, the following hold.

- (i) At an $E$-activation, a defined $\zeta$ has not been queried, and differs from the coin points of the key's other sessions.
- (ii) Every response of a role outside $E$ belongs to a session that this role approved, with the same $S$ and $m$. That session's $\zeta$ is defined, and the response uses the value at $\zeta$ as $R$.

*Proof.* In Construction 1, let $`E=\{Z\}`$, so that $\sigma_Z$ is unexposed, and let $X$ be the role that acts. Without Coll, $z$ determines $(S,m)$ among device calls. For (ii), the token shows that role $X$ approved at $z$ and that its share is true. If its peer is $Z$, the check uses $`b_{ZX}`$ and $`\Delta_{ZX}`$, which come from $\sigma_Z$. So without Mac, $\rho_Z$ is the true field element, and its encoding is unique. If the peer is $Y$, the tag is under $\sigma_Z$, and $Y$ tags only the true share.

For (i), if the peer is $Z$, then $`f_{XZ}`$ comes from $\sigma_Z$, and an earlier query at $\zeta$ is Pre. If the peer is $Y$, the key in $\zeta$ is $\sigma_Z$, so an earlier query is a use. Such a use occurs only in a response of $X$ or $Y$ after an approval at $z$, and there was none.

In Construction 2, for (ii), the token fixes $(sid,R_t)$, and hence the session. If $\zeta$ was undefined, no response passes without Void. Otherwise the checks fix the other $R_k$, without Coll. For (i), distinct sessions differ in $(sid,R_t)$. If $j_k$ with $`k<t`$ activates the session, its nonce was unexposed, because $i\ge next$ and $next$ never decreases under one $\nu$. So an earlier query at $\zeta$ is a Guess. If $j_t$ activates it, $R_t$ is computed for the first time, and an earlier query is Stale. ∎

**Early** occurs if, at an honest approval whose $\zeta$ is defined and unqueried, the value at $\zeta$ equals the first argument of an earlier $G$-query, or the value at a different coin point of an earlier call. The value at $\zeta$ is uniform, and independent of the history and of all other points. So the probability is at most $V(Q+V)2^{-224}\le VQ2^{-223}$. This event does not depend on $E$.

### E.4 Cover and conclusion

Suppose that no event up to Early occurs, and that the adversary wins by clause (a), with digits $d$. The key is regular, and by Lemma 7 the public key is the true $ak$.

First we find terms that the forger lacks. The corrupt roles and the honest roles that approved $`m^{*}`$ number at most $t-1$, so some $(t-1)$-set $E$ contains them. In Construction 1, let $Z$ be its element. In Construction 2, let $Z$ be the missing class of the ceremony role corrupted before erasure, or 0 if there is none. The *chosen term* of a node of class $Z$ is its only term in Construction 1, and its term named $E$ in Construction 2. We bound the probability of a win for each key and pair $(E,Z)$. Each class $Z$ occurs in $\theta$ pairs.

Fix the key and the pair. We sample $G$ so that the opened paths are visibly independent of the forger's digests. Draw in advance arrays $T_1,\ldots,T_q$ of $2^{32}$ uniform digests each, and a list of uniform digests $D_1,\ldots,D_Q$. At the $s$-th $E$-activation, evaluate $R$ at $\zeta$ silently. If no point of $G$ with first argument $R$ is set, put $G(R,c,ak,m)=T_s[c]$ for all $c$ up to the first accepted entry. By Lemma 10(i), and without Early, this happens whenever $\zeta$ is defined. Answer the $i$-th other new point of $G$ by $D_i$.

Let $P_s$ be the digits of the first accepted entry of $T_s$, or a fresh string if there is none. The $P_s$ are uniform, and independent of each other and of the list. **Cover** occurs if some $D_i$ is accepted and $Z$-covered by $P_1,\ldots,P_q$. By Corollary 3, its probability is at most $`Q\bar{p}_Z`$.

The seed $\sigma_Z$ and the key of the chosen terms are never exposed, so class $Z$ is closed. Only roles outside $E$ output the chosen terms, and by Lemma 10(ii) they do so only on the paths $P_s$. None of these roles approved $`m^{*}`$, so no point set from an array has message $`m^{*}`$, and the forged digest is an accepted $D_i$. Without Cover, some node $v_j(d)$ of class $Z$ therefore has an unexposed term. The nodes of all layers up to $j$ are protected. So by Lemma 1, either Second occurs, or the verifier queries $`\alpha_{v_j(d)}`$, which is Hit. We excluded both, so Cover occurred.

The sum of Cover over keys and pairs is the first term of Theorem 4. Second and Hit give the second term, by Lemma 5, and Coll gives the third. Guess, Void, Forge, Stale, Mac and Pre sum to at most $(29+3\theta+2t)VQ2^{-256}\le VQ2^{-223}$, and with Early this is the last term. ∎

## F. Liveness, and why the protocol has this shape

### F.1 Liveness

A malicious host can always refuse to work, so we can promise progress only with an honest one.

**Proposition 11 (liveness).** Assume an honest host, private channels that deliver, users who approve, true records and counts below the cap.

- Any $t$ honest signers with the true table, and with true $`\Gamma_{XY}`$ and $`\Gamma_{YX}`$ in Construction 1, produce an accepted signature unless grinding finds no accepted digest, which has probability at most $e^{-2^{16}}$. They can also install a newcomer for any other role.
- In Construction 1, two honest devices can rebuild the table, and a newcomer in the third role deals their $\Gamma$ again. A test session whose $z$ had not been queried when the $\Gamma$ were stored passes with a false $\Gamma$ of degree at most $\delta$ with probability at most $\delta/\phi$.
- In Construction 2, $t$ exports determine the table.

*Proof.* Since $\Gamma-e=b+\Delta f$, the checks pass, and all signers compute one $R$. Exactly one signer outputs each term, because Construction 1 assigns all three classes, and in Construction 2 the set $S\setminus E$ is not empty. For the same reason a quorum holds every seed or key, which gives the newcomer's keys, and the table from below. The difference between a false $\Gamma$ and the true one has at most $\delta$ roots, and $z$ is uniform. ∎

Recovery has its limits. A malicious host and a corrupt third device can pass the test sessions together, and then withhold $\Gamma$. The honest pair then needs a fourth device as a newcomer, which deals again in $3(\delta+1)$ compressions. A corrupt device can also leave one honest device complete and the other not, which is why $\mathrm{Replace}$ asks only for records.

In Construction 2 no signer can compute a label. If all checked copies of the table are lost, the signers must export their records, which ends the key's validity, and move the funds. The funds must also move after a device is stolen, since replacing it restores only liveness.

### F.2 Why seeds alone stop at small quorums

Construction 1 signs with the class seeds themselves. To do that for $t$-of-$`n`$, every quorum must hold all the seeds, and every coalition of $t-1$ must lack one. To tolerate that coalition at setup, we also want an honest holder of every seed, to check its layers.

**Proposition 12 (seeds as signing keys).** Let $2\le t\le n$, and give each class seed a set of holders among $n$ signers. Suppose that every $t$-set of signers meets every holder set, and that every $(t-1)$-set misses one. Then there are at least $\binom{n}{t-1}$ classes. If also every seed has a holder outside every $(t-1)$-set, then $n\ge 2t-1$.

*Proof.* Let a $(t-1)$-set $C$ miss the holder set $A$. For $j\notin C$, the set $`C\cup\{j\}`$ meets $A$, so $j\in A$. Hence $A$ is the complement of $C$. These complements are distinct, and have $n-t+1$ elements, which for the second claim must exceed $t-1$. ∎

[Boneh et al.](https://eprint.iacr.org/2026/2142) state the first bound in their Section 5, for threshold PRFs of a kind that goes back to [Micali and Sidney](https://doi.org/10.1007/3-540-44750-4_15). The second matches the honest majority, $2t-1$ signers against $t-1$ corrupt ones, that [Komlo and Goldberg](https://eprint.iacr.org/2024/466) assume for their stateless Schnorr scheme, Arctic.

Construction 2 frees the number of classes from $t$ and $n$, at the price of trusting its distributed dealer. Two devices with different missing classes hold all class seeds, in the triangle and in the square. So if the ceremony devices are also signers and $t\ge 3$, a coalition of $t-1$ that is corrupt from the start can take the key.

The square suggests how to tolerate $a$ corrupt devices at setup: give each of $a+1$ class seeds to its own group of $a+1$ devices, and check at the barrier that each group agrees on its seed. Then every group has an honest member, and some group is wholly honest. We prove only the case $a=1$.

### F.3 Rules that cannot be dropped

Each item below removes one rule from our constructions, and attacks the result with the help of the host. Item 6 concerns Construction 2, and the others Construction 1.

**Proposition 13 (rules that cannot be dropped).** With ideal hashes, each of changes 1 to 6 gives a forgery, and change 7 doubles the number $q$ of opened paths.

1. *Attesting only the root.* Corrupt device 2 builds a subgraph of its own, and gives its labels to device 1 as instance layer 1. It gives the resulting labels of instance layer 0 to device 0. All roots agree, and no secret of class 2 is left in the graph.
2. *Tags without a direction.* The host returns device 0's own tags to it in steps 3 and 5, and makes up instance layer 0. Device 0 stores a record for a key under which the host can sign alone. If device 1 is corrupt, device 0 also shows an address. The host brings device 2 to a record in the same way, and gets $`\Gamma_{10}`$ for the test with device 1. For the test with device 2 it returns device 0's own share and tag, with $\gamma$ computed from $\sigma_2$.
3. *No tag on shares.* Name the honest pair so that $`Y<X`$. Corrupt $Z$ knows $b$ and $\Delta$, so it can replay one token of $Y$ with any $\rho_X$. That opens unlimited paths, including their secrets of class $Z$.
4. *No check of the seeds at replacement.* Corrupt $X$ gives the new $Z$ a false $\sigma_Y$, from which $Z$ derives $f'$ and $e'$ and deals $\Gamma'$. Then $\Gamma-\Gamma'=\Delta(f-f')+e-e'$ yields $\Delta$, and $X$ replays a token of $Y$ to open unlimited paths.
5. *No cap on approvals, or $\delta$ chosen by the host.* After $X$ has approved $\delta+1$ messages for one pair, corrupt $Y$ interpolates $`f_{XY}`$, and can then predict paths. It picks a target path, and steers one harmless message through each node that it lacks, with one more approval each. At the main parameters there are at most 32 such nodes, and $4^{h+w}2^g=2^{28}$ digests find a message for each.
6. *Rolling back or copying $(\nu,next)$.* A reused nonce is already known. So $t-1$ corrupt signers, among them the last, can search over $R_t$ and steer one path for each reuse. They lack a term in every layer, so they need one reuse for each of the 94 instance nodes of a path, at the same cost per node.
7. *Accepting $\rho_X+\phi$, and hashing it as received.* Corrupt $X$ tags this second encoding of its share. The check of $\gamma$ passes unchanged, and one token of $Y$ opens two paths.

*Proof.* In items 1 and 2 the adversary made every label beneath the top instance layer from secrets of its own, and knows or chose the secrets of that layer. In items 3 and 4 each new $\rho_X$ gives a fresh $R$, so the replays open every node of the missing class in time. In items 5 and 6 the adversary computes $R$ before the honest signer approves, and a uniform path meets a given node with probability at least $4^{-h-w}$. In all six it ends with a valid secret and block for every node of an accepted path for its message. In item 7, the two encodings are distinct inputs of $K$. ∎

[The prototype's tests](../../code/shared/blake3-proof/walk/tests/threshold.rs) run each item at a toy size, to a verified forgery or a second path, and check that the same attack fails with the rule in place.

### F.4 Why the signers need state

A stateless signer would hold only its seed, be safe when cloned, restored or rolled back, and keep full security after $2^{64}$ signatures. The record is the mildest obstacle. It depends on other devices' shares, so it cannot be derived from a seed, but the host can keep it encrypted and authenticated under one.

The count is harder. In Construction 1 a rollback only restarts the count, so it costs some of the budget and not the key, as long as the approvals over all lives stay within $\delta$. That is what the polynomial coin gains over the committed nonces of Construction 2, where one rollback past enough used nonces gives item 6 above. Past that point, a signer that approves automatically falls to item 5. At degree 4,095, its corrupt co-signer succeeds with 4,128 approvals, none of which reaches the chain, and $2^{33}$ digests. With $q_0=1{,}024$, three lives stay within the degree and five suffice for the attack.

Even with no corrupt device, the graph wears out. After $2^{20}$ signatures at the main parameters, each node is unopened with probability at most $`(1-2^{-16})^{2^{20}}<2^{-23}`$. Only the grinding is left, so whoever saw those signatures forges with about $2^{12}$ digests. The host sees them all, though the chain shows none. A wallet that reaches its budget must therefore run a new ceremony and move its funds to new addresses, while the old addresses can still receive. The costs in Section G leave this step out.

Separate walk signers hold only a seed, but with the parameters of Section G.2 their graphs are just as worn after $2^{20}$ signatures, and no device counts them. A FROST signer has no budget, but keeps a share and nonces. A quorum that wants stateless signers can use $t$ separate [ladder hypertree signatures](ladder-hypertree-signatures.md), at 640 hash calls each, against 97 in all here. Dealing out the layers does not seem to carry over to a hypertree. A tree built during a session has layers that only one of the devices present can check, which is the situation of item 1.

### F.5 Two impossibility results

Our devices use their hashes only as black boxes, and two results limit what can be distributed in that way.

[Doerner, Kondi and Rosenbloom](https://eprint.iacr.org/2023/1381) consider parties who jointly compute a proof from whose oracle queries the witness can be extracted. They show that no black-box protocol protects the witness from a coalition of all but one of the parties, unless the verifier's queries grow linearly with their number. [Carozza and Couteau](https://eprint.iacr.org/2024/1897) build threshold signatures that accept this growth. We distribute no prover, since the host makes the wallet proof alone.

[Kondi and Kumar](https://eprint.iacr.org/2026/2194) carry the argument over to key generation for hash-based signatures. Some party has to make each hash query, and that party learns its input. Their Theorem 5.1 gives a forgery when the corrupt parties are as many as the key-generation queries whose inputs a forger must know, and only a constant number are honest. We tolerate just one corruption at setup. With two, both of our ceremonies allow forgery in the sense of their Definition 5.2.

Their pigeonhole argument for few parties (Lemma 6.1) comes closest to our triangle. If three parties jointly generate a W-OTS+ one-time key with a black-box hash, some two of them make two thirds of the queries that matter, and their Table 1 puts a forgery by that pair at about $2^{38}$ work. One device of our triangle makes the same fraction of the queries. In a walk signature this only weakens the cover term. At the main parameters and $q=2^{11}$, that term has 179, 163, 139, 114, 94 and 47 bits for 1, 2, 3, 4, 5 and 10 classes.

We pay for that loss with a longer path. With the same $h$, $w$, $g$ and $q$, a cover term of 128 bits needs $L=69$ for a single signer, 76 for two classes and 88 for three. The common $L=96$ is long enough for all three. A single signer spends the extra layers on a smaller window and a margin for many keys.

### F.6 The coin and its relatives

The check of $\gamma$ is the signature of Hanaoka et al., as [Swanson and Stinson](https://eprint.iacr.org/2011/104) present it in their Section 7, with one colluder and $\delta$ signatures. With $\beta=b+\Delta f$, the signing key is the polynomial $\beta(z)-yf(z)$ in two variables, and a signature on $z$ is the resulting line in $y$. The verifier evaluates this line at its secret $y=\Delta$, and compares the result with its verification key $b(z)$. Construction 1 adds three things. The public $\Gamma$ lets the keys shrink to seeds, the third device acts as dealer with the tag guarding against it, and the signatures serve as a coin.

This coin has a second advantage over committed nonces. On a valid key, Construction 1 opens at most one path for each approved pair $(S,m)$ (Lemma 10). In Construction 2 every approval can lead to a new path, even for the same $(S,m)$. A malicious host can give each signer different commitments, and each then reveals its terms on a path of its own. Boneh et al. (Section 5.1) use pairwise masks to stop shares from different sessions from being combined. Construction 2 has no such masks. Theorem 4 needs none, since it counts a path for every approval in both constructions.

## G. Parameters and costs

We compute the cover terms with [a short script](../../code/signing/threshold-walk-signatures/cover_term.py). Counts of compressions and bytes are [the prototype's](../../code/signing/threshold-walk-signatures/costs.out), at full size, and [a second script](../../code/signing/threshold-walk-signatures/estimates.py) derives the other figures.

### G.1 The cover term

The table gives $-\log_2\bar{p}$ for one key after $q$ paths, at $L=96$ and $g=12$, rounded down. The first row is our main choice. The last two show that a device's memory can be cut to a quarter for a few bits, while a smaller graph costs many.

| $(h,w)$ | Classes | Nodes $N$ | Memory at setup | $q=2^8$ | $2^9$ | $2^{10}$ | $2^{11}$ | $2^{12}$ | $2^{13}$ |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| (2, 6) | 3 (triangle) | 5,789,013 | 66 kB | 179 | 170 | 156 | 139 | 117 | 92 |
| (2, 6) | 2 (square) | 5,789,013 | 66 kB | 187 | 183 | 175 | 163 | 145 | 119 |
| (2, 6) | 1 (single signer) | 5,789,013 | 66 kB | 192 | 190 | 186 | 179 | 167 | 148 |
| (3, 5) | 3 | 5,789,013 | 16 kB | 174 | 164 | 151 | 134 | 113 | 90 |
| (2, 5) | 3 | 1,463,637 | 16 kB | 153 | 136 | 115 | 91 | 65 | 36 |

The first row continues with 65, 36 and 10 bits at $2^{14}$, $2^{15}$ and $2^{16}$ paths. For 2-of-3 we have $q=2q_1$, and $q_1=2^{10}$ allows one pair of devices 1,024 sessions over all their lives, tests included. The cover term keeps 128 bits up to $q_1=1{,}488$. For 3-of-5 we have $q=3q_1$ and $\theta=10$, and at $q_1=2^{10}$ the product $\theta\bar{p}$ gives 150 bits with the square and 123 with the triangle. For 4-of-7, 5-of-9 and 6-of-11 it gives 140, 130 and 122 bits with the square, and 112, 102 and 94 with the triangle.

Near our budget, the bound is tight to about two bits. [A dynamic program](../../code/signing/threshold-walk-signatures/cover_exact.py) finds the exact cover probability of a sampled key. Its mean over 150 keys gives 140.5 and 119.6 bits at $q=2^{11}$ and $2^{12}$, where the first row has 139 and 117. Halving the second figure gives the opening's estimate of $2^{60}$ quantum queries.

Over $U$ keys the theorem charges $U\bar{p}$ per query, which stays below $2^{-128}$ up to $U=2^{11}$. There, with up to $2^{64}$ device calls, the whole bound reaches 1/2 at $Q=2^{125.8}$. At $U=2^{20}$ it does so at $2^{118.3}$, and at $U=2^{30}$ at $2^{108.3}$. Heuristically this union bound is loose, because a digest names one key: among $2^{30}$ keys the fullest instance has about 205 paths, against the typical 128, and we estimate 130 bits for a forger who attacks it.

Larger budgets and wider labels are both expensive. For 2-of-3 and a cover term of 128 bits, a budget of $q_1=2^{20}$ fits $(L,h,w)=(93,7,6)$, with a table of 86 GB, and Theorem 4 needs the coin's degree $\delta$ to be at least $q_1$. With 256-bit labels a block holds two children, and at $q=2^{11}$ the cover term alone then needs $(L,h,w)=(144,4,12)$. That is 145 hash calls against 89, and a table of 271 MB. The encoding of Section A and Theorem 4 are for 128-bit labels.

### G.2 Against separate signatures

Both sides have $q_1=2^{10}$, and the counts include the digest. In this comparison every signature has the least $L$ that reaches the stated cover term, in a circuit made for it. The separate signers use $(h,w,g)=(4,4,12)$, and their cover term is a union bound over the honest ones. Selecting their keys adds a few calls.

| Quorum | Cover term | Hash calls, joint | Hash calls, separate |
| --- | --- | --- | --- |
| 2-of-3 | 139.3 bits, as at the main parameters | 97 | $2\cdot 75=150$ |
| 2-of-3 | 128 bits | 89 | $2\cdot 69=138$ |
| 3-of-5 | 128 bits, for $\theta\bar{p}$ | 83 (square) or 101 (triangle) | $3\cdot 69=207$ |

The first row is the opening's comparison. Its separate signers have $L=74$ and reach 140 bits. At the common $L=96$ they would take 194 calls. Each takes [5.8 million compressions](../../code/shared/blake3-proof/walk/costs.out) to make its key and 26,000 on average to sign, with 4 kB of labels kept by the host. They need no ceremony, coin or private channel, and each recovers from its seed.

We [proved](../../code/signing/threshold-walk-signatures/prove.out) one joint signature, two separate ones at $L=74$ and three at $L=68$ in [the BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md). The circuits hold only the verifiers and a hash of the keys and the message. That proof has a fixed shape, with room for 1,983 hash calls, and all three circuits take 0.14 s to prove on one core of a Xeon Platinum 8488C. (That page's times, 226 to 277 ms, are for a core without GFNI.) In each case the proof has about 89 kB, and checking it takes 1,466 hash calls. The 53 calls that we save are 3% of its room, or 6% in a smaller variant with room for 831.

### G.3 Setup

A ceremony device computes the labels of a fraction $1-1/\psi$ of the nodes. It draws three terms from one compression, and absorbs four labels per compression into $\Lambda$. So it takes about

```math
(1-1/\psi)\,N\,(1+\theta/3)+N/4
```

compressions. For 2-of-3 this is 6.6 million, and $\mathrm{Deal}$ and the test sessions add about 31,000. We estimate $8.5\cdot 10^9$ cycles on a Cortex-M4, at the rates in Section I of [walk signatures](walk-signatures.md): 1,750 cycles for each node that the device computes, secret included, and 1,200 for each compression into $\Lambda$. For 3-of-5 it is 18.2 million with the triangle and 14.0 million with the square, and each signer spends 1.4 million on checking a copy of the table. For 4-of-7, 5-of-9 and 6-of-11 with the square it is 38, 126 and 450 million. The host keeps the table, which has $16N$ bytes, or 93 MB.

The whole table passes through every device. In the triangle a device receives a third of it and outputs the rest, which takes 24 minutes at 64 kB per second. The two devices that build the table take turns. Each turn starts from a layer supplied by the host and serves all 16 instances, with a running hash for each. The table changes hands 63 times, or 94 in the square. So two devices must attend throughout, which in practice rules out a setup among air-gapped or dispersed devices.

The private channels carry little. The seeds take 6 transfers of 32 bytes in the triangle, and 12 in the square. Construction 2 adds $n_0n$ links with three passes each, and a link carries a header and $32(\psi-1)\binom{n-1}{t-1}$ bytes of keys. The channels can run out of band, or through the host under a KEM or shared keys. Either way, Theorem 4 needs them to be authentic, and private for the life of the key.

### G.4 Signing

**Construction 1.** The work is in the coin and the grinding. A device derives a polynomial's coefficients afresh for each evaluation, which takes $(\delta+1)/2$ compressions and $\delta+1$ field products. The three visits evaluate 2, 3 and 1 polynomials. The last two visits also respond, and a response adds $2^g$ digests on average and at most 63 secrets.

We take $\delta=4095$, which leaves the coin room for three lives of $q_0=2^{10}$ approvals, though the cover term counts the approvals of all lives (Section D). Averaged over 1,000 signatures, the visits then take 4,100, 10,400 and 6,300 compressions. A field product takes 424 cycles on [an emulated Cortex-M4](../../code/shared/blake3-proof/walk/device/cycles.out), or 476 with the same scaling that gives 1,200 per compression. From these rates we estimate that the longest visit takes 18 million cycles on average, and 36 million at the 99th percentile. The host keeps the six polynomials $\Gamma$, 0.8 MB in all. A record is nine 32-byte values, or 288 bytes, if $ctx$ is stored as a hash.

**Construction 2.** A signer stores $\psi\binom{n-1}{t-1}$ keys and $\psi\theta$ commitments. For 3-of-5 the record has 1.7 kB with the triangle, or 1.2 kB with the square. An approval takes under ten compressions. A response takes $2^g$ digests on average and at most $94\binom{n-1}{t-1}$ terms, which for 3-of-5 comes to 4,200 to 4,700 compressions.

### G.5 From oracles to fixed functions

Our proof treats $K$ and $H$ as random oracles with uniform outputs. The prototype builds them from keyed BLAKE3 calls, which we [assume to act as a random oracle](../systems/hash-modes.md). It chains calls over long inputs, cuts several outputs from one block, and hashes the table instance by instance, and the proof idealizes all of this. It makes a field element by reducing 256 bits modulo $\phi$, which is within $2^{-250}$ of uniform.

The larger gap is that the wallet proof evaluates $F$ and $G$ in its circuit, so composing with it needs a statement about fixed functions. Theorem 5 of [walk signatures](walk-signatures.md) gives one for a single signer. Does our Theorem 4 have a form of that kind? This question is open, and so is the composition.

## H. Lean and code

**Lean.** [The Lean proofs for walk signatures](../../lean/signing/walk-signatures) include Theorem 2, for any alphabet and set of layers (`Walk.cover_bound`), and Corollary 3 (`Walk.cover_bound_instances`). [This page's folder](../../lean/signing/threshold-walk-signatures) evaluates them at the main parameters. For 2-of-3 at $q=2^{11}$, the probabilities of Corollary 3, summed over the classes and multiplied by $2^{-g}$, are at most $2^{-139}$ (`Threshold.cover_term_triangle`). For 3-of-5 with the square at $q=3\cdot 2^{10}$, multiplied also by $\theta=10$, they are at most $2^{-150}$ (`Threshold.cover_term_square`). After $2^{20}$ paths, all instance nodes of a fixed path are open, except with probability at most $94\cdot 2^{-23}$ (`Threshold.worn_out`). The folder also proves Proposition 12 (`Seeds.family_lower_bound`, `Seeds.honest_majority`), and the two counts behind Lemma 9 for one pair with uniform polynomials and an adaptive adversary (`Coin.mac_forge_adaptive`, `Coin.share_unpredictable`). Theorem 4, with its game and the reduction to these counts, is argued on paper.

**Code.** The prototype is [one module of the walk signature crate](../../code/shared/blake3-proof/walk/src/threshold.rs). It implements the ceremony in both layouts and every call of Constructions 1 and 2. The private channels and the user's approval are plain function calls. Its tests run honest quorums, each check and each item of Proposition 13 at toy sizes. [This page's code folder](../../code/signing/threshold-walk-signatures) runs it at full size, and holds the scripts.
