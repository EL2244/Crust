# A ticket KEM: many senders share one lattice ciphertext

In the payment protocol that [Tachyon](../../01-tachyon.md)'s documentation sketches, the first payment from a sender to a payee puts an ML-KEM ciphertext on chain, about 1.1 kB with ML-KEM-768. This *first contact* gives the two a *channel key* for their later payments ([Chapter 9](../../09-delivery.md)). How small can a first contact be with lattices?

Here we let 64 to 256 senders, who distrust one another and pay different addresses, share one ciphertext. An untrusted *aggregator* hashes the long parts of their ciphertexts into a single vector, and every payee decrypts from that vector. The payee cannot check a ciphertext by encrypting again, so the proof that comes with the payment, together with a tag that the payee checks, shows that the sender's part is well formed.

Our theorems cover a payee who checks that proof itself, together with the data from which the vector was made. In this *direct* setting we prove secrecy and anonymity under chosen ciphertexts, and delivery of valid, honest payments to unexpired addresses, for classical attackers in the random-oracle model, under Module-LWE and the other assumptions of Section B. But 84 to 88 kB per payment must then be kept for as long as a payee may come to decrypt, so nothing is saved.

The saving comes when the proofs are merged and that data is discarded. A first contact in a full batch then leaves 81 to 111 bytes on chain. There the theorems need two hypotheses that are usual for recursive proofs: witnesses can still be extracted from the merged proof, and hashes that a circuit computes can still be treated as random oracles. Both are heuristics. Section F.5 gives the exact form of the first, which asks for more when the aggregator proves its own work. In every setting the price is a public key of a megabyte or so, two round trips with the aggregator, a scan, and privacy that rests on the soundness of a proof.

## Decrypting from a hash

Start with an ordinary lattice KEM, with a matrix $A$ that everyone shares. The payee has a short secret $s_0$ and publishes $b=A^Ts_0+e_0$. The sender picks a short $r$ and sends $u=Ar+e_1$, which we call the *ticket*. Now the sender's $\tau=\langle b,r\rangle+e_2$ is close to the payee's $\langle s_0,u\rangle$, and a few bits of *hint* let both round to the same key.

The ticket is nearly all of the ciphertext. One sender can use a single ticket for many payees, as [Alwen et al.](https://eprint.iacr.org/2022/1046), [Wang et al.](https://eprint.iacr.org/2025/1000) and [Liu, Sotiraki, Tromer and Wang](https://eprint.iacr.org/2025/1655) do. Strangers cannot share one, since whoever knows $r$ can read every message.

Here is a simplified version of what we do instead. Take two senders, with tickets $u_0$ and $u_1$. The aggregator writes both in small digits, as one long vector $x$. Public matrices put the digits back together, $u_0=M_0x$ and $u_1=M_1x$. The chain keeps only $U=Dx$, where $D$ is a wide public matrix.

The first sender's payee no longer has $u_0$. But the payee has a second secret $s_1$, and has published a *header*, which is an LWE encryption of $s_0$ under $s_1$:

```math
W=D^Ts_1+M_0^Ts_0+\text{noise}.
```

The aggregator shows $x$ to the sender, who computes the *product* $P=\langle W,x\rangle$. The digits are small, so the noise stays small, and

```math
P\approx\langle s_1,U\rangle+\langle s_0,u_0\rangle.
```

The last term is close to $\tau$. So the sender's $\tau-P$ is close to $-\langle s_1,U\rangle$, which the payee can compute from $U$ alone. We call that value the *pad*, and the two round it to a key as before. The aggregator knows $x$ and can look up $W$, but it lacks $\tau$.

For more senders, we hash up a tree, with a ticket in each *slot* at the bottom. Each level's header trades one secret for the next, and with alternating signs everything between the ticket and the root cancels. A sender needs only the digits and headers on its own path. But a payee cannot know which slot will be used, and must publish the headers for every path. That is why keys are so large.

The noise must stay small even though other people choose most of what goes into $x$. So each node is shifted by a public random offset, the *dither*, before it is cut into digits. The dither comes from a hash of all the tickets. Whatever they are, a fresh hash makes the digits on a path uniform, and their contributions to the noise mostly cancel (Lemmas 2 and 4).

## A proof in place of re-encryption

ML-KEM defends itself against malformed ciphertexts by encrypting again and comparing. Our payee can recompute $u$ and $\tau$ from a decrypted seed, but cannot recompute $P$, because $x$ is gone. A malicious sender could shift $P$ a little, watch whether the payee still accepts, and learn about the payee's secrets.

A shielded payment already carries a zero-knowledge proof, so we ask that proof to show that $P$ is right. Doing so directly would put 94–128 kB of headers into the circuit, and they must stay hidden, since they identify the payee. Instead, every sender commits to its $P$, and a hash then picks four random points $\mathsf{c}$ at which to evaluate the polynomials. That hash includes a proof of work, which makes it costly to search for lucky points. Three parties each check one piece.

1. **The validator** checks the aggregator's tree, and so knows the true values $x(\mathsf{c})$.
2. **The sender's proof** shows that $P(\mathsf{c})=\langle\tilde{W},x(\mathsf{c})\rangle$ for *some* values $\tilde{W}$. It also shows that a public *tag* is a keyed hash of those values, of a fingerprint of the ticket, and of the bits of $P$ that affect the key.
3. **The payee** recomputes the tag from the decrypted seed, with the true $W(\mathsf{c})$ for $\tilde{W}$, and accepts only if it matches.

If all three pass, then $P$ agrees with the true product at four random points, and so almost surely equals it (Lemma 10). The circuit never sees a whole header, and its witness does not contain the encapsulated key.

Section F proves three theorems, for classical attackers in the random-oracle model, under Module-LWE and the other assumptions of Section B. Theorem 1 says that a first contact hides its payee, value, memo and channel key, even from an attacker who runs every aggregator and has other valid outputs decrypted. Theorem 2 says that a valid, honest payment to an unexpired address can be decrypted from the wallet seed and the chain. Theorem 3 keeps the memo and channel key from a hired prover, provided that for the payment's own slots it learns only whether the payee accepts. With the two addresses of our security game, excess noise and unlucky points together add less than $2^{-128.2}$ per oracle query to each bound.

## What it costs

Section G derives these sizes, for batches of $N$ slots. On chain, the ML-KEM column counts a ciphertext of 1,088 bytes and an assumed 32-byte tag for looking it up.

| | ML-KEM-768 | $N=64$ | $N=128$ | $N=256$ |
|-|-|-|-|-|
| Kept per first contact, direct setting | 1.1 kB | 84–86 kB | 87 kB | 87–88 kB |
| On-chain bytes per first contact, proofs merged, full batch | 1,120 | 111 | 90 | 81 |
| The same, half-full batch | 1,120 | 151 | 111 | 92 |
| Public key | 1.2 kB | 0.52 MB | 1.03 MB | 2.07 MB |
| Sender's traffic | 2.3 kB | 0.6 MB | 1.1 MB | 2.1 MB |

With merged proofs, a first contact shrinks tenfold or more in a full batch, but the chain shrinks much less. If 1–10% of transactions are first contacts, the average saving is 10–104 bytes on a transaction of about 1 kB. The table also leaves the aggregator unpaid. If each sender added an output to pay it, about 0.2 kB, that would roughly triple our figures for full batches.

We built the sender's check into a payment's [BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md). It takes the room of 510–578 hash calls, or compressions, beside the payment's own 681–777. The proof grows from 70–72 kB to 79–82 kB, and takes 0.20–0.21 s to make in place of 0.14–0.15. A validator that recomputes the tree receives 5.3–5.7 kB per slot, spends 55–59 µs on it, and can then discard it.

Senders wait for the batch to fill. With one aggregator and one parameter set, that takes 6–256 s at 100 transactions per second of which 1–10% are first contacts. They then wait for the aggregator's proof of work, which is $2^{24}$ to $2^{25}$ hashes per batch, or 1–2 core-seconds.

With ML-KEM and a lookup tag, a payee finds a first contact by one private lookup. Ours must scan them all. In full batches it reads 137–167 bytes for each, besides the evidence that they are valid, and spends 36–38 µs on each for every address that it holds (Section G.6). A scan with a static ML-KEM key needs no lookup tag and no such evidence. It reads 1,104 bytes, the ciphertext and a 16-byte tag that confirms the key, and spends about 11 µs.

## Where it stops

The main limit is that privacy rests on soundness. If our wallet is led to decrypt invalid outputs, its decisions to accept or reject leak its secret $s_0$ bit by bit, as in the key-mismatch attacks that [Qin et al.](https://eprint.iacr.org/2021/123) analyze. Whoever has $s_0$ and recorded the tickets can open past payments (Section H). So wallets must decrypt only valid outputs, in constant time, and first contacts lose [retroactive privacy](../../goals.md#r19). Addresses expire to limit the exposure. That helps only if the wallet learns block heights independently of the proof or server that reports validity.

First contacts also give up [discovery without a scan](../../goals.md#r28), [a fresh address for each sender](../../goals.md#r20), which would cost a whole public key each, and [a core protocol that carries delivery data unread](../../goals.md#r22). Section G sketches a simpler alternative that keeps these three and retroactive privacy: prune the ML-KEM ciphertext once the payee has backed up its 32-byte key on chain. It needs the payee to come online in time.

The hint, the encrypted seed and the tag are made after signing, so only the proof binds them. That weakens [the stable transaction id](../../goals.md#r9) and [hired proving](../../goals.md#r4). A prover can make the payment undeliverable, or take the slot for a transaction that it funds itself and attach an altered copy of the sender's memo (Section F.3).

The wallet is not [stateless](../../goals.md#r39), since addresses are numbered by a counter and a restore loses the sender's record of its payments. First contacts and their batch size are visible on chain, which splits the anonymity set.

The aggregator can link a network session to a slot, and can delay or drop it. It is also easy to spam, since it answers a free ticket of 3.7–4.0 kB with a path of 31–43 kB. Fees and spam control are open problems, as are a proof against quantum queries and parameters for [the stronger profile P2](../../conventions.md#security-bounds).

## Where the pieces come from

The core of the construction is the public-key mode of LogVOLE, by [Ng, Rindal and Shah](https://eprint.iacr.org/2026/925). There one party publishes reusable parameters, another sends a compact message about a long vector, and the two obtain shares of that vector times a secret. The tree appears in the laconic cryptography of [Döttling et al.](https://eprint.iacr.org/2023/404) and in TinyLabels, by [Dietz, Li and Lin](https://eprint.iacr.org/2024/2048). The one-level case appears in the trapdoor hash functions of [Döttling et al.](https://eprint.iacr.org/2019/639), and in the work of [Abram, Roy and Scholl](https://eprint.iacr.org/2024/814) and [Abram, Malavolta and Roy](https://eprint.iacr.org/2025/336).

[Micciancio and Schultz](https://eprint.iacr.org/2023/525), [Lyu, Liu and Ling](https://eprint.iacr.org/2024/714) and [Lyu, Ma and Lai](https://eprint.iacr.org/2026/2136) use dithered rounding in lattice encryption, and [Jin and Zhao](https://eprint.iacr.org/2017/1058) add an error-correcting code to key agreement. Rounding with a hint is the key reconciliation of [Ding, Xie and Lin](https://eprint.iacr.org/2012/688) and [Peikert](https://eprint.iacr.org/2014/070). A proof that a ciphertext is well formed, as a defense against chosen ciphertexts, goes back to [Naor and Yung](https://doi.org/10.1145/100216.100273). [Manulis and Nguyen](https://eprint.iacr.org/2024/202) and [Brzuska et al.](https://eprint.iacr.org/2024/812) use proofs to protect homomorphic encryption from chosen ciphertexts. Our check at random points follows work on proving ring and integer arithmetic by [Fiore, Gennaro and Pastro](https://eprint.iacr.org/2014/202), [Bois, Cascudo, Fiore and Kim](https://eprint.iacr.org/2020/1526), [Cascudo et al.](https://eprint.iacr.org/2025/286) and [Garreta, Waldner, Hristova and Dall'Ava](https://eprint.iacr.org/2025/316).

## A. Notation and parameters

**Rings.** The tree works over $R=\mathbb{Z}[X]/(X^{256}+1)$. Tickets use the smaller ring $R'=\mathbb{Z}[Y]/(Y^{64}+1)$, which embeds in $R$ by $Y=X^4$, so that four tickets interleave into one vector over $R$. For $`\kappa\in\{0,1,2,3\}`$ and $f\in R$, the *slice* $`[f]_{\kappa}\in R'`$ has coefficient $t$ equal to coefficient $4t+\kappa$ of $f$. Every $f$ equals $`\sum_{\kappa}X^{\kappa}[f]_{\kappa}`$, so $`[gf]_{\kappa}=g[f]_{\kappa}`$ for $g\in R'$. For vectors of ring elements, $\langle a,b\rangle=\sum_ia_ib_i$. These operations extend to real coefficients, and "mod 1" acts on each coefficient.

We write $J$ for $1+X+\ldots+X^{255}$, and also for a vector with all entries $J$. The representative of $a$ modulo $M$ in $[-M/2,M/2)$ is $`\mathrm{cen}_M(a)`$. CBD is the distribution of the difference of two fair bits, and a vector is *ternary* if its coefficients lie in $`\{-1,0,1\}`$.

**Parameters.** Tree nodes are computed modulo $Q=2^{24}$, and rounded to the modulus $p=2^{14}$ before they are hashed. Tickets have rank $m_0$ and modulus $q_0$, and the root is rounded to the modulus $p_U$.

| Slots $N$ | Levels $L$ | $n_0=64m_0$ | $q_0$ | $p_U$ | Path length $n_W=2m_0+24(L-1)$ | Proof-of-work bits $\mathsf{w}$ |
|-|-|-|-|-|-|-|
| 64 | 5 | 1408 | $2^{21}$ | $2^{13}$ | 140 | 24 |
| 128 | 6 | 1472 | $2^{22}$ | $2^{13}$ | 166 | 24 |
| 256 | 7 | 1472 | $2^{22}$ | $2^{14}$ | 190 | 25 |

A slot $`i=\kappa+4\sum_{j=1}^{L-1}\beta_j2^{j-1}`$ consists of a slice $\kappa$ and bits $\beta_j$ that give its path up the tree, so $N=2^{L+1}$. Write $`\beta_{\le j}=(\beta_1,\ldots,\beta_j)`$.

The public parameters are uniform matrices $`A\in R_{q_0}^{\prime\,m_0\times m_0}`$, $D_0\in R_Q^{6\times 2m_0}$ and $D_j\in R_Q^{6\times 24}$ for $`1\le j<L`$. They are common to all users and carry an expiry height. An address is tied to one $N$ and one set of public parameters, so all addresses on a set expire together.

Whoever chose the matrices could plant a trapdoor, so a hash expands them from a seed that the protocol fixes, such as $N$ and the expiry height. For the three $N$ the matrices take 0.73, 0.86 and 0.97 MB, which our byte counts leave out because anyone can expand them. We model the hash as one more random oracle. The reductions of Lemma 5 and Game 6 set its values at this seed at the start, at no loss. If the attacker could choose among $m$ seeds, as with the hash of a block, the reductions would have to guess its choice, and the terms in $\varepsilon_0$ and $\varepsilon_1$ would grow by the factor $m$.

**Digits.** For $`a\in\mathbb{Z}_p`$, let $\mathrm{dig}(a)=(a^{(0)},a^{(1)})\in[-64,63]^2$ be the unique pair with $a\equiv a^{(0)}+128a^{(1)}\pmod{p}$. This map is a bijection. On a vector of $m$ ring elements it acts on coefficients and gives $2m$ ring elements, low digits first.

**The code.** The key will be 64 numbers of four bits, and the extended Hamming code on their parities corrects the occasional one that rounds the wrong way. For $`y\in\mathbb{F}_2^{64}`$, the *syndrome* is $`\mathrm{syn}(y)=\sum_ty_t\,\mathrm{col}_t\in\mathbb{F}_2^7`$, where $`\mathrm{col}_t`$ is the six bits of $t$ followed by a 1. The syndrome of an integer vector is that of its parities. A nonzero $y$ with $\mathrm{syn}(y)=0$ has weight at least 4, because the last bit forces even weight and the columns are distinct.

Publishing the syndrome costs seven bits of the key. For $`k\in\mathbb{Z}_{16}^{64}`$, let $k^{\circ}$ be the 256 bits of $k$ without the low bits at the positions $`T_0=\{0,1,2,4,8,16,32\}`$. The columns at $T_0$ form a basis of $`\mathbb{F}_2^7`$, so $k\mapsto(k^{\circ},\mathrm{syn}(k))$ is a bijection onto $`\{0,1\}^{249}\times\mathbb{F}_2^7`$.

**Test points.** We evaluate polynomials modulo a prime, and the prime is random too, because a fixed one would miss an error in $P$ that is a multiple of it. A *point* is a pair $(\ell,c)$, where $\ell\equiv 1\pmod{512}$ is a prime in $[2^{41},2^{42})$ and $c^{256}=-1$ in $`\mathbb{F}_{\ell}`$. Evaluation $f\mapsto f(c)$ is then a ring homomorphism $`R\to\mathbb{F}_{\ell}`$. Each such prime has 256 values $c$. [A sieve](../../code/delivery/ticket-kem/points.c) counts exactly 76,346,497,024 points, so the set $\mathcal{P}$ of points has $|\mathcal{P}|>2^{36.15}$.

A *challenge* $\mathsf{c}$ is four points $(\ell_t,c_t)$ with vectors $`\gamma_t\in\mathbb{F}_{\ell_t}^{m_0}`$. It is *uniform* if the points are uniform on $\mathcal{P}$ and independent, and the $\gamma_t$ are uniform and independent given the points. Since all primes have the same number of roots, a uniform point is a uniform prime with a uniform root. Write $f(\mathsf{c})$ for the four values of $f$. The fingerprint of a ticket $`u\in R^{\prime\,m_0}`$, with coefficients in $[0,q_0)$, is $`\varphi(u)=(\langle\gamma_t,u(c_t)\rangle)_t`$. The circuit evaluates from a table of powers $\mathrm{pw}(\mathsf{c})$, which lists $\ell_t$, $c_t^a$ and $c_t^{16a}$ for $`0\le a<16`$.

**Random oracles.** In Theorems 1–3, no circuit evaluates any of these.

| Oracle | Output |
|-|-|
| $`H_s,H_y,H_x,H_{\mathrm{id}},H_g,H_r`$ | 256 bits |
| $H_K$ | $256+8+64$ bits, to mask a payment seed $\rho$, a counter and a value |
| $G_0(\rho)$ | A 256-bit note seed $\rho_n$, a 256-bit channel key $K$ and a key stream $\mathrm{str}$ for the memo |
| $G(\mathrm{addr},\rho,\mathrm{ctr})$ | CBD values $`r,e_1\in R^{\prime\,m_0}`$ and $e_2\in R'$, and a 256-bit key $\varkappa$ |
| $E_t(\mathrm{nonce})$ | One value in $[0,8)$ per header coefficient |
| $E_s(\mathrm{salt})$ | The dither: $`z_0\in R_{q_0}^{m_0}`$, $`z_{j,0},z_{j,1}\in R_Q^6`$ for $`1\le j<L`$, and $z_L\in R_Q^6$ |
| $E_x(\mathrm{seed})$ | A uniform challenge, by rejection sampling with a primality test |

**The hash in the circuit.** $F$ is a concrete hash with 256-bit output and fixed-length, domain-separated inputs. Three functions consist of values of $F(\varkappa,\cdot)$ on disjoint domains. $\mathrm{Inj}(\varkappa)$ has 768 bits and commits to $\varkappa$. $\mathrm{Prg}(\varkappa,\mathrm{salt})$ has 1,536 bytes and masks the product. $\mathrm{Tag}(\varkappa,a)$ is the first $\lambda_t$ bits of one value. The digest of a challenge is $\varpi(\mathsf{c})=F(\mathrm{pw}(\mathsf{c}),F(\gamma_1,\ldots,\gamma_4))$.

**The underlying protocol.** We need little from the payment protocol that carries the KEM. For a payment key $pk$ and a value $v$, $\mathrm{Note}(pk,v;\rho_n)=(cm,ac)$ gives the note commitment $cm$, and optionally a second commitment $ac$ that stays on chain with the output. Our *main variant* has $\lambda_t=256$ and empty $ac$. The *short-tag variant* has $\lambda_t=128$ and needs $ac$. The rest of the transaction's relation is $\mathrm{Host}(\mathrm{tx},cm,ac,v,w_h)$. It says, with witness $w_h$, that the transaction with public statement $\mathrm{tx}$ creates $cm$ with value $v$, in the action that carries $ac$. One proof holds one first contact.

A randomized machine $\mathrm{Build}(\mathrm{in},cm,ac,g,v)$ makes that transaction. Here $g$ is the digest of the encrypted memo, and $\mathrm{in}$ holds the spent notes, their keys, the fee and the other outputs without their randomness. Build first outputs the spend signature $\mathrm{sig}$. On each later public string $\mathrm{aux}$, such as a Merkle root to spend against, it outputs either a failure symbol or a pair $(\mathrm{tx},w_h)$ that satisfies Host. The statement $\mathrm{tx}$ includes the delivery data of the other outputs.

Build is defined for all strings $cm,ac,g$. It reads no opening of $cm$ or $ac$, and queries neither the oracles above nor $O,O'$ of Section B. The keys of the change output are part of its randomness and are never released. The protocol fixes a *leakage* $\mathrm{leak}(\mathrm{in},v)$ that a transaction may reveal: for example the nullifiers, the fee, the number of actions, and the payee and value of every output whose keys are in $\mathrm{in}$.

## B. Assumptions

The game of Section D has $q$ blocks of oracle queries, $q_D$ decryption calls and up to $n\le 256$ attempts at one payment. Each advantage below is for classical machines that run that game and have access to all oracles. They may also make up to $`q\,q_D`$ table lookups and as many runs of the payee's check Chk (Section C.7), because our reductions answer each decryption call by trying the attacker's queries in turn. Section F.1 says what this product costs, and when it can be avoided.

**Module-LWE.** There is one instance for tickets and one for headers, both sized in Section G.

- $\varepsilon_0$ is the advantage in distinguishing $(B,Bs+e)$ from uniform, with $B$ uniform in $`R_{q_0}^{\prime\,(m_0+2)\times m_0}`$ and $s,e$ CBD.
- $\varepsilon_1$ is the same for $(D,D^Ts-\psi)$, with $D$ uniform in $R_Q^{6\times 2m_0}$, $s$ CBD, and each coefficient of $\psi$ uniform on $`\{0,\ldots,7\}`$. Dropping samples covers the narrower matrices.

**The hash $F$.** $`\varepsilon_{cr}`$ is the probability of finding a collision. $`\varepsilon_{prf}`$ is the advantage in distinguishing $F(\varkappa,\cdot)$, for uniform $\varkappa$, from a random function with $q_D+52$ queries. We also assume that Inj is injective. This cannot be tested, but a random function fails it with probability below $2^{511}/2^{768}=2^{-257}$.

**The tag.** A sender should be unable to prove a tag on one input while the payee recomputes it from another. The input that Chk recomputes is its *target*. Generate addresses honestly and give a machine all their keys. It outputs an address, a record $\mathrm{rec}$, a context $\mathrm{ctx}$ with $`\mathrm{id}=H_{\mathrm{id}}(\mathrm{rec})`$, a key $k$, and an input $(\tilde{\varkappa},\tilde{a})$ of Tag that ends in $\mathrm{ctx}$. Then $`\varepsilon_{tag}`$ is the probability that $\mathrm{Chk}(k)$ has a target $(\varkappa,a)\ne(\tilde{\varkappa},\tilde{a})$ with the same value of Tag. For $\lambda_t=256$ this is a collision of $F$, which $`\varepsilon_{cr}`$ already counts, so we set $`\varepsilon_{tag}=0`$. For $\lambda_t=128$ it is a second-preimage property of the truncated hash, which Lemma 12 evaluates for a random function.

**The underlying protocol.**

- $`\varepsilon_{hide}`$ is the advantage in distinguishing $\mathrm{Note}(pk,v;\rho_n)$ from $\mathrm{Note}(0,0;\rho_n)$, for chosen $(pk,v)$ and uniform $\rho_n$.
- $`\varepsilon_{bind}`$ is the probability of finding two inputs of Note with the same $ac$. Only the short-tag variant needs it.
- $`\varepsilon_{host}`$ is the advantage in distinguishing Build on $`(\mathrm{in}_0,v_0)`$ from Build on $`(\mathrm{in}_1,v_1)`$, for chosen inputs of equal leakage and chosen $cm,ac,g$. The machine sees $\mathrm{sig}$ and the answers, $\mathrm{tx}$ or failure, to $n$ chosen strings $\mathrm{aux}$. A pair with $v_0\ne v_1$ is admissible when the change output absorbs the difference.

**The sender's argument** is non-interactive and perfectly complete, and has its own random oracle $O$. It has *straight-line extraction*: a deterministic Ext reads the list of queries to $O$, and if a machine outputs up to $q_D$ pairs $(x,\pi)$, then except with probability $`\varepsilon_{ext}`$ every accepted pair has $(x,\mathrm{Ext}(x,\pi,\text{list}))$ in the relation. It is also *zero knowledge*: a simulator that may program $O$ answers $n$ adaptively chosen true statements within $`\varepsilon_{zk}`$.

**The aggregator's argument** is needed only if the aggregator proves that it packed the tickets correctly (Section C.6). It is perfectly complete, has a further oracle $O'$ and need not hide anything. It sends two commitments $C_u,C_a$ before the statement is known, and we have in mind the first two Merkle roots of a multi-round proof. The dither and challenge are hashed from them, so their contents must be fixed by then.

We therefore assume *early extraction*. A machine may mark strings as it runs, and $`\mathrm{val}_1(C),\mathrm{val}_2(C)`$ are deterministic functions of $C$ and of the queries to $O'$ up to the first mark of $C$. We add to $`\varepsilon_{ext}`$ the probability of an accepted proof for marked $(C_u,C_a)$ whose relation fails on $`\mathrm{val}_1(C_u),\mathrm{val}_2(C_a)`$.

## C. Construction

### C.1 Address

Gen derives its randomness from the wallet seed, $N$, the public parameters and an address counter. The parameters are an input because using the same secret and noise with two matrices would reveal the secret (Section H).

Gen resamples nothing. It draws $`s_0,e_0\in R^{\prime\,m_0}`$ and a key $`s_{j,\beta_{\le j-1}}\in R^6`$ for each level $1\le j\le L$ and each prefix $`\beta_{\le j-1}`$, that is, for each sequence of left and right steps that reaches that level. All are CBD and independent. It also draws a 256-bit $\mathrm{nonce}$ and a 256-bit payment key $pk$, and sets $`b=\mathrm{cen}_{q_0}(A^Ts_0+e_0)`$.

There is one header for each $`0\le j<L`$ and prefix $`\beta_{\le j}`$, which makes $2^L-1=N/2-1$. Fix a slot and write $s_j$ for $`s_{j,\beta_{\le j-1}}`$. Header $j$ encrypts, under $`s_{j+1}`$, a vector $\Gamma_j$ that reassembles the digits of the node on the slot's path and multiplies it by $s_j$. At the bottom, $\Gamma_0=(s_0,128s_0)\in R^{2m_0}$. For $j\ge 1$, $\Gamma_j\in R^{24}$ has two blocks of 12, with $(s_j,128s_j)$ in block $\beta_j$ and zero in the other.

A header's noise comes from dropping its three low bits, after adding a public offset $\varrho_j$, which is this header's part of $E_t(\mathrm{nonce})$:

```math
w_j=D_j^Ts_{j+1}+(Q/p)\,\Gamma_j\bmod Q,\qquad\mathrm{st}_j=\lfloor((w_j+\varrho_j)\bmod Q)/8\rfloor.
```

The stored words $`\mathrm{st}_j`$ have 21 bits per coefficient. From them anyone computes the header

```math
W_j=(-1)^j\,\mathrm{cen}_{2Q}\big(2(8\,\mathrm{st}_j-\varrho_j)+7J\big).
```

For any stored words, the coefficients of $W_j$ are odd and below $Q$ in absolute value. Doubling and adding $7J$ centers the noise: with the dropped bits $\psi_j=(w_j+\varrho_j)\bmod 8$ and $f_j=7J-2\psi_j$, we have $(-1)^jW_j\equiv 2w_j+f_j\pmod{2Q}$.

The public key, or *entry*, is $(\mathrm{nonce},b,\text{all }\mathrm{st},pk)$, and a directory holds it. The *address* is its 32-byte hash $\mathrm{addr}=H_r(\mathrm{entry})$. The address is an input of $G$, which ties a ticket's randomness to one entry.

The *key path* of slot $i$ is $`W=(W_0,\ldots,W_{L-1})\in R^{n_W}`$. The tag will contain a chained digest of its values. For field values $`\tilde{W}=(\tilde{W}_0,\ldots,\tilde{W}_{L-1})`$ of the same shape as $W(\mathsf{c})$, let $`\omega_0=F(\tilde{W}_0)`$, $`\omega_j=F(\omega_{j-1},\tilde{W}_j)`$ and $`\Omega(\tilde{W})=\omega_{L-1}`$, with a separate domain for each level.

### C.2 Packing

$`\mathrm{Pack}(u_0,\ldots,u_{N-1};\mathrm{salt})`$ is public and deterministic. At each level it adds the dither $E_s(\mathrm{salt})$, rounds, cuts into digits and multiplies by $D_j$. Tickets are arbitrary elements of $`R_{q_0}^{\prime\,m_0}`$. Unused slots hold zero and are dithered like the others.

- **At the bottom,** interleave each group of four tickets as $`\hat{u}=\sum_{\kappa}X^{\kappa}u_{4t+\kappa}`$. Let $y_0=(\hat{u}+z_0)\bmod q_0$ and $`x_0=\mathrm{dig}\lfloor y_0\,p/q_0\rfloor`$. The group's level-1 node is $D_0x_0\bmod Q$.
- **For $`1\le j<L`$,** take the level-$`j`$ nodes in adjacent pairs $(a_0,a_1)$. Let $`y_{j,\beta}=(a_{\beta}+z_{j,\beta})\bmod Q`$ and $`x_j=(\mathrm{dig}\lfloor y_{j,0}\,p/Q\rfloor,\mathrm{dig}\lfloor y_{j,1}\,p/Q\rfloor)`$. Their parent is $D_jx_j\bmod Q$.
- **At the root,** the single level-$`L`$ node $a$ gives $y_L=(a+z_L)\bmod Q$ and $`U=\lfloor y_L\,p_U/Q\rfloor`$.

The *tree path* of slot $i$ is $`x=(x_0,\ldots,x_{L-1})\in R^{n_W}`$, taken from the groups above $i$. We write $`\mathrm{node}_j`$ for the level-$`j`$ node above $i$. For $`j<L`$ it is child $\beta_j$ of its parent.

### C.3 Quantizer

The sender rounds $\tau$ and its own slice of $P$ to six bits per coefficient, and subtracts. The top four bits of the difference go to the key, and the low two to the hint.

For $\tau\in[0,q_0)^{64}$ and $P\in R$, let $`\bar{\tau}=\lfloor 64\,\tau/q_0\rfloor`$ and $`\bar{P}=\lfloor([P]_{\kappa}\bmod 2^{25})/2^{19}\rfloor`$, both in $[0,64)^{64}$. Write $V=(\bar{\tau}-\bar{P})\bmod 64=4k+h$, with $k\in[0,16)^{64}$ and $h\in[0,4)^{64}$. Then $\mathrm{Quant}(\tau,P,\kappa)=(k,\mathrm{hint})$, where $\mathrm{hint}=(h,\mathrm{syn}(k))$ has 135 bits.

Rounding the two terms separately gives two routes to $\bar{P}$. The proof gets it from $P$, without $\tau$ or $k$. The payee gets it as $(\bar{\tau}-4k-h)\bmod 64$, without $P$.

### C.4 Sender and aggregator

The sender has fetched the payee's entry in advance and checked it against $\mathrm{addr}$. It needs the whole entry, because the slot is assigned later. For $(r,e_1,e_2,\varkappa)=G(\mathrm{addr},\rho,\mathrm{ctr})$, let $\mathrm{Tk}(\rho,\mathrm{ctr})=(u,\tau,\varkappa)$, with $u=Ar+e_1$ and $\tau=\langle b,r\rangle+e_2$, both modulo $q_0$.

**Step 0, the note.** The sender draws a fresh uniform $\rho$. It computes $(\rho_n,K,\mathrm{str})=G_0(\rho)$, $(cm,ac)=\mathrm{Note}(pk,v;\rho_n)$, $`\mathrm{ct}_m=\mathrm{memo}\oplus\mathrm{str}`$ and $`g=H_g(\mathrm{ct}_m)`$. It starts Build, which signs now. The signature covers $cm$ (or $ac$) and $g$.

**Step 1, the ticket.** The sender takes the next unused $\mathrm{ctr}\in[0,256)$, computes Tk and sends $u$.

**Step 2, the tree.** The aggregator sets $\mathrm{salt}=H_s(C_u)$, where $C_u$ fixes all the tickets (Section C.6). It runs Pack and sends each sender its $(i,\mathrm{salt},x)$.

**Step 3, the product.** The sender stops unless all digits of $x$ lie in $[-64,63]$. It computes $P=\langle W,x\rangle\in R$, written as 256 signed 48-bit integers. It sends the commitment $C_P=(\mathrm{Inj}(\varkappa),P\oplus\mathrm{Prg}(\varkappa,\mathrm{salt}))$, of 1,632 bytes.

**Step 4, the challenge.** The aggregator computes $`\mathrm{pre}=H_y(\mathrm{salt},C_a,C_{P,0},\ldots,C_{P,N-1})`$, where $C_a$ fixes its own witness. It finds $\mathrm{nc}$ such that $\mathrm{seed}=H_x(\mathrm{pre},\mathrm{nc})$ begins with $\mathsf{w}$ zero bits, and sets $\mathsf{c}=E_x(\mathrm{seed})$. Each try at a lucky challenge thus costs about $2^{\mathsf{w}}$ hashes, which is what lets four points suffice. Each slot gets a digest

```math
\mathrm{dg}_i=F(C_{P,i},\mathrm{salt},x(\mathsf{c}),\varphi(u_i),\varpi(\mathsf{c}),i),
```

and $\mathrm{rt}$ is the root of the binary $F$-tree over these digests. The aggregator sends $\mathrm{seed}$, $U$ and the siblings on the path from leaf $i$.

**Step 5, the output.** The sender computes $\mathsf{c}$, $\mathrm{dg}$ and $\mathrm{rt}$ for itself, from $\mathrm{seed}$, $u$, $x$, $C_P$ and the siblings. The batch's *record* is $\mathrm{rec}=(\mathrm{salt},\mathrm{seed},\mathrm{rt},U)$, and $`\mathrm{id}=H_{\mathrm{id}}(\mathrm{rec})`$. With $(k,\mathrm{hint})=\mathrm{Quant}(\tau,P,\kappa)$ and $\Xi=(k,\mathrm{id},i,\mathrm{hint})$, the sender encrypts $\rho$ with the counter and value, and makes the tag:

```math
\mathrm{ct}=(\rho,\mathrm{ctr},v)\oplus H_K(\Xi),\qquad\mathrm{ctx}=(\mathrm{id},i,\mathrm{hint},\mathrm{ct},g,ac),
```

```math
a=(\bar{P},\Omega(W(\mathsf{c})),\varphi(u),\varpi(\mathsf{c}),cm,\mathrm{ctx}),\qquad\mathrm{tag}=\mathrm{Tag}(\varkappa,a).
```

It then gets $(\mathrm{tx},w_h)$ from Build and makes a proof $\pi$ for the relation $`\mathrm{Rel}_S`$ below.

The chain keeps $\mathrm{rec}$ once. For each output it keeps $\mathrm{hint}$, $\mathrm{ct}$, $`\mathrm{ct}_m`$, $\mathrm{tag}$, $ac$ and a 4-byte pointer, which names a block in a fixed window of recent blocks, a record and a slot. The tag replaces the note ciphertext's authentication tag.

A pass through steps 1 to 5 is an *attempt*, and a retry starts at step 1 with the same note and signature. Each $(\rho,\mathrm{ctr})$ must go through steps 1, 3 and 5 at most once, because a repeat can reveal the payee (Section H). So the counter lives in the memory of one running process, and is never restored. After a crash, a change of device or 256 attempts, the sender draws a new $\rho$ and signs again. To avoid paying twice, the new transaction must share an input with every transaction abandoned for this payment, since an aggregator can put a finished attempt on chain late. As $\rho$ is not derived from the wallet seed, the sender can recover its outgoing payments only from its own stored state.

### C.5 The sender's relation

The public input of $`\mathrm{Rel}_S`$ is $(\mathrm{dg},\mathrm{ctx},\mathrm{tag},\mathrm{tx})$. The witness holds $\varkappa,P,\mathrm{salt}$; field values $\tilde{W},\tilde{x},\tilde{\varphi}$; a table of powers $\widetilde{\mathrm{pw}}$ and a digest $\tilde{\gamma}$; and $pk,v,\rho_n,w_h$. Let $\tilde{\varpi}=F(\widetilde{\mathrm{pw}},\tilde{\gamma})$. There are three checks.

- **(S1) The witness opens the slot's digest.** $P$ has signed 48-bit coefficients, and $\mathrm{dg}=F((\mathrm{Inj}(\varkappa),P\oplus\mathrm{Prg}(\varkappa,\mathrm{salt})),\mathrm{salt},\tilde{x},\tilde{\varphi},\tilde{\varpi},i)$.
- **(S2) The product holds at each point.** For $t=1,\ldots,4$, with the modulus and powers read from $\widetilde{\mathrm{pw}}$, $`\sum_{a,a'<16}c_t^{16a}c_t^{a'}P_{16a+a'}\equiv\langle\tilde{W}_t,\tilde{x}_t\rangle\pmod{\ell_t}`$.
- **(S3) The tag and the transaction match.** With $(cm,ac)=\mathrm{Note}(pk,v;\rho_n)$, where $ac$ must be the one in $\mathrm{ctx}$, both $\mathrm{tag}=\mathrm{Tag}(\varkappa,(\bar{P},\Omega(\tilde{W}),\tilde{\varphi},\tilde{\varpi},cm,\mathrm{ctx}))$ and $\mathrm{Host}(\mathrm{tx},cm,ac,v,w_h)$ hold.

Nothing in the relation ties $\tilde{W}$ or $\varkappa$ to an address, since that is the payee's job. The witness holds none of $\tau,k,\rho$, and the relation evaluates no random oracle.

If a malicious aggregator could make the statement false for some payees only, then whether a proof appeared would say something about the payee. It cannot.

**Claim (the honest statement is true).** For all stored words and all aggregator messages that pass the range check, the sender's values satisfy (S1), (S2) and the tag equation. That check, the sender's only abort, reads $x$ alone.

*Proof.* Each coefficient of $P$ is a sum of $`256\,n_W`$ products of size below $64Q$, so its size is below $2^{45.6}$. (S2) holds because evaluation is a ring homomorphism. The rest repeats step 5. ∎

### C.6 Validity

A *submission* consists of a record, its *transient data* $`(C_u,C_a,\text{all }C_{P,i},\mathrm{nc})`$, and an output $`(i,\mathrm{hint},\mathrm{ct},\mathrm{ct}_m,ac,\mathrm{tag},\mathrm{tx},\mathrm{sig},\pi)`$. It is *valid* if it passes the following checks.

1. Recompute $\mathrm{salt}$, $\mathrm{pre}$, $\mathrm{seed}$ with its zero bits, $E_s(\mathrm{salt})$, $\mathsf{c}$ and $\varpi(\mathsf{c})$.
2. Check the packing in one of the two ways below, which gives every slot's $x(\mathsf{c})$ and $\varphi(u_i)$.
3. Recompute all $`\mathrm{dg}_i`$, $\mathrm{rt}$, $\mathrm{id}$, $g$ and $\mathrm{ctx}$, and compare the recomputed values with the record.
4. Verify $\pi$ on $`(\mathrm{dg}_i,\mathrm{ctx},\mathrm{tag},\mathrm{tx})`$. Also verify $\mathrm{sig}$ with $g$, though the theorems do not use this.

With **recomputed packing**, $C_u$ is the list of tickets and $C_a$ is empty. The validator runs Pack, compares $U$, and evaluates at $\mathsf{c}$.

With **proved packing**, the aggregator proves a relation $`\mathrm{Rel}_A`$ that checks its products at the same four points. $C_u$ commits to the tickets. $C_a$ commits to all digit vectors, and to one $\Pi\in R$ for each row of each product $D_jx_j$, with $D_j$ centered. The public input is $U$, the claimed values of all $x(\mathsf{c})$ and $\varphi(u_i)$, and three things that the validator computes: $E_s(\mathrm{salt})$, $\mathsf{c}$ and $D(\mathsf{c})$. The relation checks ranges (tickets in $[0,q_0)$, digits, and $|\Pi|\le 2^{43}$), every rounding step of Pack with $\Pi\bmod Q$ as the node, the claimed values, and $`\Pi(\mathsf{c})=\langle D_{\mathrm{row}}(\mathsf{c}),x(\mathsf{c})\rangle`$.

Consensus accepts at most one output per $(\mathrm{id},i)$, and none above the expiry height. Nothing in a record ties it to a block, so consensus also refuses a record whose $\mathrm{id}$ has appeared before. Validators therefore keep each record's 32-byte $\mathrm{id}$ until the expiry height, and its $\mathrm{rt}$ and one bit per slot while it is in the window. An output that lands after its record brings $`\mathrm{dg}_i`$ and its path to $\mathrm{rt}$.

The theorems have one set of public parameters. Where several sets are in use, as around an expiry, the record also names its set, which $U$ does not show, and $\mathrm{id}$ covers the name. The sender names the set of its payee's address, validators check the record and the expiry height under the named set, and a wallet tries only its addresses on that set, because Lemma 9 gives Pack only for the matrices that the validator used. Without the name, an aggregator could pack an honest ticket under the matrices of another set of the same shape. The output would be valid, but the identity of Lemma 1 would fail, and the payee could not decrypt it. The name takes a byte or so per record, too little to move the figures of Section G.

A wallet must know that an output is valid before decrypting it, and there are three settings in which it can find out.

- **Direct.** The wallet sees the transient data and $\pi$. Theorems 1–3 are proved in this setting. A slot then costs 84–88 kB, which must be kept for any wallet that recovers later.
- **Merged.** Blocks carry transactions without their proofs, under one *block proof* that merges them. A full node checks the record itself, and passes $`(\mathrm{dg}_i,\mathrm{ctx},\mathrm{tag},\mathrm{tx})`$ to that proof as public input. The block proof evaluates $O$ in a circuit.
- **Pruned.** A light, late or recovering wallet learns validity from a proof of the whole chain. That proof must also compute $`H_s,H_y,H_x,H_{\mathrm{id}},H_g,E_s`$ and, with proved packing, $O'$ and $D(\mathsf{c})$ in circuits. It can take the challenge as a hint, because $\varpi$ is in the tag (Proposition 8), so it needs no test for primes.

The small on-chain figures belong to the last two settings. In the merged setting they serve only nodes that checked the record when it passed. A later node needs the transient data, which is longer per slot than an ML-KEM ciphertext (Section G.5), or else the chain proof, which that section prices only in part. We treat the block proof and the chain proof as hypotheses: Theorems 1, 2(a)–(c) and 3 hold there under the ledger-extraction assumption of Corollary 7. A circuit that computes an oracle leaves the random-oracle model: [Barbara, Chiesa and Guan](https://eprint.iacr.org/2024/728) show that succinct arguments for computations that query the oracle do not exist in general, and [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) show how Fiat–Shamir can fail when the circuit can compute its concrete hash. So in these settings $`\varepsilon_{zk}`$ and the random-oracle steps of our proofs are heuristic too.

### C.7 Decryption

The payee computes the pad, decodes it to a key, and checks the tag.

**The pad** is $\pm\langle s_L,U\rangle$, as in the two-ticket example, now scaled to lie modulo 1 and corrected for the dither and for the means of the roundings and digits. Let

```math
\zeta_0=\frac{1}{q_0}\Big(z_0-\frac{q_0/p-1}{2}J\Big),\qquad\zeta_j=\frac{1}{Q}\Big(z_{j,\beta_j}-\frac{Q/p-1}{2}J\Big),\qquad\zeta_L=\frac{1}{Q}\Big(z_L-\frac{Q/p_U-1}{2}J\Big),
```

where $`1\le j<L`$. Then, modulo 1,

```math
\mathrm{pad}=\Big[(-1)^L\langle s_L,U/p_U\rangle-\sum_{j=0}^L(-1)^j\langle s_j,\zeta_j\rangle+\sum_{j=0}^{L-1}(-1)^j\frac{\langle f_j,J\rangle}{4Q}\Big]_{\kappa}.
```

The last sum depends only on the key and the slot. All terms are multiples of $2^{-26}$, so the pad can be computed exactly. A wallet may also approximate it, if its error is at most $2^{-14}$ per coefficient on every input.

**The decoder** is a Chase decoder: it tries both roundings at the two least reliable positions, and lets the syndrome correct one more. $\mathrm{Chase}(w,\varsigma)$ takes $w\in\mathbb{R}^{64}$ and $`\varsigma\in\mathbb{F}_2^7`$. Let $`\mathsf{h}_t`$ be an integer nearest to $w_t$, let $`\mathsf{h}'_t=\mathsf{h}_t\pm 1`$ be its neighbor on the side of $w_t$, and let $`a_t=1/2-|w_t-\mathsf{h}_t|`$. To *toggle* position $t$ is to swap $`\mathsf{h}_t`$ and $`\mathsf{h}'_t`$.

Let $t_1,t_2$ be two positions with the smallest $a_t$. For each subset of $`\{t_1,t_2\}`$, toggle it in $\mathsf{h}$ to get $y$. If $\mathrm{syn}(y)=\varsigma$, then $y$ is a candidate. If $`\mathrm{syn}(y)+\varsigma=\mathrm{col}_t`$, then $y$ with $t$ toggled is a candidate. The output is a candidate nearest to $w$ in Euclidean distance, or $\mathsf{h}$ if there is none.

**Decryption** $\mathrm{Dec}(\mathrm{rec},\mathrm{ctx},\mathrm{tag})$, for one address, rejects if the output lies above the expiry height. That test is public, and in the games the height is part of the submission. Otherwise Dec reads $\mathrm{hint}=(h,\varsigma)$ from $\mathrm{ctx}$, computes $`k'=\mathrm{Chase}(16\,\mathrm{pad}-h/4,\varsigma)\bmod 16`$, and returns $\mathrm{Chk}(k')$.

**The check** $\mathrm{Chk}(k)$ retraces the sender's steps. It needs the entry, but none of the lattice secrets.

1. Decrypt $(\rho,\mathrm{ctr},v)=\mathrm{ct}\oplus H_K(k,\mathrm{id},i,\mathrm{hint})$.
2. Compute $(cm,ac')=\mathrm{Note}(pk,v;\rho_n)$, with $\rho_n$ from $G_0(\rho)$, and $(u,\tau,\varkappa)=\mathrm{Tk}(\rho,\mathrm{ctr})$.
3. Form $a$ as the sender does in step 5, with $(\bar{\tau}-4k-h)\bmod 64$ in place of $\bar{P}$, the true $W$ of this address and slot, and the challenge of $\mathrm{rec}$. Call $(\varkappa,a)$ a *target* if $\mathrm{syn}(k)=\varsigma$ and $ac'=ac$.
4. Return $(\rho,v)$ if it is a target and $\mathrm{tag}=\mathrm{Tag}(\varkappa,a)$. Otherwise reject.

Dec has no state, and past the expiry test it does all its work on every input. It reads $g$ but not the memo, so a wallet may fetch the memo after accepting a valid output. It must never fetch on the strength of $ac'=ac$ alone (Section H).

## D. Security game

One game covers both secrecy and anonymity under chosen ciphertexts. Two addresses, numbered 0 and 1 and with distinct $pk$, are generated from uniform randomness before the attacker $\mathcal{A}$ starts. $\mathcal{A}$ gets the public parameters and both entries, and hence both addresses. A bit $\mu$ is drawn. $\mathcal{A}$ may then use all oracles and the following interfaces, in any interleaving.

- **The challenge payment, once.** $\mathcal{A}$ sends two tuples $`(d_{\iota},v_{\iota},\mathrm{in}_{\iota},\mathrm{memo}_{\iota},\mathrm{flag}_{\iota})`$ for $`\iota\in\{0,1\}`$, where $`d_{\iota}\in\{0,1\}`$ names the payee. The two must have equal leakage and memos of equal length. The challenger runs step 0 for tuple $\mu$. It returns $`cm^{*},ac^{*},\mathrm{ct}_m^{*},\mathrm{sig}`$ and, according to $`\mathrm{flag}_{\mu}`$, either $`K^{*}`$ or a uniform string.
- **Attempts, up to $n$.** $\mathcal{A}$ plays the aggregator in steps 1–5, and may stop at any step. In attempt $j$ it gets $`u_j^{*}`$ and $`C_{P,j}^{*}`$. Once step 5 has run, the attempt has an $(\mathrm{id},i)$ and a *pair* $`(\mathrm{ctx}_j^{*},\mathrm{tag}_j^{*})`$, which $\mathcal{A}$ also gets. For one string $\mathrm{aux}$ per attempt, $\mathcal{A}$ gets either Build's failure symbol, or $`\mathrm{tx}_j^{*}`$ and the proof $`\pi_j^{*}`$.
- **Decryption, $q_D$ calls.** $\mathcal{A}$ sends $`d\in\{0,1\}`$ and a submission. The answer is "invalid" if the submission is not valid, and "refused" if its $(\mathrm{ctx},\mathrm{tag})$ is the pair of an attempt. Otherwise it is the result of Dec for address $d$.

The advantage is $\mathrm{Adv}=|\Pr[\mathcal{A}\text{ outputs }\mu]-1/2|$. Equal $`d_{\iota}`$ gives secrecy, and different $`d_{\iota}`$ gives anonymity. The number $q\ge\max(q_D,64)$ bounds the 64-byte blocks in all parties' queries to the oracles of Section A, counting a repeated query once.

The decryption interface imposes no rule on order, fees or reuse of a slot, so the game covers forks of the chain whose proofs are valid. On a ledger, where each slot is used once, a refusal concerns just one output. The attacker does not see the comparison of $ac$, or Dec's running time, memory accesses and network traffic. The game also leaves out spending the challenge note, decrypting unvalidated data, challenge addresses that do not come from Gen, and the fetch of the entry.

Section F.1 extends Theorem 1 to several challenge payments in separate proofs. Two first contacts inside one proof are not covered. Deriving keys from wallet seeds as in Section C.1 adds one pseudorandom-function term per seed, and Corollary 6 treats many addresses.

## E. Lemmas

Lemmas 1–4 show that the payee decodes an honest sender's key. Lemmas 5 and 6 let the security proof replace the entry and the hint by uniform strings. Lemmas 7–12 concern the check that stands in for re-encryption, and the main one is Lemma 10.

### E.1 The payee decodes the right key

Fix an address, tickets, a salt and a slot $i$. Let $U$ and $x$ come from Pack, and let $`P^{*}=\langle W,x\rangle\in R`$ be the true product.

The tree adds noise in two ways. Each rounding leaves an error, which is multiplied by a key. Each header has noise $f_j$, which is multiplied by digits. Center the digits as $\xi_j=x_j+J/2$. The centered rounding errors are

```math
\varepsilon^{(0)}=-\frac{1}{q_0}\Big((y_0\bmod q_0/p)-\frac{q_0/p-1}{2}J\Big),\qquad\varepsilon^{(j)}=-\frac{1}{Q}\Big((y_{j,\beta_j}\bmod Q/p)-\frac{Q/p-1}{2}J\Big)
```

for $`1\le j<L`$, and $\varepsilon^{(L)}$ is the second expression with $y_L$ for $`y_{j,\beta_j}`$ and $p_U$ for $p$. The *tree noise* is the real vector

```math
\nu=\Big[\sum_{j=0}^L(-1)^j\langle s_j,\varepsilon^{(j)}\rangle+\sum_{j=0}^{L-1}(-1)^j\frac{\langle f_j,\xi_j\rangle}{2Q}\Big]_{\kappa}.
```

We bound three other errors in the worst case: the quantizer's rounding, the wallet's approximation of the pad, and the ticket's own noise. In that order, their bounds are the terms of

```math
B=2^{-6}+2^{-14}+(2n_0+1)/q_0.
```

A pair $(k,\mathrm{hint})$ is *well formed* if an honest sender could have made it. That is, there are ternary $r,e_1,e_2$ with $u_i=Ar+e_1\bmod q_0$ and $`(k,\mathrm{hint})=\mathrm{Quant}(\tau,P^{*},\kappa)`$ for $\tau=\langle b,r\rangle+e_2\bmod q_0$.

**Lemma 1 (telescoping).** For all tickets,

```math
\mathrm{pad}=\langle s_0,u_i\rangle/q_0-[P^{*}]_{\kappa}/(2Q)+\nu\bmod 1.
```

If $(k,(h,\varsigma))$ is well formed, then the wallet's value of $`16\,\mathrm{pad}-h/4`$ equals $\tilde{k}+\eta$, for an integer vector $\tilde{k}\equiv k\pmod{16}$ and a real vector $\eta$ with $|\eta_t|\le 16(|\nu_t|+B)$.

*Proof.* Let $\alpha_0=\langle s_0,\hat{u}\rangle/q_0$ and $`\alpha_j=\langle s_j,\mathrm{node}_j\rangle/Q`$, which are well defined modulo 1 because the keys are integral. We show that header $j$ contributes $`\alpha_{j+1}+\alpha_j`$, up to known terms and noise.

Let $`\mathrm{top}_0=\lfloor y_0\,p/q_0\rfloor`$ and $`\mathrm{top}_j=\lfloor y_{j,\beta_j}p/Q\rfloor`$ be the rounded nodes on the path. By the definitions, modulo 1,

```math
\frac{\mathrm{top}_0}{p}=\frac{\hat{u}}{q_0}+\zeta_0+\varepsilon^{(0)},\qquad\frac{\mathrm{top}_j}{p}=\frac{\mathrm{node}_j}{Q}+\zeta_j+\varepsilon^{(j)},\qquad\frac{U}{p_U}=\frac{\mathrm{node}_L}{Q}+\zeta_L+\varepsilon^{(L)}.
```

The digits satisfy $`\langle\Gamma_j,x_j\rangle\equiv\langle s_j,\mathrm{top}_j\rangle\pmod{p}`$ and $`\langle D_j^Ts_{j+1},x_j\rangle\equiv\langle s_{j+1},\mathrm{node}_{j+1}\rangle\pmod{Q}`$. Hence

```math
\frac{(-1)^j\langle W_j,x_j\rangle}{2Q}=\alpha_{j+1}+\alpha_j+\langle s_j,\zeta_j\rangle+\langle s_j,\varepsilon^{(j)}\rangle+\frac{\langle f_j,\xi_j\rangle}{2Q}-\frac{\langle f_j,J\rangle}{4Q}\bmod 1.
```

Multiply by $(-1)^j$ and sum over $`j<L`$. The $\alpha$ terms telescope to $\alpha_0-(-1)^L\alpha_L$. Since $\langle s_L,U/p_U-\zeta_L\rangle=\alpha_L+\langle s_L,\varepsilon^{(L)}\rangle$, adding the pad cancels $\alpha_L$, all $\zeta_j$ terms and all $J$ terms. What remains is $`\mathrm{pad}+[P^{*}]_{\kappa}/(2Q)=[\alpha_0]_{\kappa}+\nu`$. As $s_0$ is over $R'$, we have $`[\alpha_0]_{\kappa}=\langle s_0,u_i\rangle/q_0`$.

For a well-formed pair, $\langle s_0,u_i\rangle\equiv\tau+\lambda\pmod{q_0}$ with $\lambda=\langle s_0,e_1\rangle-\langle e_0,r\rangle-e_2$. All factors are ternary, so each coefficient of $\lambda$ has size at most $2n_0+1$. As $2Q=2^{25}$, the quantizer's two roundings give $\tau/q_0=(\bar{\tau}+\vartheta_1)/64$ and $`[P^{*}]_{\kappa}/(2Q)=(\bar{P}^{*}+\vartheta_2)/64\bmod 1`$, with $\vartheta_1,\vartheta_2\in[0,1)^{64}$. So $\mathrm{pad}=V/64+\nu+\lambda/q_0+\vartheta\bmod 1$, where $\vartheta=(\vartheta_1-\vartheta_2)/64$ has $`|\vartheta_t|<2^{-6}`$. Add the wallet's error, multiply by 16 and use $V/4=k+h/4$. ∎

So we need $\nu$ to be small, although an attacker may have chosen every ticket. The dither takes the tickets out of the question.

**Lemma 2 (dither).** Let the tickets and keys have any joint distribution, and let $`z=(z_0,z_{1,0},\ldots,z_L)`$ be uniform and independent of them. For each slot, all coefficients of $`\xi_0,\ldots,\xi_{L-1},\varepsilon^{(0)},\ldots,\varepsilon^{(L)}`$ are mutually independent, independent of keys and tickets, and uniform on their centered grids.

*Proof.* Fix the tickets, and let $`y=(y_0,y_{1,0},y_{1,1},\ldots,y_L)`$ be the dithered values in the groups above the slot. We can recover $z$ from $y$ one level at a time. First $y_0$ gives $z_0$. All level-$`j`$ nodes are functions of the dithers below level $j$, so by induction $`y_{j,\beta}`$ gives $`z_{j,\beta}`$. Thus $z\mapsto y$ is an injection from a finite set to itself, and $y$ is uniform for every value of tickets and keys. Finally, division with remainder and dig are bijections onto product sets. ∎

Plain rounding would need the noise $\eta$ to stay below $1/2$ in every position. With the syndrome, one position can be off by almost 1 if the others are close, because a wrong candidate must differ from the right one in at least four places.

**Lemma 3 (decoder).** Let $w=\tilde{k}+\eta$ with $\tilde{k}$ integral and $\mathrm{syn}(\tilde{k})=\varsigma$. If every $`|\eta_t|<1`$ and any four of the $|\eta_t|$ sum to less than 2, then $\mathrm{Chase}(w,\varsigma)=\tilde{k}$, however ties are broken.

*Proof.* First we show that $\tilde{k}$ is a candidate. An integer at distance below 1 from $w_t$ is $`\mathsf{h}_t`$ or $`\mathsf{h}'_t`$, which lie at distances $1/2-a_t$ and $1/2+a_t$. Let $`T=\{t:\tilde{k}_t=\mathsf{h}'_t\}`$ be the positions that round the wrong way. If $T$ held two positions $t_3,t_4$ outside $`\{t_1,t_2\}`$, the four together would have $`\sum|\eta_t|\ge 2+a_{t_3}+a_{t_4}-a_{t_1}-a_{t_2}\ge 2`$, which is excluded. So toggling $`T\cap\{t_1,t_2\}`$ gives a $y$ that equals $\tilde{k}$ or differs from it at one position $t$. Then $\mathrm{syn}(y)+\varsigma$ is 0 or $`\mathrm{col}_t`$. The columns are distinct and nonzero, so $\tilde{k}$ is a candidate.

Now let $y'$ be another candidate, and $T'$ the set where it differs from $\tilde{k}$. The two differ by $\pm 1$ there and have equal syndromes, so $|T'|\ge 4$. On $T'$ we have $`|w_t-y'_t|=1-|\eta_t|`$, so $`\Vert w-y'\Vert^2-\Vert w-\tilde{k}\Vert^2=\sum_{T'}(1-2|\eta_t|)`$. If this were at most 0, the mean of $|\eta_t|$ on $T'$ would be at least $1/2$, and the four largest would sum to at least 2. So $\tilde{k}$ is strictly nearest. ∎

Call the slot *noisy* for the address if some $|\nu_t|$ is at least $T_1=1/16-B$, or some four of the $|\nu_t|$ sum to at least $T_4=1/8-4B$. By Lemmas 1 and 3, on a slot that is not noisy Dec computes $k'=k$ for every well-formed $(k,\mathrm{hint})$. This holds whatever $r,e_1,e_2$ are and whenever they were chosen.

It remains to show that noisy slots are rare. The four $\nu_t$ are coefficients of the same ring products, so we cannot treat them as independent. Instead we write their sum as a single coefficient of a product.

**Lemma 4 (tail).** In the setting of Lemma 2, with keys from Gen, a fixed slot is noisy with probability at most

```math
\delta=16\binom{64}{4}\min_{\theta}e^{-\theta T_4}\prod_{l=1}^3(1-16\theta^2c_l)^{-n_l/8}+128\min_{\theta}e^{-\theta T_1}\prod_{l=1}^3(1-\theta^2c_l)^{-n_l/2}.
```

The minima are over $\theta>0$ for which the brackets are positive. The three factors come from the headers' noise, the roundings below the root, and the rounding of the root:

```math
(n_1,c_1)=\Big(256n_W,\ \frac{64}{3}\cdot\frac{128^2}{12}\cdot\frac{1}{4Q^2}\Big),\quad(n_2,c_2)=\Big(n_0+1536(L-1),\ \frac{1}{24p^2}\Big),\quad(n_3,c_3)=\Big(1536,\ \frac{1}{24p_U^2}\Big).
```

*Proof.* This is a Chernoff bound, in which we average first over the dither and then over the keys. Say that a real variable $Z$ has *proxy* $\mathrm{pv}$ if $\mathbb{E}e^{\theta Z}\le e^{\theta^2\mathrm{pv}/2}$ for all real $\theta$, as a Gaussian of variance $\mathrm{pv}$ does.

(i) *The proxies.* A centered uniform variable on $m$ points of spacing $\Delta$ has proxy $m^2\Delta^2/12$. Indeed, with $a=m\theta\Delta/2$,

```math
\mathbb{E}e^{\theta Z}=\frac{\sinh(m\theta\Delta/2)}{m\sinh(\theta\Delta/2)}\le\frac{\sinh a}{a}\le e^{a^2/6},
```

because $\sinh t\ge t$ for $t\ge 0$ and, term by term, $(2n+1)!\ge 6^nn!$. The proxy is $128^2/12$ for $\xi_j$, $1/(12p^2)$ for $\varepsilon^{(j)}$ with $`j<L`$, $1/(12p_U^2)$ for $\varepsilon^{(L)}$, and $64/3$ for $f_j$. CBD has $\mathbb{E}e^{\theta Z}=\cosh^2(\theta/2)\le e^{\theta^2/4}$, so its proxy is $1/2$. The coefficients of $`s_0,\ldots,s_L,f_0,\ldots,f_{L-1}`$ are independent, because $\psi_j=(w_j+\varrho_j)\bmod 8$ is uniform given all secrets.

(ii) *The average over the dither.* Fix four positions and four signs, and let $Z=\sum\pm\nu_t$ and $\alpha=\sum\pm X^{-(4t+\kappa)}$. Each product in $\nu$ pairs a key element $\mathsf{k}$, from some $s_j$ or $f_j/(2Q)$, with a uniform element $\mathsf{u}$, from $\varepsilon^{(j)}$ or $\xi_j$. Each element occurs in one pair, and $Z$ is a signed sum of the constant coefficients of the $\alpha\mathsf{ku}$. Such a coefficient is a linear form in $\mathsf{u}$ of norm $\Vert\alpha\mathsf{k}\Vert$. So by Lemma 2, given the keys, $`\mathbb{E}e^{\theta Z}\le\prod\exp(\theta^2\mathrm{pv}_{\mathsf{u}}\Vert\alpha\mathsf{k}\Vert^2/2)`$.

(iii) *The average over one key element.* Let $\mathsf{k}$ have $n$ independent coefficients of proxy $`\mathrm{pv}_{\mathsf{k}}`$. Here $n=256$, or $n=64$ for the elements of $s_0$. Let $`M_{\alpha}`$ be the matrix of $\mathsf{k}\mapsto\alpha\mathsf{k}$. A standard Gaussian vector $\mathsf{g}$ makes the exponent linear in $\mathsf{k}$: for real $a$,

```math
\mathbb{E}\exp\Big(\frac{a^2}{2}\Vert M_{\alpha}\mathsf{k}\Vert^2\Big)=\mathbb{E}\exp(a\,\mathsf{g}^TM_{\alpha}\mathsf{k})\le\mathbb{E}\exp\Big(\frac{a^2\mathrm{pv}_{\mathsf{k}}}{2}\Vert M_{\alpha}^T\mathsf{g}\Vert^2\Big)=\prod_{\chi}(1-a^2\mathrm{pv}_{\mathsf{k}}\chi)^{-1/2},
```

over the $n$ eigenvalues $\chi$ of $`M_{\alpha}^TM_{\alpha}`$. Multiplication by a monomial is an isometry, so $\chi\le 16$. Every column of $`M_{\alpha}`$ has four entries $\pm 1$, so $\sum\chi=4n$. Put $`c=\theta^2\mathrm{pv}_{\mathsf{u}}\mathrm{pv}_{\mathsf{k}}`$. The function $\chi\mapsto-\frac{1}{2}\ln(1-c\chi)$ is convex and zero at 0, so on $[0,16]$ it is at most $\chi/16$ times its value at 16. This element's factor in (ii) therefore averages to at most $(1-16c)^{-n/8}$.

(iv) *The union bound.* The key elements are independent, so their bounds multiply to the first product in $\delta$. Markov's inequality and a union over the $16\binom{64}{4}$ choices of positions and signs give the first term. For a single position, $\alpha$ is a signed monomial, all $\chi$ equal 1, and there are 128 choices. ∎

[Lean](../../lean/delivery/ticket-kem) proves steps of these four lemmas. `tk_identity` is the telescoping identity of Lemma 1 over any module, before the centering and the quantizer, and `slices` shows that our rings meet its hypotheses. `pack_uniform` is the uniformity in Lemma 2, for a tree of this shape with any maps between its levels. `chase_failure_hamming` is Lemma 3. In Lemma 4, `mgf_unif` gives the proxy in step (i) for uniform variables on power-of-two grids, and `pack_mgf` the average in step (ii) for a linear form with fixed coefficients. The rest of this page is proved on paper.

### E.2 The entry and the hint look uniform

The headers encrypt each key under keys of the next level, and nothing encrypts the keys of the last level. So we can replace the headers by uniform values from the last level down.

**Lemma 5 (entry).** Given the public parameters and the oracle $E_t$, the pair $(b,\text{all }\mathrm{st})$ of one address can be distinguished from uniform with advantage at most $(N/2-1)\varepsilon_1+\varepsilon_0$.

*Proof.* First we turn a header's rounding into LWE noise. Let $`\bar{w}=8\,\mathrm{st}-\varrho\bmod Q`$. Then $\bar{w}=w-\psi\bmod Q$, with $\psi$ uniform on $`\{0,\ldots,7\}`$ and independent of $w$. Conversely, $\varrho=-\bar{w}\bmod 8$ and $\mathrm{st}=((\bar{w}+\varrho)\bmod Q)/8$, and this is a bijection $`\mathbb{Z}_Q\to[0,8)\times[0,Q/8)`$. So, with no change of distribution, Gen may draw $\psi$, set $\bar{w}=w-\psi$, and define $E_t(\mathrm{nonce})$ and $\mathrm{st}$ from $\bar{w}$. A uniform $\bar{w}$ gives uniform and independent $\varrho$ and $\mathrm{st}$.

Now replace the $\bar{w}$ by uniform values one header at a time, from level $L-1$ down to level 0. When we reach header $`(j,\beta_{\le j})`$, its key $`s_{j+1,\beta_{\le j}}`$ occurs nowhere else, because any headers that carry it in $\Gamma$ are at level $j+1$ and already uniform. The reduction sets $D_j$ to its challenge matrix, adds $(Q/p)\Gamma_j$ to its challenge vector, and draws everything else itself. At the end $s_0$ occurs only in $b$, which costs $\varepsilon_0$. ∎

The product $P$ would identify the payee, and the hint is computed from it. A uniform $\tau$ hides it perfectly.

**Lemma 6 (exact uniformity).** If $\tau$ is uniform on $[0,q_0)^{64}$ and independent of $(P,\kappa)$, then $(k^{\circ},\mathrm{hint})$ is uniform on $249+135$ bits and independent of $(P,\kappa)$.

*Proof.* As 64 divides $q_0$, $\bar{\tau}$ is uniform on $[0,64)^{64}$. So $V$ is uniform for every fixed $(P,\kappa)$. The maps $V\mapsto(k,h)$ and $k\mapsto(k^{\circ},\mathrm{syn}(k))$ are bijections. ∎

### E.3 A valid, accepted output is well formed

A nonzero polynomial with small coefficients cannot vanish at many of our points, because each such point contributes a factor of at least $2^{41}$ to its algebraic norm.

**Lemma 7 (test points).** Let $`\epsilon_{pt}=(324/|\mathcal{P}|)^4`$, and let the challenge $\mathsf{c}$ be uniform.

- (a) A nonzero $f\in R$ with coefficients below $2^{48}$ in absolute value has $f(\mathsf{c})=0$ with probability at most $`\epsilon_{pt}`$.
- (b) For tickets $u\ne u'$ with coefficients in $[0,q_0)$, $`\Pr[\varphi(u)=\varphi(u')]\le\epsilon_{pt}`$.

*Proof.* (a) Multiplication by $f$ on $R\cong\mathbb{Z}^{256}$ has a matrix whose columns have norm $\Vert f\Vert$. It is injective, because $X^{256}+1$ is irreducible over $\mathbb{Q}$. So $R/fR$ is finite, and by Hadamard's inequality its size is $`|\det|\le\Vert f\Vert^{256}<2^{52\cdot 256}`$. Distinct points have distinct kernels, which are maximal ideals. If $f$ vanishes at $m$ points, the Chinese remainder theorem maps $R/fR$ onto a product of $m$ fields of size at least $2^{41}$. So $`m<13312/41<325`$. The four points are independent.

(b) Some element $f$ of $u-u'$ is nonzero. As an element of $R$ it has at most 64 nonzero coefficients, each below $q_0\le 2^{22}$ in absolute value, so $`\Vert f\Vert<8\cdot 2^{22}=2^{25}`$. By the argument of (a) it vanishes at fewer than $`25\cdot 256/41<157`$ points. At any other point $\langle\gamma_t,(u-u')(c_t)\rangle$ is uniform. So each $t$ passes with probability at most $`156/|\mathcal{P}|+2^{-41}<324/|\mathcal{P}|`$. ∎

We now collect everything that can go wrong by luck. Consider any experiment in which two addresses come from Gen and all honest proofs are real, which tests the validity of at most $q_D$ submissions and runs Chk at most $q$ times on each. The attacker may be given all secret keys and all witnesses.

A few conventions fix the order of events. The *answers* are the outputs of $`H_s,H_y,H_x,H_{\mathrm{id}},H_g`$ and the $\varkappa$ part of $G$. The experiment at once queries $E_s$ on each fresh answer of $H_s$, and $E_x$ on each fresh answer of $H_x$. The commitments $C_u$ and $C_a$ are marked when they first appear in a query to $H_s$ or $H_y$, before the answer is drawn. The *tickets of* an $H_s$ query are $C_u$ with recomputed packing, and $`\mathrm{val}_1(C_u)`$ with proved packing.

- **$`\mathrm{Bad}_H`$, a coincidence in the oracles.** Any of the following occurs.
  - The two nonces or the two addresses are equal.
  - A fresh answer equals an earlier answer.
  - A fresh answer of an $H$ oracle equals a *digest field* of the same or an earlier query. These fields are $\mathrm{salt}$ in $H_y$, $\mathrm{pre}$ in $H_x$, and the argument of $E_s$ or $E_x$.
  - A fresh $\varkappa$ has $\mathrm{Inj}(\varkappa)$ equal to the first part of a $C_P$ in an earlier $H_y$ query.
- **$`\mathrm{Bad}_{ext}`$, a failed extraction.** Extraction fails for a valid submission.
- **$`\mathrm{Bad}_{tag}`$, a tag with two inputs.** For a valid submission, $\mathrm{Chk}(k)$ accepts with target $(\varkappa,a)$, and the extracted input of Tag in (S3) is different. Here $k$ is the value of Dec or of an honest sender, or any value on which the experiment runs Chk.
- **$`\mathrm{Bad}_{cr}`$, a collision.** A collision of $F$ occurs among extracted witnesses and honest computations, including those runs of Chk that accept.
- **$`\mathrm{Bad}_s`$, a noisy salt.** For a fresh $H_s$ query whose answer was new to $E_s$, some slot is noisy for one of the addresses.
- **$`\mathrm{Bad}_x`$, a lucky challenge.** A fresh $H_x$ query has an answer that begins with $\mathsf{w}$ zeros and was new to $E_x$. Its $\mathrm{pre}$ is the answer of one earlier $H_y$ query, whose $\mathrm{salt}$ is the answer of one earlier $H_s$ query. These queries fix the tickets and commitments, and the resulting challenge misses an error of either kind below.
  - *A sender's error.* For some slot $i$, exactly one earlier $G$ query has $\mathrm{Inj}(\varkappa)$ equal to the first part of $`C_{P,i}`$, and it is for exactly one of the two addresses. Let $u'$ be the ticket of that query, $`P^{*}`$ the true product for that address, and $P$ the second part of $`C_{P,i}`$ unmasked with $\mathrm{Prg}(\varkappa,\mathrm{salt})$. The error is missed if $`(P,u_i)\ne(P^{*},u')`$, but $`P(\mathsf{c})=P^{*}(\mathsf{c})`$ and $\varphi(u_i)=\varphi(u')$.
  - *The aggregator's error,* with proved packing. Here $`\mathrm{val}_2(C_a)`$ is in range, and the differences $`\Pi-\langle D_{\mathrm{row}},x\rangle`$ all vanish at $\mathsf{c}$ without all being zero.

Let Bad be the union of these six events. The last two give the *failure term* per query,

```math
\epsilon_N=2N\delta+2^{-\mathsf{w}}(N+1)\epsilon_{pt}.
```

**Lemma 8 (bad events).** $`\Pr[\mathrm{Bad}]\le\varepsilon_{ext}+\varepsilon_{cr}+\varepsilon_{tag}+q\,\epsilon_N+3q^2/2^{256}`$.

*Proof.* There are at most $q$ answers and $q$ digest fields, since the immediate queries to $E_s$ and $E_x$ add only fields that are earlier answers. There are at most $q$ strings $C_P$, each with at most one preimage under Inj. So a fresh answer has at most $2q$ values to avoid. Equal nonces have probability $2^{-256}$. So do equal addresses under distinct nonces, as the entries are then distinct inputs of $H_r$, drawn without it. Hence $`\Pr[\mathrm{Bad}_H]\le(2+2q^2)2^{-256}`$.

The whole experiment, honest provers included, is one machine for extraction, and running the extractors gives the collision finder. Running them and then Chk, on each $k$ named in $`\mathrm{Bad}_{tag}`$, gives the machine for $`\varepsilon_{tag}`$, as the extracted input ends in the public $\mathrm{ctx}$.

For $`\mathrm{Bad}_s`$, draw in advance an independent value of $E_s$ for each index $t\le q$, and use it if the $t$-th query qualifies. That query's tickets and the keys are independent of this value, and the keys keep their distribution. So Lemma 4 gives $2N\delta$ per index.

For $`\mathrm{Bad}_x`$, a fresh answer of $H_x$ has its zeros with probability $2^{-\mathsf{w}}$. The challenge is then uniform and independent of $`P,P^{*},u_i,u'`$ and $`\mathrm{val}_2(C_a)`$, which were fixed before. A sender's difference $`P-P^{*}`$ has coefficients below $2^{47}+2^{45.6}$, and the aggregator's have coefficients below $2^{43}+2^{42.6}$. By Lemma 7, each slot costs $`\epsilon_{pt}`$, and so does the aggregator's first nonzero difference. ∎

Outside Bad, the three pieces of the check fit together. The validator's piece comes first.

**Lemma 9 (validity gives Pack).** Outside Bad, a valid submission has $H_s,H_y,H_x$ queries as described in $`\mathrm{Bad}_s`$ and $`\mathrm{Bad}_x`$. Moreover, $U$ and the values used for $x(\mathsf{c})$ and $\varphi(u_i)$ are those of Pack on the tickets of that $H_s$ query.

*Proof.* The validator makes these queries, so they occur. Outside $`\mathrm{Bad}_H`$, a query whose answer is a digest field of another came first, and is the only one with that answer. This gives the order, and makes the answers new to $E_s$ and $E_x$. With recomputed packing, the rest is the validator's check. With proved packing, $`\mathrm{Rel}_A`$ holds for the marked values, so outside $`\mathrm{Bad}_x`$ every $\Pi$ is the exact product. By induction on the level, the rounding checks make the digits, the nodes and $U$ those of Pack. ∎

The next lemma gives what re-encryption gives ML-KEM. On a valid submission, a key that passes Chk, which uses no lattice secret, is the key that the payee's secrets would decode.

**Lemma 10 (split check).** Outside Bad, let a submission be valid, and let $\mathrm{Chk}(k)$ accept for one of the two addresses, with $k$ as in $`\mathrm{Bad}_{tag}`$.

- (a) The extracted input of Tag is Chk's target, $\mathrm{Inj}(\varkappa)$ is the first part of $`C_{P,i}`$, and the extracted witness satisfies Host for Chk's $cm$.
- (b) If Chk's input to $G$ was queried before this run of Chk, then $(k,\mathrm{hint})$ is well formed and Dec computes $k'=k$.

*Proof.* (a) The extracted witness satisfies $`\mathrm{Rel}_S`$. The tag ties it to the payee's values. Let $(u',\tau')$ be Chk's values of Tk. Outside $`\mathrm{Bad}_{tag}`$ the witness has Chk's $\varkappa$ and $cm$, with $\bar{P}=(\bar{\tau}'-4k-h)\bmod 64$, $\Omega(\tilde{W})=\Omega(W(\mathsf{c}))$ and $\tilde{\varphi}=\varphi(u')$. Outside $`\mathrm{Bad}_{cr}`$, going down the chain $\Omega$ gives $\tilde{W}=W(\mathsf{c})$.

The digest ties the witness to the validator's values. Outside $`\mathrm{Bad}_{cr}`$, (S1) hashes the same input as the validator's $`\mathrm{dg}_i`$. So it has the same $`C_{P,i}`$ and salt, and $\tilde{x}=x(\mathsf{c})$, $\tilde{\varphi}=\varphi(u_i)$ and $\widetilde{\mathrm{pw}}=\mathrm{pw}(\mathsf{c})$.

(b) Outside $`\mathrm{Bad}_H`$ the $G$ query came before the $H_y$ query. It is the only one with this $\varkappa$, and hence with this $\mathrm{Inj}(\varkappa)$. So the witness's $P$ is the unmasked value in $`\mathrm{Bad}_x`$. By (S2) and Lemma 9, $`P(\mathsf{c})=\langle W(\mathsf{c}),x(\mathsf{c})\rangle=P^{*}(\mathsf{c})`$, and by (a), $\varphi(u_i)=\varphi(u')$. Outside $`\mathrm{Bad}_x`$, it follows that $`P=P^{*}`$ and $u_i=u'$.

Therefore $`4k+h=(\bar{\tau}'-\bar{P}^{*})\bmod 64`$. A target also has $\mathrm{syn}(k)=\varsigma$, so $`(k,\mathrm{hint})=\mathrm{Quant}(\tau',P^{*},\kappa)`$. As the randomness from $G$ is ternary, the pair is well formed. Outside $`\mathrm{Bad}_s`$ the slot is not noisy, so $k'=k$. ∎

We also need to know that the slot of an honest attempt cannot be refilled with another commitment.

**Lemma 11 (slots of honest attempts).** Outside $`\mathrm{Bad}_H`$ and $`\mathrm{Bad}_{cr}`$:

- (a) a valid submission with the $(\mathrm{id},i)$ of an honest attempt has that attempt's record and $C_P$;
- (b) attempts with distinct inputs to $G$ have distinct $(\mathrm{id},i)$.

*Proof.* Equal $\mathrm{id}$ gives equal records, and hence equal $\mathrm{rt}$. Two paths from position $i$ to one root start at the same $\mathrm{dg}$, and equal $\mathrm{dg}$ gives equal $C_P$. Distinct inputs to $G$ have distinct $\varkappa$, and hence distinct $\mathrm{Inj}(\varkappa)$. ∎

Last, why might 128 bits of tag be enough, when a collision takes only $2^{64}$ evaluations? The commitment $ac$ leaves each context a single target, so a cheating sender faces a second-preimage search. The next lemma shows this for a random function. It is only evidence for the assumption of Section B, because the sender's circuit evaluates Tag.

**Lemma 12 (short tag, idealized).** Let Tag be a random function with 128-bit output, independent of $F$ on other domains. Let it be evaluated on $q_F$ inputs in all, including those of the final check, and let the addresses have distinct $pk$. Then $`\varepsilon_{tag}\le q_F2^{-128}+\varepsilon_{bind}+4(q+q_F)^22^{-256}`$.

*Proof.* We test each input $(\varkappa,a)$ when it is first evaluated. Look up an earlier query $(\mathrm{addr},\rho,\mathrm{ctr})$ to $G$, for one of the addresses, that gave this $\varkappa$, and an earlier query $\mathrm{rec}$ to $`H_{\mathrm{id}}`$ that gave the $\mathrm{id}$ in $\mathrm{ctx}$. If both exist, compute $\tau$ and read $k$ from $(\bar{\tau}-\bar{P})\bmod 64$, where $\bar{P}$ is the first field of $a$. Call the input *recognized* if it is the target of $\mathrm{Chk}(k)$. These tests add at most $q_F$ queries to each oracle, and do not read Tag.

Let $q'=q+q_F$. We exclude three kinds of coincidence, at a total cost of at most $4q^{\prime 2}2^{-256}$:

- a collision among the $\varkappa$, the $\rho_n$, the first 256 bits of $H_K$ or the ids, with at most $q^{\prime 2}/2$ pairs each;
- a fresh $\varkappa$ or $\mathrm{id}$ that equals a field of an earlier input of Tag, with at most $q'q_F$ pairs each;
- equal addresses, with at most $q^2/2$ pairs, as the entries differ in $pk$ and Gen queried $H_r$ on each.

Now the winning target was recognized when first evaluated. Its queries to $G$ and $`H_{\mathrm{id}}`$ came earlier, they are the only matches, and the test finds the same $k$. Two recognized inputs with one $\mathrm{ctx}$ both open $ac$, so unless binding fails they have equal $(pk,v,\rho_n)$. They then have one address, one $\rho$, one $k$ (as $\mathrm{ct}$ is shared) and one record, and so they are equal. Pair every other input with the first recognized input of its $\mathrm{ctx}$. There are at most $q_F$ pairs. Each is fixed before its later value is drawn, and collides with probability $2^{-128}$. ∎

Our reductions run Chk many times per decryption call, but need Tag only on a target. Barring these coincidences and a failure of binding, a context has at most one target, so the runs add at most one input per call to $q_F$. A hash evaluation goes to Tag or to $H_s,H_x$, but not to both. So in these terms the short-tag variant loses at most $\max(2^{-128},\epsilon_N)=2^{-128}$ per evaluation.

## F. Theorems

### F.1 Secrecy and anonymity

**Theorem 1 (secrecy and anonymity).** In the game of Section D, with recomputed or proved packing,

```math
\mathrm{Adv}\le\varepsilon_{ext}+\varepsilon_{zk}+\varepsilon_{host}+\varepsilon_F+(N-2)\varepsilon_1+(n+2)\varepsilon_0+q\,\epsilon_N+q_D2^{-\lambda_t}+9q^22^{-256},
```

where $`\varepsilon_F=\varepsilon_{cr}+\varepsilon_{tag}+n\,\varepsilon_{prf}+\varepsilon_{hide}`$. For $\lambda_t=256$ we have $`\varepsilon_{tag}=0`$, and the last term also covers $q_D2^{-256}$.

The main step is to answer decryption calls without the lattice secrets. As in proofs of the Fujisaki–Okamoto transform, the challenger looks for the key among the attacker's oracle queries, and Lemma 10 lets it recognize the right one. The remaining games then replace the challenge payment, piece by piece, with values that do not depend on $\mu$.

*Proof.* Let win be the event that $\mathcal{A}$ outputs $\mu$. By flipping the output, assume $\Pr[\mathrm{win}]\ge 1/2$. A star marks the challenge payment's values, so its payee is $`d^{*}=d_{\mu}`$. A *call* is a decryption call, and $\lceil s\rceil$ is the first 256 bits of $s$. We carry two events through the games, and both can be decided without lattice secrets.

The event $`E_{\rho}`$ says that $\mathcal{A}$ has hit on the payment seed. It occurs if $`\rho^{*}`$ equals

1. the $\rho$ of a query of $\mathcal{A}$ to $G$ or $G_0$; or
2. $\lceil\mathrm{ct}\oplus H_K(\Xi)\rceil$, for a call and a query $\Xi$ of $\mathcal{A}$; or
3. $`\rho\oplus\lceil\mathrm{ct}\oplus\mathrm{ct}_j^{*}\rceil`$, for a call with the $(\mathrm{id},i)$ of attempt $j$ and the $\rho$ of a query of $\mathcal{A}$ to $G$.

The event $E_F$ says that $\mathcal{A}$ has forged a tag for an honest slot. It occurs if an unrefused call has the $(\mathrm{id},i)$ of attempt $j$ and $`\mathrm{tag}=\mathrm{Tag}(\varkappa_j^{*},a')`$. Here $a'$ is $`a_j^{*}`$ with two changes. It has the call's $\mathrm{ctx}$, and its $cm$ is the commitment for $`\rho_n^{*}`$ and the value $v'$, which is $`v_{\mu}`$ xored with the value part of $`\mathrm{ct}\oplus\mathrm{ct}_j^{*}`$. Then $`a'\ne a_j^{*}`$, since otherwise the call would be refused.

**Game 1: decrypt without the secrets.** We replace Dec by a procedure Sim. The expiry test is public and stays in front, here and in Theorem 3. Sim takes the queries $\Xi=(k,\mathrm{id},i,\mathrm{hint})$ of $\mathcal{A}$ to $H_K$ that have the call's id, slot and hint. Each decrypts $\mathrm{ct}$ to some $(\rho,\mathrm{ctr})$, and Sim keeps those for which $\mathcal{A}$ has sent $`(\mathrm{addr}_d,\rho,\mathrm{ctr})`$ to $G$. It returns the first accepting $\mathrm{Chk}(k)$ among them, and rejects if there is none. The validator's queries to $H_s$ and $H_y$ count in $q$, so this takes at most $q-2$ runs of Chk per call. With the keys of Dec and of an honest sender, our analysis stays within the $q$ runs that Section B and Lemma 8 allow. The game also stops, with a random output, if the two nonces are equal or two attempts reach the same $(\mathrm{id},i)$.

Run the real game and Game 1 on the same randomness and oracle tables. They agree until the stop, or until a call on which Dec and Sim differ. So we ask, in Game 1, what Dec would have returned. Let $\Xi'$ and $`\Upsilon'=(\mathrm{addr}_d,\rho',\mathrm{ctr}')`$ be its inputs to $H_K$ and $G$. An input is *unread* if neither $\mathcal{A}$ nor the challenger has queried it so far; Sim reads no new values of $H_K$ or $G$.

Let $`\mathrm{Bad}_U`$ be the event that, at some call, either $\Xi'$ is unread and $\Upsilon'$ is not, or $\Upsilon'$ is unread and its $\mathrm{Inj}(\varkappa)$ is the first part of $`C_{P,i}`$. The values at unread inputs are uniform given the keys and the view, so $`\Pr[\mathrm{Bad}_U]\le q_D(q+1)2^{-256}`$.

Work outside Bad, $`\mathrm{Bad}_U`$, $`E_{\rho}`$ and $E_F$. The stop does not occur, by the definition of $`\mathrm{Bad}_H`$ and Lemma 11(b). Take a valid, unrefused call. If Sim accepts with $k$, then Lemma 10(b) gives $k'=k$, and Dec returns the same answer. Conversely, let Dec accept. By Lemma 10(a), $\Upsilon'$ has been read, and so $\Xi'$ has been read too. There are two cases.

- *$`\mathcal{A}`$ queried $\Xi'$.* Then $`\rho'\ne\rho^{*}`$, by case 2 of $`E_{\rho}`$. So it was $\mathcal{A}$ that queried $\Upsilon'$, Sim accepts, and the answers agree as above.
- *Only the challenger did.* Then $`\Xi'=\Xi_j^{*}`$ for an attempt $j$, so $`\rho'=\rho^{*}\oplus\lceil\mathrm{ct}\oplus\mathrm{ct}_j^{*}\rceil`$. By case 3 of $`E_{\rho}`$, $\mathcal{A}$ did not query $\Upsilon'$. So $\Upsilon'$ is the input of an attempt $j'$, and $`d=d^{*}`$ because the two addresses differ. Lemmas 10(a) and 11(a) give $`\mathrm{Inj}(\varkappa_{j'}^{*})=\mathrm{Inj}(\varkappa_j^{*})`$, so $j'=j$, and the record is that of attempt $j$. Chk has the $k$, hint and $\tau$ of that attempt, so it recomputes $`\bar{P}_j^{*}`$. Its target is $`(\varkappa_j^{*},a')`$. That is $E_F$, so this case does not occur.

Hence $`\Pr[\mathrm{win}]\le\Pr_1[\mathrm{win}\vee E_{\rho}\vee E_F]+\Pr[\mathrm{Bad}]+\Pr[\mathrm{Bad}_U]`$. From now on nothing is extracted, and the lattice secrets serve only to build the entries. All proofs so far were real, so we never need to extract in the presence of simulated proofs.

**Game 2: simulate the proofs $`\pi_j^{*}`$.** Their statements are true, by the claim of Section C.5 and the definition of Build. This costs $`\varepsilon_{zk}`$, and $w_h$ is no longer used.

**Game 3: detach the seed.** The challenger uses fresh values for $`G_0(\rho^{*})`$ and for each $`G(\mathrm{addr}_{d^{*}},\rho^{*},\mathrm{ctr}_j)`$, whose inputs are distinct. Sim queries $G_0$ only at a $\rho$ that $\mathcal{A}$ sent to $G$. So the games agree until case 1 of $`E_{\rho}`$, and the probability that we carry is unchanged.

**Game 4: make the commitments and tags uniform.** Each $`\varkappa_j^{*}`$ is now used only as the key of $F$, in $`C_{P,j}^{*}`$, $`\mathrm{tag}_j^{*}`$ and the tests of $E_F$. Replace each $`F(\varkappa_j^{*},\cdot)`$ by a random function, at a cost of $`n\,\varepsilon_{prf}`$. Then $`C_{P,j}^{*}`$ and $`\mathrm{tag}_j^{*}`$ are uniform. Each call matches at most one attempt, and the value at $a'$ is independent of the view. So $\Pr[E_F]\le q_D2^{-\lambda_t}$, and we drop $E_F$.

**Game 5: make the entries uniform.** Both $(b,\mathrm{st})$ become uniform, and each address is the hash of the resulting entry. Unless the game has stopped, the nonces are distinct, so the two entries read $E_t$ at different inputs. Lemma 5, used twice, costs $(N-2)\varepsilon_1+2\varepsilon_0$.

**Game 6: make each $`(u_j^{*},\tau_j^{*})`$ uniform.** For attempt $j$, the reduction reads its matrix as $A$ with the two addresses' rows $b_0,b_1$ below it. It reads its vector as $`(u_j^{*},\tau_0,\tau_1)`$, and of the last two uses only $`\tau_{d^{*}}`$. This costs $`n\,\varepsilon_0`$.

**Game 7: make the keys and hints uniform.** Draw $`k_j^{*\circ}`$ and $`\mathrm{hint}_j^{*}`$ uniformly, and rebuild $`k_j^{*}`$ from them. In Game 6, $`\tau_j^{*}`$ is used only in Quant, and is independent of everything before step 5 of attempt $j$. So by Lemma 6 the distribution is unchanged.

**Game 8: make the ciphertexts uniform.** Draw each $`\mathrm{ct}_j^{*}`$ uniformly, without a query. The $`\Xi_j^{*}`$ are distinct, so the games agree unless $\mathcal{A}$ at some time queries $H_K$ at one of them. Call that event $E_k$. Then $`\Pr_7[\mathrm{win}\vee E_{\rho}]\le\Pr_8[\mathrm{win}\vee E_{\rho}\vee E_k]`$. In Game 8, $`\rho^{*}`$ and the $`k_j^{*\circ}`$ are independent of the run. So $`\Pr[E_{\rho}]\le(q+2qq_D)2^{-256}`$ and, as a query matches at most one attempt, $\Pr[E_k]\le q2^{-249}$.

**Game 9: empty the note.** Since $`\rho_n^{*}`$ is used only in Note, we can replace $`(cm^{*},ac^{*})`$ by $`\mathrm{Note}(0,0;\rho_n^{*})`$ at a cost of $`\varepsilon_{hide}`$. By now $`\mathrm{ct}_m^{*}`$, the returned key and all $`u_j^{*},C_{P,j}^{*},\mathrm{hint}_j^{*},\mathrm{ct}_j^{*},\mathrm{tag}_j^{*}`$ are uniform. Only Build still reads $\mu$.

**Game 10: run Build on $`(\mathrm{in}_0,v_0)`$.** Build gets $`cm^{*},ac^{*},g^{*}`$ as strings, and returns only $\mathrm{sig}$ and the answers $`\mathrm{tx}_j^{*}`$ or failure. So this costs $`\varepsilon_{host}`$. The proof simulator's inputs are functions of the fields above, of $`\mathrm{tx}_j^{*}`$ and of $\mathcal{A}$'s messages. The aborts, the stop, Sim and the refusal do not read $\mu$. So $`\Pr_{10}[\mathrm{win}]=1/2`$.

The terms over $2^{256}$ sum to $3q^2+3qq_D+q_D+129q$, which is at most $9q^2-q_D$ because $q\ge\max(q_D,64)$. ∎

**Several payments.** With $m$ challenge payments in separate proofs, all under the same $\mu$, the proof of Theorem 1 runs once over all their attempts. It uses Lemma 8 and Game 5 once, and takes the event $`E_{\rho}`$ for each seed, together with equal seeds. So the failure term does not grow: $mn$ replaces $n$ in the bound and in $`\varepsilon_{zk}`$, the terms $`\varepsilon_{hide}`$ and $`\varepsilon_{host}`$ are multiplied by $m$, and $`mq(q_D+2)2^{-256}`$ is added. None of these payments spends another's change, whose keys are never released.

**The cost of the reductions.** Every run of Chk evaluates $F$. So for machines that make $`q\,q_D`$ runs, as Section B allows, a birthday search makes $`\varepsilon_{cr}`$ large near $`q\,q_D=2^{128}`$. At $q_D=2^{32}$, which is 14 years of first contacts at 10 per second, that is $q=2^{96}$.

In the direct setting the product is not needed. Let Sim keep a table of $\mathrm{Inj}(\varkappa)$ for the queries of $\mathcal{A}$ to $G$, and look up the first part of $`C_{P,i}`$ among those for $`\mathrm{addr}_d`$. From a match it computes $\tau$, unmasks $P$ and takes $k$ from $\mathrm{Quant}(\tau,P,\kappa)$. It returns $\mathrm{Chk}(k)$ if $\mathcal{A}$ has queried $H_K$ at $(k,\mathrm{id},i,\mathrm{hint})$ and this decrypts $\mathrm{ct}$ to the match's $(\rho,\mathrm{ctr})$, and otherwise rejects. If Dec accepts and $\mathcal{A}$ has queried $\Xi'$ and $\Upsilon'$, the proof of Lemma 10(a) shows that $\Upsilon'$ is the match and that $P$ gives Dec's $\bar{P}$, so Sim finds $k'$. The rest of the proof is unchanged, and the tests of $`E_{\rho}`$ are lookups too. So Theorems 1 and 3 hold for machines that add $q$ values of Inj, a few lookups for each query and for each call, and one value of Prg and three runs of Chk per call.

Under Corollary 7 this Sim still serves where the evidence includes the transient data and LV runs check 1 on it, as in the merged setting, whose nodes check the record themselves. Outside $`\mathrm{Bad}_H`$ the extractor returns the same $`C_{P,i}`$, since both hash to the record's $\mathrm{seed}$. In the pruned setting the later games do not see $`C_{P,i}`$, and the product stays. But only accepting runs enter $`\mathrm{Bad}_{cr}`$. For a random function with $\lambda_t=256$, a new value of Tag equals the call's tag with probability $2^{-256}$, so the runs add only about $`q\,q_D2^{-256}`$. Section G.2 gives the product's effect on the lattice terms.

### F.2 Delivery

Lemma 10 also protects an honest sender from the aggregator. Whatever the aggregator does, an honest output that is valid and lands before the address expires will almost surely decrypt.

**Theorem 2 (delivery and robustness).** Let $\mathcal{A}$ also hold all secret keys, allow any number of honest payments to the two addresses, with their queries counted in $q$, and let $\mathcal{A}$ output up to $q_D$ submissions. Except with the probability in Lemma 8, the following hold for all of them:

- (a) if the $(\mathrm{ctx},\mathrm{tag})$ of an honest attempt is part of a valid submission below the expiry height, the payee's Dec returns the sender's $(\rho,v)$;
- (b) if Dec accepts a valid submission, its transaction creates the $cm$ that Dec computed;
- (c) no valid submission is accepted by both addresses.

Also, (d) with an honest aggregator, an honest output is valid. Besides the inputs of Gen, Dec needs only the record, the output and its height; running it safely also needs validity.

*Proof.* Work outside Bad. (a) The record is the sender's, by Lemma 11(a). So $\mathrm{Chk}(k)$ with the sender's $k$ repeats step 5 and accepts, and this does not assume that the aggregator sent the true path. The sender queried $G$, so Lemma 10(b) gives $k'=k$.

(b) This is Lemma 10(a).

(c) By Lemma 10(a), both targets would equal the extracted input, and so have one $\varkappa$. The two inputs of $G$ differ in $\mathrm{addr}$, and Dec queried both. Two answers would then be equal, which is in $`\mathrm{Bad}_H`$.

(d) The sender's $\mathrm{dg}$, $\mathrm{rt}$ and $\mathrm{id}$ equal the validator's. Apply the claim of Section C.5 and completeness. With proved packing, the true products are below $2^{42.6}$ in size and satisfy $`\mathrm{Rel}_A`$, and the aggregator's argument is complete too. ∎

A malicious sender may reuse $\rho$ with another value or for another address, which repeats $\rho_n$ and $K$. So we require that the underlying protocol's nullifiers depend on $cm$. A sender may also reuse $\rho$ with the same value and address, in another slot and with other inputs. That repeats $cm$ itself, and Dec accepts both outputs. So Theorem 2 does not exclude [faerie gold](../../goals.md#r11): the protocol must refuse a repeated $cm$ or give the two notes different nullifiers, or else the wallet must count each $cm$ once.

### F.3 A hired prover

A sender that hires a prover hands over the witness. That holds $\varkappa$, so the prover can make new tags. But it holds none of $\tau$, $k$ and $\rho$, so the memo and the channel key stay hidden, as long as the prover learns only whether the payee accepts what it puts in the payment's slots.

**Theorem 3 (hired prover).** Change the game of Section D as follows. The two tuples agree in $d$, $v$ and $\mathrm{in}$. The attacker also gets $`\rho_n^{*}`$, each $`\varkappa_j^{*}`$ at step 1, and each $w_h$. It thus has every witness, and makes the proofs itself. No call is refused, but a valid call with the $(\mathrm{id},i)$ of an attempt returns only whether Dec accepts. Then

```math
\mathrm{Adv}\le\varepsilon_{ext}+\varepsilon_{cr}+\varepsilon_{tag}+(N-2)\varepsilon_1+(n+2)\varepsilon_0+q\,\epsilon_N+9q^22^{-256}.
```

*Proof.* Follow the proof of Theorem 1, carrying only $`E_{\rho}`$. New tags on an honest slot are now easy to make, so the challenger must recognize them. For a call with the $(\mathrm{id},i)$ of attempt $j$, let $v'$ and $a'$ be as in $E_F$. The call is *related* if

- $`d=d^{*}`$ and $`\mathrm{hint}=\mathrm{hint}_j^{*}`$;
- $\mathrm{ct}$ agrees with $`\mathrm{ct}_j^{*}`$ on the first 264 bits, which encrypt $\rho$ and $\mathrm{ctr}$;
- $ac$ is that of $`\mathrm{Note}(pk,v';\rho_n^{*})`$, and $`\mathrm{tag}=\mathrm{Tag}(\varkappa_j^{*},a')`$.

This test reads none of $`\tau_j^{*},k_j^{*},\rho^{*},\mu`$. In Game 1, a valid call with the $(\mathrm{id},i)$ of an attempt is answered "accept" if it is related or Sim accepts.

Work outside Bad, $`\mathrm{Bad}_U`$ and $`E_{\rho}`$. A valid related call has the record of attempt $j$, by Lemma 11(a). So $`\mathrm{Chk}(k_j^{*})`$ queries $`\Xi_j^{*}`$, obtains $`(\rho^{*},\mathrm{ctr}_j,v')`$ and accepts, and by Lemma 10(b) Dec accepts. Conversely, let Dec accept and Sim reject. The two cases of Game 1 show that $`\Xi'=\Xi_j^{*}`$ and that $\Upsilon'$ is the input of attempt $j$. Hence $`d=d^{*}`$ and the target is $`(\varkappa_j^{*},a')`$, so the call is related.

Skip Games 2, 4, 9 and 10. In Game 3, the values $`\rho_n^{*}`$ and $`\varkappa_j^{*}`$ that $\mathcal{A}$ gets are independent of the other outputs $`K^{*},\mathrm{str}^{*},r,e_1,e_2`$. Games 5–8 are unchanged, because $`C_{P,j}^{*}`$ does not depend on $`\tau_j^{*}`$, and $`a_j^{*}`$ depends on it only through $`\mathrm{hint}_j^{*}`$ and $`\mathrm{ct}_j^{*}`$. After Game 8, $`\mathrm{ct}_m^{*}`$ and the returned key are uniform, and nothing reads $\mu$. ∎

The prover does learn the note's opening. It can identify the payee by matching $pk$ or $\tilde{W}$ against the directory, and the fixed $pk$ links all the payments to one address that it proves.

It can also make the payment undeliverable, for example by altering the hint and making a new tag. Or it can take the slot for a transaction that it funds itself. Since $\mathrm{ct}$ and $`\mathrm{ct}_m`$ are xor masks, that transaction can carry another value, and the sender's memo with chosen bits flipped. How the payee reacts to such a memo is outside the game.

### F.4 Many addresses

**Proposition 4 (unlinkable addresses).** Let the randomness of address number $j$, including that of $pk$, be a pseudorandom function of $N$, the public parameters and $j$, keyed by the wallet seed. Even with the decryption interface, the advantage in telling two addresses of one wallet from one address each of two wallets is at most three times the advantage against that function.

*Proof.* Replace the function by uniform randomness, once on one side and twice on the other. Dec is a stateless function of one address's randomness, so the two experiments then coincide. ∎

The time of a scan is outside this model, and it reveals how many addresses a wallet holds. Most of that time goes to deriving the ticket again for each address. In the short-tag variant, the cheap comparison of $ac$ could rule out all but one of them first.

**Proposition 5 (one survivor).** In the short-tag variant, for addresses with distinct $pk$, the comparison $ac'=ac$ passes for two of them on one output with probability at most $`\varepsilon_{bind}`$.

*Proof.* The two inputs of Note would differ in $pk$ and give the same $ac$. ∎

One ticket per output, real or dummy, is then enough. The comparison must stay invisible (Section H), so the survivor has to be chosen without a trace in memory or cache. A masked sum over all the wallet's addresses does this, and reads about 4 kB of each: $b$, $\mathrm{addr}$, the digest $\Omega$, the decoded key, $cm$ and the decrypted values. The rest of Chk then runs in full on that sum, also when no address passes, in which case it rejects. The times in Section G derive a ticket for every address.

**Corollary 6 (many addresses).** Let $n_a$ addresses with distinct $pk$ come from Gen, and let $d_0,d_1,d$ range over them. Theorems 1–3 hold with four changes: $n_aN\delta$ replaces $2N\delta$ in $\epsilon_N$; the lattice terms become $n_a((N/2-1)\varepsilon_1+(n+1)\varepsilon_0)$; $`\varepsilon_{tag}`$ is taken for $n_a$ addresses; and $n_a^22^{-256}$ is added.

*Proof.* In Lemma 8, equal nonces or equal addresses cost $n_a^22^{-256}$, and $`\mathrm{Bad}_s`$ is a union over $n_aN$ pairs. $`\mathrm{Bad}_x`$ still names one address per slot. Lemmas 9–12 and Game 1 treat one call and one address at a time, or two distinct addresses with distinct $pk$. Game 5 uses Lemma 5 once per address. In Game 6, split the carried event by the value of $`d^{*}`$, which is fixed before any ticket. For each address and attempt, the reduction puts one row of its matrix into that address's $b$, and outputs 0 if $`d^{*}`$ is another address. ∎

For $N=64$, 128 and 256, the term $n_aN\delta$ stays below $2^{-128}$ up to $2^{25}$, $2^{18}$ and $2^{39}$ addresses, and $\epsilon_N$ is then below $2^{-127}$. Beyond that, the term grows in proportion to $n_a$.

In Theorems 1 and 3 the attacker so far holds the secrets of no address, and Game 5 discards them all. Now let it ask, at any time, for those of any address that it does not name as $d_0$ or $d_1$. The lattice terms of Corollary 6 then become $n_a((N-2)\varepsilon_1+(n+2)\varepsilon_0)$, and the other terms stay. Lemma 8 already allows an attacker with keys, and up to Game 4 the reductions hold them all. Before Game 5, split the carried event by the value of $`d^{*}`$. For each address, Games 5 to 7 replace only its entry, and the reductions output 0 if the attacker asks for its secrets or $`d^{*}`$ is another address. A second use of Lemma 5 restores the entry. The parts then add up to one game with real entries, and the later games are unchanged.

### F.5 When the proofs are gone

In the merged and pruned settings, the wallet sees some other evidence of validity in place of $\pi$. Our proofs used validity only to get the transient data and a witness. So, as long as we still treat the hashes as random oracles, it is enough to assume that these can be extracted from the evidence. For recursive proofs, both the oracles and the extraction are heuristics (Section C.6).

**Corollary 7 (ledger extraction).** Replace validity by a public test LV on a record, an output and a piece of evidence. Assume an efficient deterministic extractor that reads the evidence and the queries that $\mathcal{A}$ and the challenger made up to that call. Let $`\varepsilon_{led}`$ bound its failure in every experiment of the kind that Lemma 8 covers, with LV for validity. That is, except with this probability, for all calls that LV accepts, it returns transient data and a witness such that checks 1 to 3 of Section C.6 pass, and $`\mathrm{Rel}_S`$ holds on $`(\mathrm{dg}_i,\mathrm{ctx},\mathrm{tag},\mathrm{tx})`$, with the recomputed digest and the output's own tag and transaction. With proved packing, it also returns the claimed values, and check 2 reads that $`\mathrm{Rel}_A`$ holds on $`\mathrm{val}_1(C_u),\mathrm{val}_2(C_a)`$, for functions $`\mathrm{val}_1,\mathrm{val}_2`$ as in Section B. Count the queries of LV as those of $\mathcal{A}$, let $q$ also count the queries of checks 1 to 3 on each extracted output, and take the advantages of Section B for machines that also run the extractor. Then Theorems 1, 2(a)–(c) and 3 hold with $`\varepsilon_{led}`$ for $`\varepsilon_{ext}`$.

*Proof.* In the analysis of Game 1 and of Theorem 2, run the extractor and then checks 1 to 3 on its output. Lemmas 8–11 use validity only through these checks, the relation $`\mathrm{Rel}_A`$ on the marked values and the witness. The extracted $`C_{P,i}`$ is a function of the evidence and the lists of queries, so the bound on $`\mathrm{Bad}_U`$ stands. Later games run only LV. ∎

With proved packing the hypothesis keeps early extraction: the tickets and products must be those fixed before the dither and the challenge were drawn. Section H shows what an aggregator can do otherwise.

A proof of validity need not derive the challenge from $\mathrm{seed}$, because the payee does so and its digest is in the tag. Call a submission *weakly valid* if it comes with a table $\mathrm{pw}'$ and vectors $\gamma'$ of the right format, and passes the checks of Section C.6 with one change: the validator does not query $E_x$, evaluates polynomials from $\mathrm{pw}'$ by the double sum of (S2), and uses $\gamma'$ and $`\varpi'=F(\mathrm{pw}',F(\gamma'))`$ in place of $\gamma$ and $\varpi(\mathsf{c})$. With proved packing, $\mathrm{pw}'$ also gives the points and the values of $D$ in the public input of $`\mathrm{Rel}_A`$.

**Proposition 8 (the challenge as a hint).** Theorems 1–3 and Corollary 6 hold with weak validity in place of validity. Corollary 7 holds if its extractor also returns $\mathrm{pw}'$ and $\gamma'$, and checks 1 to 3 pass in this weak form.

*Proof.* Define the bad events for weakly valid submissions, and count the validator's hashes of $\mathrm{pw}'$ and $\gamma'$ among the computations of $`\mathrm{Bad}_{cr}`$. The proof of Lemma 8 is unchanged, and so is that of Lemma 11, which reads only $\mathrm{id}$, $\mathrm{rt}$ and $\mathrm{dg}$. A valid submission is weakly valid with the true table, which gives Theorem 2(d).

The proofs use validity otherwise only through Lemma 10, that is, for a submission on which some run of Chk accepts. Let such a submission be weakly valid, and work outside Bad. The extracted input of Tag is Chk's target, so $\tilde{\varpi}=\varpi(\mathsf{c})$ for $\mathsf{c}=E_x(\mathrm{seed})$. By (S1), $\tilde{\varpi}=\varpi'$. So $\mathrm{pw}'=\mathrm{pw}(\mathsf{c})$ and $\gamma'=\gamma$, the validator's values are the true values at $\mathsf{c}$, and the submission is valid. This step uses only $`\mathrm{Bad}_{ext}`$, $`\mathrm{Bad}_{tag}`$ and $`\mathrm{Bad}_{cr}`$, so Lemmas 9 and 10 are applied to valid submissions alone. For Corollary 7, read the extracted data as the submission. ∎

## G. Parameters and costs

[A script](../../code/delivery/ticket-kem/sizes.py) computes this table from the definitions above.

| | $N=64$ | $N=128$ | $N=256$ |
|-|-|-|-|
| Noisy slot, $\log_2\delta$ | −159.7 | −154.0 | −175.1 |
| Noisy salt, $\log_2(2N\delta)$ | −152.7 | −146.0 | −166.1 |
| Failure term, $\log_2\epsilon_N$ | −129.23 | −128.24 | −128.24 |
| BKZ block size, tickets | 638 | 640 | 640 |
| BKZ block size, headers | 665 | 665 | 665 |
| Ticket (bytes) | 3,696 | 4,048 | 4,048 |
| Tree path (bytes) | 31,360 | 37,184 | 42,560 |
| $U$ (bytes) | 2,496 | 2,496 | 2,688 |
| Entry (bytes) | 517,168 | 1,034,960 | 2,067,152 |
| Sender's traffic (kB, rounded) | 570 | 1,090 | 2,130 |
| On-chain bytes, full batch | 110.5 | 90.3 | 80.9 |
| On-chain bytes, half-full batch | 151 | 110.5 | 91.8 |
| Hash calls in the sender's circuit | 192 | 211 | 228 |
| Products of integers in (S2), without quotients | 1,648 | 1,752 | 1,848 |

### G.1 The failure term

The parameters keep $\epsilon_N$ below $2^{-128}$, the error that [profile P1](../../conventions.md#security-bounds) allows. Nearly all of it comes from the test points. Four points give $`\epsilon_{pt}=2^{-111.25}`$, the union over the slots loses 6 to 8 bits, and the proof of work adds 24 or 25.

The noise term is far below this target, but it depends sharply on two choices. Without the seven-bit syndrome, the method of Lemma 4 bounds a slot's failure only by $2^{-41}$, $2^{-39}$ and $2^{-43}$ for the three sets. With the syndrome, but with headers stored to 20 bits in place of 21, it gives $2^{-76}$, $2^{-70}$ and $2^{-68}$.

The key $k^{\circ}$ has 249 bits, a little under P1's 256, and its term $q2^{-249}$ is inside the last term of Theorem 1. Profile P2, with error $2^{-256}$, would need a longer key, about nine points and larger parameters, since even with $U$ unrounded, $\delta$ reaches only $2^{-245}$ at $N=64$.

Taking square roots of the classical figures suggests about $2^{64}$ quantum queries to find a lucky challenge or forge a short tag, and $2^{73}$ or more to find a noisy salt. These are estimates, outside our theorems.

### G.2 The lattices

The block sizes are core-SVP estimates for the primal attack ([Alkim, Ducas, Pöppelmann and Schwabe](https://eprint.iacr.org/2015/1092)), with the headers' secret scaled to the width of their error. They are 638 to 665, against 624 for the LWE instance of ML-DSA-65. One rank less at the same modulus would give 602–605 for tickets and 527 for headers. But our secrets are narrow, which favors other attacks. [With the dual and hybrid attacks](../../code/shared/lattice_prices.out), the tickets' instance for $N=64$ costs $2^{179}$ at core-SVP rates, 2 bits less than ML-DSA-65's and 4 to 5 more than ML-KEM-768's. Our errors are not Gaussian, and we do not use a worst-case reduction.

A smaller $q_0$ allows a lower rank, but makes the ticket's noise weigh more in $B$. With our $p_U$ and ranks that reach block size 624, $2^{21}$ is the least power of two that keeps $\epsilon_N$ below $2^{-128}$, for all three $N$. For $N=128$ and 256 we double it. That costs one rank, and raises the numbers of addresses after Corollary 6 from $2^5$ and $2^{23}$ to $2^{18}$ and $2^{39}$.

To see [what the reductions lose](../../code/delivery/ticket-kem/sizes.out), model $\varepsilon_0$ as running time over $2^{179}$, with a query or a run of Chk as one step, and let $n=256$. Then the term $`n_a(n+1)\varepsilon_0`$ of Corollary 6 reaches 1 when $`n_a\,q`$ is $2^{171}$ in the direct and merged settings, and when $`n_a\,q\,q_D`$ is $2^{171}$ in the pruned one (Section F.1). With the $2^{25}$ addresses that the noise allows at $N=64$, and $q_D=2^{32}$, that is at $q=2^{146}$ and $2^{114}$.

The block sizes and the cost of $2^{179}$ are for a single instance. [Bernstein](https://eprint.iacr.org/2022/1580) shows that for typical lattice encryption, asymptotically and under the usual heuristics, decrypting one out of many ciphertexts under the same key is cheaper than decrypting a given one. All our users share the matrices until they expire, so that analysis bears on them, and the table does not include it.

### G.3 Bytes and waiting

With $N'$ slots in use, a first contact leaves on chain

```math
\frac{|U|+96}{N'}+17+4+33+16
```

bytes. These are its share of the record, the hint, the pointer (13 bits for the block, 19 for the record and slot), the encrypted $(\rho,\mathrm{ctr})$, and half of the tag. The other half takes the place of a 16-byte authentication tag. We count that half, the value and the memo on neither side of the comparison. The short-tag variant saves 16 more bytes, but only if the underlying protocol already stores $ac$.

Against this we count 1,120 bytes: an ML-KEM-768 ciphertext of 1,088, and a lookup tag that we assume has 32. Our figure is smaller as soon as three slots are used. A full batch saves about 1,010–1,040 bytes per first contact, which is 10–104 bytes per transaction if 1–10% are first contacts. A merged Tachyon payment in a full block [keeps](../../code/shared/tachyon-sizes) 775 bytes on chain, or 967 with a third new note. With its share of first-contact ciphertexts that is 0.8–1.1 kB, or about 1 kB. One more note, to pay the aggregator, takes 192 bytes.

At 100 transactions per second, 1–10% first contacts fill a batch in $N/10$ to $N$ seconds, which is 6–256 s over the three sets. Using more than one aggregator or parameter set lengthens the wait and splits the anonymity set.

The sender's traffic is the entry, ticket, tree path, $C_P$ and record, plus 9–11 kB for the larger proof, against 2.3 kB for an ML-KEM-768 key and ciphertext. The entry dominates. We count it as a plain download, which names the payee (Section H), and a private fetch costs more. A directory of a million entries takes 0.52 TB at $N=64$. We estimate 50 core-seconds for one private fetch from it, at the 10 GB per second of SimplePIR ([Henzinger et al.](https://eprint.iacr.org/2022/949)). For a database of 1 GB, SimplePIR needs a hint of 121 MB and then 242 kB per fetch. Both grow as the square root of the size, here to about 3 GB and 6 MB.

Why not give each level a single key, and so only two headers? Two headers with the same $`s_{j+1}`$ and $D_j$ would reveal $s_j$ by subtraction. So the keys double at each level, as in [TinyLabels](https://eprint.iacr.org/2024/2048), and the entry is linear in $N$. The techniques of [Abram, Malavolta and Roy](https://eprint.iacr.org/2025/336) and of [Ng, Rindal and Shah](https://eprint.iacr.org/2026/925) give polylogarithmic keys, and whether that pays at these $N$ is an open question.

### G.4 The sender's circuit

[Our circuit](../../code/delivery/ticket-kem/circuit) proves $`\mathrm{Rel}_S`$ for the main variant, with BLAKE3 as $F$. A sender can put any $\varkappa$ in the key slot, and the unkeyed values of $F$ are chains of compressions. So $`\varepsilon_{cr}`$ is here for free-start collisions of the compression function (Section E of [the page on the wallet proof](../short-proofs/blake3-leaf-proof.md)). For Note and Host it takes the payment of [the BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md), with two inputs and two outputs, whose trees are sized for 100 or for 50,000 payments per second. A *block* is the room that one hash call takes.

At $N=64$, the 192 hash calls of 64 bytes are 3 for Inj, 48 for Prg, 73 for $\mathrm{dg}$, 51 for $\Omega$, 12 for $\varpi$ and 5 for Tag. Four more hash the public input.

The arithmetic costs more than the hashing. (S2) has $4(n_W+272)$ products of integers of 42–48 bits, and 68 products with the quotients of reductions. We check them in the *bit lane* of that proof system (Section 2.2 of [the page on authorization from a standard signer](../keys/stock-signer-authorization.md)), where a block holds 192 constraints, each an AND of two 64-bit words. A word carries one bit of 64 integers, 16 for each point. One factor is read in the digits $\pm 1$ and $\pm 3$, two bits at a time, and the other comes with its triple. So one AND selects a bit of a partial product for every two bits of the first factor, and a second AND adds it in. The hashes read $P$, $\tilde{W}$, $\tilde{x}$ and the table in this sliced order, so nothing has to be transposed.

[The sizes](../../code/delivery/ticket-kem/circuit/sizes.out) and [times](../../code/delivery/ticket-kem/circuit/time.out) are for proofs with a round error of $2^{-128}$, each in the smallest shape of one family that holds it. Ranges cover the two payments. Each time is the median of three means over 20 proofs, on one core of a Xeon 8375C.

| | Payment alone | $N=64$ | $N=128$ | $N=256$ |
|-|-|-|-|-|
| Blocks for arithmetic | | 314 | 335 | 346 |
| Blocks added in all | | 510 | 550 | 578 |
| Blocks in the proof | 681–777 | 1,191–1,287 | 1,231–1,327 | 1,259–1,355 |
| Proof (kB) | 70–72 | 79–81 | 81 | 81–82 |
| Proving (ms) | 142–149 | 195–198 | 197–201 | 200–209 |
| Verifying (ms) | 2.4–2.5 | 8.4–8.6 | 8.8–8.9 | 9.2–9.4 |
| Hash calls to verify it in a circuit | 1,195–1,221 | 1,337–1,377 | 1,372–1,381 | 1,375–1,400 |

Only first contacts pay this cost. This proof system gets zero knowledge from a simulation trapdoor, which is assumed to exist, and not by programming its oracle. So with it, $`\varepsilon_{ext}`$ includes the probability of finding the trapdoor, for machines that are not given it. In Theorem 1 the simulator holds the trapdoor, and so do the reductions from Game 2 on: $`\varepsilon_{zk},\varepsilon_{prf},\varepsilon_0,\varepsilon_1,\varepsilon_{hide}`$ and $`\varepsilon_{host}`$ are then taken for machines that get it as advice.

### G.5 Validation

The times here and in the next section are [medians of five runs](../../code/delivery/ticket-kem/times.out) on one core of the same processor, with SHAKE256 for every hash and, unless we say otherwise, one message hashed at a time.

With recomputed packing, every validator receives a ticket and a $C_P$ per slot. That is 5.3–5.7 kB, or five ML-KEM-768 ciphertexts, and with the proof it makes the 84–88 kB of the direct setting. Each slot takes 100–104 ring products and about 23,000–24,000 multiply-adds. [Checks 1 to 3](../../code/delivery/ticket-kem/validate.c) take 55–59 µs per slot: 25–27 for packing and evaluating, and 31–32 for the hashes and the challenge. This program multiplies in double precision, and consensus code must be exact on every input.

With proved packing, a validator receives 2.0 kB per slot, plus the aggregator's proof. If that were as small as [the 52 kB block proof](../zero-knowledge/hiding-binary-iop.md) of the same BLAKE3 system, which proves a different statement, it would add 0.8, 0.4 or 0.2 kB per slot. The validator also evaluates $D(\mathsf{c})$, which takes 13,400, 8,000 or 4,600 multiply-adds per slot.

In both cases, an output that lands after its record adds 224–288 bytes and 6–8 hash calls for its path. The aggregator's proof of work takes 0.9 core-seconds per $2^{24}$ hashes when eight are computed at once, and 5.8 one at a time.

These figures leave out the making of the aggregator's proof, and the chain proof of the pruned setting. $`\mathrm{Rel}_A`$ has 26,000–27,000 products per slot, without quotients: the multiply-adds of recomputed packing, and about 3,500 more for the $\Pi$ and the inner products. That is about fifteen times the count of (S2), but two thirds of them have a seven-bit digit as a factor. At the rates of Section G.4, weighted by the widths of the factors, we estimate 1,600 blocks per slot for them, or twice a payment's whole proof, before ranges, roundings and hashing. A chain proof has 99–116 hash calls of 64 bytes per slot for $H_y$ and $\mathrm{dg}$ alone, besides the check of the packing.

### G.6 The scan

For each first contact, a payee downloads the on-chain bytes above, the value, the other half of the tag, and $g$. In full batches that is $110.5+8+16+32\approx 167$ bytes at $N=64$, and 146 and 137 for the larger sets. At $N=64$ and 100 transactions per second, 1–10% first contacts come to 14–144 MB per day. Evidence of validity comes on top, as does one private fetch of the memo for each payment received.

We timed the parts of a trial decryption separately, in µs per slot, for full batches and one address.

| Part | $N=64$ | $N=128$ | $N=256$ |
|-|-|-|-|
| [Deriving $u$, $\tau$ and $\varphi(u)$ again](../../code/delivery/ticket-kem/ticket.c) | 20.4 | 21.6 | 21.5 |
| [The pad, decoding, and the headers at four points](../../code/delivery/ticket-kem/scan.c) | 4.9 | 5.9 | 5.3 |
| [Hashing, sampling, the dither and the challenge](../../code/delivery/ticket-kem/hashes.c) | 11.6 | 10.3 | 9.6 |
| Sum | 37 | 38 | 36 |

The pad, the headers and 2–4 µs of the third row are work done once per record, so they double in a half-full batch. Each address keeps 1.2, 2.4 or 4.8 MB in memory. With 100 addresses, which no longer fit in the cache, the second row is about 6 µs for each.

The pad comes from a fast Fourier transform in double precision. It is a sum of at most 65 products, each of a ternary polynomial and one with coefficients up to $1/2$. The standard bound on the transform's rounding errors (Higham, *Accuracy and Stability of Numerical Algorithms*, Theorem 24.2) keeps its error below $2^{-29}$ on every input, or $2^{-22}$ once it is reduced modulo 1 and rounded to single precision for the decoder, well within the $2^{-14}$ of Section C.7. A wallet must run all three parts in constant time, and these programs were written for speed alone.

### G.7 Two simpler alternatives

A payee that accepts a static address and a scan needs no new scheme. It can publish one ML-KEM key and try to decapsulate every first contact. [Maram and Xagawa](https://eprint.iacr.org/2022/1696) prove Kyber anonymous under chosen ciphertexts, even with quantum oracle queries. That scan needs no lookup tag. It reads 1,104 bytes each time, a ciphertext and a 16-byte tag that confirms the key, which is 6.6–8.1 times what ours reads before evidence of validity. But it is 3–4 times faster: [Paiva et al.](https://eprint.iacr.org/2024/1243) measure 31,748 cycles for an ML-KEM-768 decapsulation, which is about 11 µs at 3 GHz.

The other alternative, which we only sketch, keeps Tachyon's first contact and prunes the ciphertext after a window. Within that window, the payee writes the 32-byte channel key into an encrypted copy of its wallet state, which it posts on chain for recovery. This keeps re-encryption, retroactive privacy, an address for each sender, a core that carries delivery data unread, and discovery without a scan. But the payee must come online once per window, or else depend on an archive. With tickets, an absent payee loses nothing that was already paid, though it must publish a new entry at each expiry.

## H. Why each rule is needed

Each item says how our scheme would fail without one of its rules. Counts of runs are from the prototype of Section I, except those of the key-mismatch attack, which come from its own program.

**The wallet decrypts only valid submissions.** Chk needs only the entry, so anyone can make an output that passes $\mathrm{Chk}(k)$ for a $k$ and an $h$ of their choice. If our wallet skips validity, its accepting then says whether the pad decodes to $k$. This is a key-mismatch oracle, of the kind that [Qin et al.](https://eprint.iacr.org/2021/123) analyze for other lattice KEMs.

The attacker adds a constant to one ring element of its own ticket, which shifts each position of the pad in proportion to one coefficient of $s_0$. It chooses $k$ and $h$ to put one position near the limit of what the decoder corrects, and sees whether the shift pushes it over. A ternary coefficient takes one or two such tests. A larger shift then confirms 64 guesses at once, and shows where to test again. At $N=64$, [this attack](../../code/delivery/ticket-kem/mismatch.py) found all 1,408 coefficients of $s_0$ in each of 20 wallets, from 2,471 to 2,904 outputs.

With $s_0$ and the tickets of a past batch, anyone can compute $`\langle s_0,u_i\rangle/q_0-[P^{*}]_{\kappa}/(2Q)`$, which by Lemma 1 is the pad without its tree noise. Starting from a known $s_0$, this opened all 768 honest payments. Past privacy therefore rests on the soundness of every layer of proof, and on every server that reports validity. For a wallet that knows the true block heights, expiry limits this dependence to the lifetime of one key.

**The comparison of $ac$ stays invisible.** In the short-tag variant, $ac'=ac$ already shows that the payee decoded the sender's key, before the tag is checked. Outputs with a shifted ticket or a false $\tilde{W}$ can be valid and still pass this comparison. If it were visible, the attack above would work with valid outputs. The main variant has no such comparison.

**An address's secrets depend on the public parameters.** Otherwise a wallet that reused an address number after an expiry would draw the same $s_0$ and $e_0$ for two matrices $A$ and $A'$. Its two entries would give $b-b'=(A-A')^Ts_0\bmod q_0$, which has no noise, so anyone could solve for $s_0$ by linear algebra. Whoever had recorded the tickets could then open the payments to both addresses.

**The challenge comes after the aggregator's products.** With proved packing, an aggregator that could choose $\Pi$ after seeing $\mathsf{c}$ could add a polynomial that vanishes at all four points and moves every coefficient of one ring element of $U$ by half the modulus. A payee then accepts an honest payment exactly when the coefficients of the matching element of $s_L$ have an even sum. The altered product passed on all 28 records, and acceptance matched that parity on all 768 outputs.

**The sender evaluates $x(\mathsf{c})$ itself.** Otherwise the aggregator could supply false values for which (S2) holds only with the headers of one guessed payee, and watch whether a proof appears.

**No $(\rho,\mathrm{ctr})$ is repeated.** The aggregator can compute $P$ for any address. Two hints from one ticket have values of $h$ that differ by the difference of the two $\bar{P}$ modulo 4, which tests a guessed address. Two $C_P$ under one mask reveal the xor of the products, which names the payee. The salt in Prg prevents the second leak only when the salts differ.

**$`q_0`$ is a power of two.** Lemma 6 needs 64 to divide it. With an odd modulus, the hint would have a bias that depends on $\bar{P}$, and so on the payee.

**A short tag needs $ac$ in the context.** Otherwise every $k$ with the right syndrome gives a target for the same $\mathrm{ctx}$. We would then expect a birthday search to match one of $2^{64}$ targets with one of $2^{64}$ false witnesses.

**$`\tau`$ and $P$ are rounded separately.** Rounding their difference would need only one hint bit per coefficient, and save 8 bytes. But it would put $\tau$ in the witness beside $P$. The key $k$ is a function of those two, so a hired prover could decrypt $\rho$ and derive $K$.

**The signature covers $g$.** The hint, ciphertext and tag are made after signing, and a hired prover can make a new tag. Only the signature on $g$ keeps it from altering the memo of the signed transaction.

**A record is posted only once.** Otherwise anyone could post it again after it had left the window, and its slots would be free again. A hired prover could then land its altered copy (Section F.3) as well as the sender's payment. Dec has no state, and would accept both. The rule does not reach across attempts: if the prover takes the slot of one attempt and the sender retries, both can land, and Dec accepts both.

**The entry is fetched early and unlinkably.** The fetch is outside the game of Section D, and a plain fetch names the payee.

## I. Prototype

[Our prototype](../../code/delivery/ticket-kem/prototype.py) implements Section C at all three parameter sets and both tag lengths, with recomputed packing, an exact integer pad and SHAKE256 for every hash. It checks $`\mathrm{Rel}_S`$ and $`\mathrm{Rel}_A`$ directly on their witnesses. It gives each address a seed of its own, and leaves out Build, the signature, retries, expiry, the name of the set and the pointer. [Its folder](../../code/delivery/ticket-kem) lists all the programs of this page.

On 28 full records, every honest output is accepted by its payee and rejected by the other address. The tree noise, as the decoder sees it in $16\nu$, has a standard deviation of about 1/35, within 1% of what the proxies of Lemma 4 predict for each set.

The runs also show each party doing its part of the check. The validator refuses altered records and transient data. If a sender shifts one coefficient of $P$ by one step of the quantizer and keeps the true $\tilde{W}$, Dec accepts the output, and only $`\mathrm{Rel}_S`$ stops it. If the sender also patches $\tilde{W}$ to satisfy (S2), the output is valid, and the payee rejects it. A prover that makes a new tag from the witness is rejected if it has altered the hint, $\rho$ or the counter, and accepted if it has altered the value and memo, as the proof of Theorem 3 predicts.

The circuit of Section G.4 makes real proofs of $`\mathrm{Rel}_S`$, on random key paths and tree paths. [Its tests](../../code/delivery/ticket-kem/circuit/test.out) repeat the two cases of a shifted $P$: the first has no proof, and the second has a proof whose tag is not the payee's. They also compare its constraints with (S2) on integers, at the largest values that the formats allow.
