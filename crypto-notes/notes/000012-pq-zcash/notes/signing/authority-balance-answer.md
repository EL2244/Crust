# One lattice answer for both spend authority and balance

A [Tachyon](../../01-tachyon.md) transaction carries two kinds of signature. Each *action*, a spend or an output, is signed under a rerandomized key, so that only approved spends pass. One more signature shows that the hidden values balance. With curves each is 64 bytes. With lattices each job takes kilobytes, so we would like to pay only once.

Here one lattice response does both jobs. It works among *strangers*, who share no secret or session, and each of them can make the expensive proof about their notes before meeting the others and [before signing](../../goals.md#r6). The signing *device* keeps only its seed and is asked once. With two, three or five parties, a verifier reads 7.2 to 8.5 kB per party beside those proofs, about 2 kB less than for a balance proof plus a separate 2.9 kB signature. The price is a larger circuit and much more work for the device. Our security proofs are for classical attackers.

## The idea

### A balance proof is nearly a signature already

We start from the [lattice balance argument](../commitments/field-challenge-stateless-balance.md) of these notes, which we call the balance page. Each of $k$ parties has a hidden net value $v_i$, its spends minus its outputs, and together they must show that these add up to a public $V$.

A party publishes *rows*, which are Module-LWE samples under its own short secret, encoded so that a row can hide an element of a large field, called a *word*. Its first rows form a key, made for this payment alone. They go into an *advert*, which the party prepares in advance, with an *early proof* that ties $v_i$ to its notes. Later, $k$ adverts are gathered into a *roster*, and each party gives an *answer*: a single Fiat–Shamir response that proves linear relations among its words.

Take two parties. Each makes a fresh row, whose word $\nu_i$ serves as a pad. They send each other these pads, encrypted, and announce the sum $\Upsilon=\nu_1+\nu_2$. A hash of everything so far gives a challenge $x$. Each party then reveals $Y_i=\nu_i+xv_i$ and proves it correct with its answer, and the verifier checks that

```math
Y_1+Y_2=\Upsilon+xV.
```

If the values do not balance, at most one $x$ passes, even if the parties lied about $\Upsilon$.

Only someone who knows the secret can answer, and the response hashes the whole transaction. So an answer is already a signature, but under a key that has nothing to do with the owner of the notes.

### Shift the owner's key

Let an address be the hash of a long-term key $t_0=As_0+e_0$, whose secret $s_0$ stays in the device. The *host*, the computer that drives the device and makes proofs, draws short $s_1$ and $e_1$ and builds its advert on

```math
t_0+As_1+e_1=A(s_0+s_1)+(e_0+e_1).
```

By Module-LWE this key looks uniform, so it hides the owner. The host can compute it and can show, in the early proof, that it is a short shift of the key that owns the spent notes. But only the device knows $s_0+s_1$, so only the device can answer.

The host must now prepare rows under a secret that it does not know. It needs them for the value and for the pads, and we treat the two differently.

### Five tags bind the value under any key

The balance page keeps the value in a second block of rows. We keep it in the first row of the key itself. The danger is that a malicious party chooses its own key, and might find one that opens to two different values.

So five more rows of the key hide words $\mu_1,\ldots,\mu_5$. The party commits to these words and to its value $v$, hashes the key and the commitment to five challenges $\chi_l$, and publishes five *tags* $\mu_l+\chi_lv$. The early proof shows that the tags agree with the commitment, and the answer shows that they agree with the rows.

An opening of the key to any other value matches all five tags for exactly one choice of the challenges, out of more than $2^{690}$. And openings are short vectors, so we can count them. Treating unit multiples as one, we get a bound that holds for every key and is about $2^{559}$ on average over $A$. Each try at a key therefore succeeds with probability about $2^{-131}$ at most (Lemma 2). We have only counted, so the binding needs no lattice assumption.

### The host makes pads without the device

A pad must be new for each roster, since $\nu+xv$ and $\nu+x'v$ together reveal $v$. Each new pad needs a new row, and the host needs it before the device is asked.

So the device exports, once, 144 more samples under $s_0$. The host shifts them by $s_1$, combines them with small coefficients hashed from the advert and the roster, and adds fresh noise. The result is another sample under $s_0+s_1$. We take the coefficients to be the ternary digits of a uniform vector. A reduction of [Boneh, Lewi, Montgomery and Raghunathan](https://eprint.iacr.org/2015/220) then shows that all the rows made this way look independent, under a second Module-LWE assumption (Lemma 6).

## What we prove

Section A defines the games and each advantage $\varepsilon$, and Section B specifies the scheme. We treat the early proof as ideal. We also assume static corruption, accurate sampler tables, and a uniform setup from seeds that nobody could choose. A game makes $Q$ classical queries to a random oracle, those of honest parties and the verifier included. The attacker faces $N_k$ honest keys and $n_h$ honest adverts, and sends each up to $Q_s\le 2^{64}$ requests. The figures below are the theorems of Section D, [evaluated in floating point](../../code/signing/authority-balance-answer/constants.out) for a verifier that accepts our three parameter sets with Gaussian secrets (Section F). Terms that come from the setup are summed over the three sets.

**Balance** (Theorem 1). Even if every party is corrupt, an unbalanced transaction passes with probability at most

```math
\varepsilon_{ext}+2^{-131}+Q2^{-128.08}+Q^22^{-256}.
```

**Spend authority** (Theorem 2). Suppose that no other kind of advert on the ledger can spend notes held under our addresses. Then malicious hosts forge a spend with probability at most

```math
\varepsilon_{ext}+2\varepsilon_{cr}+N_k\big[2\varepsilon_{prf}+\varepsilon_{lwe}+Q_s2^{-163}+Q^22^{-253}+Q2^{-138}+\sqrt{Q\varepsilon_{sis}}\big].
```

The square root comes from the forking lemma, so this reduction to Module-SIS is not tight. The oracle terms alone reach 1 near $Q=2^{127}$ for one key, and near $2^{108}$ for $2^{30}$ keys. The hypothesis matters: if a ledger also let the balance page's adverts spend the note, the host could spend it alone.

**Hiding and non-malleability** (Theorem 3). Let $\varepsilon_1$ be the sum of simulation errors and advantages against the primitives that Section D writes out. Adverts and answers hide their owners, and of the values they reveal only the honest parties' total in each transaction that all its honest parties have answered. So a party whose partners are all corrupt does reveal its value. The attacker's advantage in learning more is at most $`\varepsilon_1+n_h\varepsilon_{cca}+n_hQ_s(2^{-256}+k\delta_{kem})`$. A transaction that lacks an honest party's answer passes with probability at most $\varepsilon_1+n_h2^{-979}+Q2^{-128.4}$. This theorem treats the notes as ideal too, and we leave its composition with a real note scheme open.

The two counts of Lemma 2 are [proved in Lean](../../lean/signing/authority-balance-answer), for any key over $\mathbb{Z}[X]/(X^d+1)$ with $d$ a power of two, and the first also at our ring, field and dimensions. The first is stated in terms of the number of short lattice points, and the second assumes that $A$ is sparse in the sense of Section C. Lemma 1 supplies both on paper. In Lean, sparseness has an instance at our widths only for secrets of rank up to 5. Theorems 1 to 3 are proved on paper.

## What it costs

The table compares ways of doing both jobs for $k=2,3,5$ parties. Tachyon's verifier reads about 128 bytes per action and 64 per transaction for them.

| Approach | Proof can precede signing | Read beside the proof, per party | Hash calls added to the circuit |
| --- | --- | --- | --- |
| This page, Gaussian secrets | yes | 7.2, 7.6, 8.5 kB | about 1,160, or 470 |
| This page, ternary secrets | yes | 6.6, 6.9, 7.9 kB | about 1,080, or 430 |
| The balance page, plus a [signature by list rejection](../keys/list-rejection-signature.md) | yes | 9.3–10.6 kB | about 830, or 240 |
| The balance page, plus [ML-DSA-87 under a shifted key](../keys/stock-verifier-key-shift.md) | yes | 13.6–14.9 kB | 525, or 249 |
| [Committed pads](../commitments/masked-sum-balance.md), with a [line signature](aes-line-signatures.md) or [ladder hypertree](ladder-hypertree-signatures.md) checked inside the proof | no | 33 bytes, plus 40–64 per transaction | 174–640 |

The last column is what spend authority adds to a circuit over a binary field, in units of one BLAKE3 compression. Where it has two figures, the ring arithmetic is done with adders in the first, and on [the product lane](product-lane-signature-proof.md) in the second. Our tags and commitments add about eleven calls, plus one for every two actions. Most of our cost is not hashing but the product $As_1$.

Our bytes come from [a prototype](../../code/signing/authority-balance-answer) in which the KEM and the early proof are ideal. Our circuit costs are estimates, scaled from the circuit in the fourth entry (Section F). The third and fourth entries simply add one signature per party to the balance page's bytes, and are not schemes that we have proved. Our Module-LWE instances have block size at least 625 by the core-SVP estimate, against 624 for ML-DSA-65.

The last entry shows the price of proving early without state. If the proof can wait for the partners and the signature, and each wallet remembers the sessions that it has answered, both jobs take far fewer bytes than ours.

Against the two lattice signatures in the table, we save bytes and make a different promise about privacy. Their unlinkability needs no lattice assumption and holds against someone who has every seed, but it is proved for only two signatures per shifted key with list rejection, and for one with ML-DSA. Our hiding rests on Module-LWE and on the host's secrets, and it covers up to $2^{64}$ requests per advert.

Both of those signatures also have bounds against quantum attackers, and much lighter devices. The shifted ML-DSA signer takes [13.3 million cycles](../../code/keys/stock-verifier-key-shift/device/emulate.out) on an emulated Cortex-M4 and exports 5.9 kB to its host. Our device [exports](../../code/signing/authority-balance-answer/costs.out) 70 to 71 kB and works with a matrix of 0.9 to 1.0 MB. An answer [takes](../../code/signing/authority-balance-answer/time.out) 21,000 to 42,000 ring products on average, depending on the set. In the prototype that is 0.3 to 0.5 s on one core of a Xeon 8375C, a host processor.

Verification takes 29 to 78 ms per party on that core, against [6 to 8 ms](../../code/commitments/field-challenge-stateless-balance/closes_times.out) for the balance page alone. Off chain, a host sends each partner a KEM key and a further 1.7 kB with ML-KEM-1024, besides its advert and answer.

## Where it stops

Losing, restoring or cloning a wallet leaves the three theorems intact, provided that hosts compute bit for bit alike and each build of the device has its own name (Proposition 4). But the theorems do not stop an advert that spends nothing, such as a payee's, from landing in two transactions. That repeats its notes, burns one of the payments and links the two.

The device signs for a roster of adverts, and cannot tell whose they are. An owner who gives up more than a share of the fee must therefore check the partners' identifiers out of band. Timing and faults are outside our model, and a fault in our device can reveal its key. Section E describes each of these limits.

An advert is made for one account and one value of $k$. Since $k$ is at least 2, a wallet acting alone needs two adverts, about 14 kB in all. Observers learn $k$, whether the secrets are Gaussian or ternary, and how the actions divide among the adverts. They also learn that at most $k$ accounts spend. The scheme has no hidden assets and no way to blame a party that disrupts it. Our parameters aim at an error of about $2^{-128}$ per query, and one seed that hides the value has 192 bits.

## Related work

The two signatures that we merge are the spend authorization and binding signatures of Sapling and Orchard. MatRiCT ([Esgin et al.](https://eprint.iacr.org/2019/1287)) and MatRiCT+ ([Esgin, Steinfeld and Zhao](https://eprint.iacr.org/2021/545)) prove both balance and authority from lattices, for a single prover.

[Alkeilani Alkadri et al.](https://eprint.iacr.org/2020/1149) rerandomize the keys of lattice signatures to build deterministic wallets, and [Hu](https://eprint.iacr.org/2023/062) and [Deegan, Fitzwater, Gur and Nugent](https://eprint.iacr.org/2026/380) also build such wallets from lattices. [Eaton, Stebila and Stracovsky](https://eprint.iacr.org/2021/963) blind a variant of Dilithium by adding a second short secret to the key, as we do, and also get unlinkability from Module-LWE. [Celi et al.](https://eprint.iacr.org/2023/1524) survey signatures with randomizable keys.

Through the balance page we use the lossy keys of [Kiltz, Lyubashevsky and Schaffner](https://eprint.iacr.org/2017/916), the short invertible elements of [Lyubashevsky and Seiler](https://eprint.iacr.org/2017/523), and the treatment of aborts by [Barbosa et al.](https://eprint.iacr.org/2023/246) The lock on answers in Section B follows the all-or-nothing encapsulation of [Chotard et al.](https://eprint.iacr.org/2020/197)

## A. Notation, assumptions and games

We take the prover (Prove), its verifier and simulator, and the notation from [the balance page](../commitments/field-challenge-stateless-balance.md). Lemmas A1 to A3 and B1 to B11 are that page's. Here is what we need most.

### Rows and openings

The ring is $R=\mathbb{Z}[X]/(X^d+1)$ with $d=128$, and the *places* of an element are its values at the $d$ complex roots of $X^d+1$. With $g=1+X+X^{31}-X^{32}-X^{64}$, the quotient $F=R/gR$ is a field of prime order $N\approx 2^{138.12}$. Its elements are the words, and $\phi:R\to F$ is the quotient map. The modulus $q\equiv 5\bmod 8$ is a prime below $3^{18}$.

A row starts from a sample $\bar{b}=\langle a,s\rangle+E$. A *plain row* takes $G=1$ and $\Gamma=\bar{b}$. A *word row* takes $G=g$ and $\Gamma=g\bar{b}+\mathrm{rep}(r)$, where $\mathrm{rep}(r)$ is a short representative of a uniform $r\in F$. In both cases $\Gamma=G\langle a,s\rangle+\epsilon$ for a short $\epsilon$. The row is posted as $u$, the fractional part of $\Gamma/q$ in units of $1/D$. The integer part $\psi$ stays hidden, and the row's word is $\mu=-\phi(\psi)$. Both $u$ and $\mu$ are functions of $\bar{b}\bmod q$ and $r$ (Lemma B1), which is why a host can compute them without $s$.

A *statement* is a list of rows, beginning with the key, and a linear system $L\mu=U$ on their words. A proof has a challenge part of norm at most $\tau$, a response of weighted norm at most $B$, and an error of norm at most $\beta$ on each row outside the key. What we extract from such proofs is an *opening* $(c,z,f,I)$, with $c\in R$, $z\in R^n$ and, on each row, an $I\in R$ such that

```math
c\,u/D=G\langle a,z\rangle/q+f-I.
```

It must have $\phi(c)\ne 0$ and be short: $|c|\le\tau'$, $`\Vert(z,f)\Vert_{*}\le B'`$ on the key, and $|f|\le 2\beta$ on each other row. On row $l$ we put $m_l=-\phi(I_l)$, and the opening's word there is $m_l/\phi(c)$. Two openings have *one slope* if $c'z=cz'$, that is, if they claim the same secret $z/c$.

We make three changes to the proof system.

1. The key has $M$ rows, whose vectors $a_l$ are the rows of a uniform $A\in R_q^{M\times n}$. Rows $l=0,\ldots,5$ are word rows ($G_l=g$), the rest are plain ($G_l=1$), and there is no second block $t_2$. The weighted norm is $`\Vert(z,f)\Vert_{*}^2=|z|^2/s_z^2+\sum_l|f_l|^2/s_l^2`$, with a width $s_l\ge s_y/q$ for each row. Here $s_z$ and $s_y$ are the widths of the prover's masks for the secret and for that row's noise. (With a numeral for an index, $s_0$ and $s_1$ are always secrets.)
2. The distributions of $s$ and $E$ are those of Section B. Correctness and Lemmas B2, B3 and B9 do not depend on them.
3. Lemma B7 finds an opening among proofs for $`n^{*}`$ distinct challenges at one hash input. We use it with $`(n^{*},\tau',B')=(816,\mathrm{rk}(4)\tau,\mathrm{rk}(16)B)`$, where $\mathrm{rk}(j)=\sqrt{2j/(j-1)}$. Its proof holds with the Ramsey bound $R(4,16)\le\binom{18}{3}=816$.

Put $d_0=(n+M)d$, $s_f=\max s_l$ and $B_z=B's_z$. Let $n_c$ count the $c\in R$ with $|c|\le\tau'$, and put $n_1=n_c(d_0+1)/2d$. Our parameters satisfy $q>4d$, $`\sqrt{2}B's_f<1`$, $`1\le\tau'<\sqrt{q}`$ and $`2\tau'B_z<q`$. The prover's rejection constant is $\bar{M}=32$, and it makes at most $2^{13}$ tries, or *passes*. We assume that its table-driven sampler, the *kernel*, has error at most $\eta_0=2^{-16}$.

### Assumptions

Put $\sigma=3.19$, $\sigma_2=128$, $n_2=8$ and $m_2=18n_2=144$, and let $`\mathcal{D}_{\sigma}`$ be the discrete Gaussian of width $\sigma$. Secrets come from a distribution $\mathcal{S}$. In the *Gaussian sets* it is $`\mathcal{D}_{\sigma}`$, and $\sigma_s=\sigma$. In the *ternary sets* it is uniform on $`\{-1,0,1\}`$, with variance $\sigma_s^2=2/3$. The width 3.19 and both distributions of the secret are customary in homomorphic encryption ([Albrecht et al.](https://eprint.iacr.org/2019/939); [Bossuat et al.](https://eprint.iacr.org/2024/463), Table 5.2). We assume the lattice problems below directly at our parameters, without appeal to a worst-case reduction. They stand on rung 3 of [the assumptions in note 000001](../../../000001-threshold-ml-dsa/ideas/ground/assumptions.md): the problems under ML-DSA, at other distributions and sizes.

- $`\varepsilon_{lwe}`$ is the advantage against decision Module-LWE of rank $n$ with exactly $M+m_2$ samples, secret from $\mathcal{S}$ and noise from $`\mathcal{D}_{\sigma}`$. For the Gaussian sets this is the normal form with 155 samples, to which [Langlois and Stehlé](https://eprint.iacr.org/2012/090) reduce the problem with uniform secrets (Definition 4.23 and Lemma 4.24). That reduction does not cover the ternary sets.
- $`\varepsilon'_{lwe}`$ is the advantage against decision Module-LWE of rank $n_2$ with up to $8Q$ samples, a uniform secret and noise from $`\mathcal{D}_{\sigma_2}`$.
- $`\varepsilon_{sis}`$ is the probability of finding, for a uniform $A'\in R_q^{M\times(n+1)}$, an $x\ne 0$ with $(A'\mid I)x=0\bmod q$ and $`|x|\le\beta_{sis}`$. This is Module-SIS in normal form ([Baum et al.](https://eprint.iacr.org/2016/997), Definition 1).
- $`\varepsilon_{prf}`$ and $`\varepsilon_{prg}`$ are the advantages against a PRF and against a generator $\mathsf{G}$ from 192 to 1,264 bits. A hash $\mathsf{h}$ has collision advantage $`\varepsilon_{cr}`$, and $\mathsf{h}(salt,\cdot)$ hides its input up to $`\varepsilon_{hide}`$.
- The KEM is as on the balance page, with many-challenge IND-CCA advantage $`\varepsilon_{cca}`$ and failure rate $`\delta_{kem}`$. Its public keys have 256 bits of min-entropy.
- The early proof is ideal: zero knowledge with total error $`\varepsilon_{zk}`$, and exactly extractable with total error $`\varepsilon_{ext}`$. Each early proof uses fresh randomness, even when the same advert is proved again. The reductions of Theorem 2 call the extractor, so there we take it to be efficient and not to rewind the adversary. Theorem 1 takes $`\varepsilon_{ext}`$ against unlimited time.

Each advantage is taken at the running time of the whole game, with its honest parties and extractions, and $`\varepsilon_{sis}`$ at twice that time.

The random oracle $H$ has separate domains such as $`H_{row}`$. Its outputs in $F$ or $R_q$ are exactly uniform, and its digests have 256 bits, as does the key $hk$ of Section B. Secrets and noise are sampled exactly, from streams of any length that $H$ and the PRF supply. All queries are classical, and $Q$ includes those of honest parties and of the verifier. Neither $\mathsf{G}$, $\mathsf{h}$ nor the relation of the early proof queries $H$, and $\mathsf{G}$ is fixed independently of the setup.

### Games

A party is a device and a host. The device is a function of its seed, its *build* (a named implementation, Section B) and one request. The host holds an *export* derived from the seed, and is trusted for privacy but not with funds. There are $N_k$ honest keys, one for each device and account.

A *list* $\mathcal{G}$ names the actions of one advert, each as (local index, type, note commitment). A *valued spend* is a spend of nonzero value. A party's *rank* is its position in the roster, and a *context* is a roster, a public balance $V$ and a message. Anyone, the *finisher*, can assemble the answers to a context into a *close*, which the verifier Ver checks.

**Balance.** All parties are corrupt. The adversary wins if Ver accepts and the values extracted from the early proofs have $\sum v_i\ne V$.

**Authority.** The adversary gets every export and makes up to $Q_s$ requests to each key. It wins if Ver accepts a close in which the extracted list of the advert at rank $i$ has a valued spend under an honest address $ak$, although the device of $ak$ never answered a request with this advert, context, rank and list. Each request names a build. Ver accepts only parameter sets of Section B. On a ledger with other kinds of advert, the adversary also wins if the ledger accepts one whose extracted list has a valued spend under an honest $ak$. It may then use the devices of those kinds too, which take their keys from the same seeds, by the same PRF, under their own, different address parameters $ap$.

**Hiding.** This is the game of Section C.1 of the balance page, extended to owners. The adversary asks for up to $n_h$ adverts, each on a pair of inputs (parameter set, owner, list, value, $coin$) that is new on each side, and a secret bit selects the side. Repeating a pair returns the same advert with a new early proof. The adversary sends each advert up to $Q_s$ requests for first flows and answers, which it may repeat, and guesses the bit. A context is *complete* once all its honest members have answered. Its honest sum is then revealed, so the game ends with a random guess just before a context with different honest sums on the two sides becomes complete.

Both sides of a pair use the same parameter set, and a request for an answer names the build that serves it, on either side. The adversary also gets every signing secret $`(s_0,e_0,e'_0)`$, though not the keys $hk$ and $ck$ below, and a device answers only its own host. The adversary may make any answer fail, as when an owner declines or a device is absent. No other failure occurs, so the game does not cover a decline that depends on the hidden value.

Notes are ideal in this game, because the binding of real notes would force the two sides to be equal. The public actions (nullifiers, output commitments and ciphertexts) are opaque handles, the same on both sides. A private table links each to one note opening on the chosen side, and conditions E0 to E2 and the device read that table. So the game measures what adverts, flows and answers add to what the notes themselves reveal.

**Non-malleability.** The adversary asks for honest adverts, first flows and answers in the same way. It wins if Ver accepts a context that some honest member has not answered.

## B. The scheme

A payment has three stages. The host makes its advert and early proof alone. Once there is a roster, the hosts exchange pads in a *first flow*. Then each host sends its device one request and passes on the answer. Many of the rules below prevent a particular attack, and Section E shows what happens without them.

### Parameters and keys

The *address parameters* $ap$ name the network, $d,g,q,n,M,n_2$, the distributions, $A$ and a uniform $A_2\in R_q^{m_2\times n}$. They fix, bit for bit, the PRF, the samplers of the key, the expansion of $A$ and $A_2$, and the encoding of $t_0$ in $\mathsf{h}$. Any change makes a new $ap$, and hence an independent key.

A *parameter set* $pp$ serves exactly $k$ parties, where $2\le k\le 2^{11}$. To $ap$ it adds the protocol identifier, $k$, a uniform $`\mathbb{F}_2`$-linear map $M_c$ from $52+5\cdot 139$ bits to 1,264, the KEM, the numbers $`n_{\ell},\lambda^{*},b_s,b_r`$ used below, and all row types, widths, bounds, kernels and encodings. It fixes the number and length of all rows and words, and everything that a host computes, bit for bit. The device and Ver hold a finite list $\mathcal{P}$ of sets, each named by $H(pp)$.

The device derives $`(s_0,e_0,e'_0,hk,ck,nk)=\mathrm{PRF}(seed;ap,\text{account})`$, with $s_0$ from $\mathcal{S}$ and the noise from $`\mathcal{D}_{\sigma}`$, and puts

```math
t_0=As_0+e_0,\qquad t'_0=A_2s_0+e'_0,\qquad ak=\mathsf{h}(ap,t_0).
```

Notes commit to the address $ak$, and bind the nullifier key $nk$ as the note scheme does. The key $ck$ supplies the device's randomness, and $hk$ supplies the host's, apart from that of the early proof. The export is $`(t_0,t'_0,hk,nk)`$.

### The advert and its early proof

For a list $\mathcal{G}$ of net value $v$, the host computes $`\xi=H_{\xi}(hk,pp,ak,v,\mathcal{G},coin)`$, where $coin$ is an optional random string. From $H_k(pp,ak,\xi)$ it derives the shift $`(s_1,e_1,e'_1)`$, distributed like the key's secrets, together with $r_0,\ldots,r_5\in F$, a seed $sd$, a $salt$, a KEM key pair with public key $pk$, and a PRF key $lk$.

The *key rows* are made from $\bar{b}=t_0+As_1+e_1$ and the $r_l$. They are posted as $t$ and have words $\mu_0,\ldots,\mu_5$. These words come out random, so a public offset $o$ moves the first to $v$. The host also commits to the value and the other five words in $cw$, and to the list in $gd$:

```math
o=v-\mu_0,\qquad cw=\mathsf{G}(sd)\oplus M_c(v,\mu_1,\ldots,\mu_5),\qquad gd=\mathsf{h}(salt,\mathcal{G}).
```

Here $M_c$ reads $v+2^{51}$ in 52 bits and each word in 139. The challenges are $`\chi=H_{\chi}(pp,t,o,cw,gd,H(pk))\in F^5`$, and the tags are $tag_l=\mu_l+\chi_lv$. The advert is $adv=(t,o,cw,gd,H(pk),tag)$, with identifier $id=H(pp,adv)$.

The early proof is labeled with $id$, and is part of the proof of the party's actions, which makes the note scheme's own checks. Beside the inputs of those checks, its public inputs are $t$, $cw$, $gd$, the tags, the public actions and $\chi$, which Ver recomputes. It shows four things about one witness.

- **E0.** $gd=\mathsf{h}(salt,\mathcal{G})$, and the public actions are exactly those of $\mathcal{G}$.
- **E1.** $cw$ opens to $(v,w)$ under a 192-bit seed, with every $w_l\in F$ and $tag_l=w_l+\chi_lv$, where $v\in[-2^{51},2^{51})$ is the net value of the list.
- **E2.** Every valued spend opens to $ak=\mathsf{h}(ap,t_0)$, for one and the same $t_0$.
- **E3 (the link).** For the $t_0$ of E2, there are $s_1$ and $res$ with $res\equiv\lfloor qt/D\rceil-G(t_0+As_1)\bmod q$, row by row, and with $|s_1|\le b_s$ and $|res|\le b_r$ over the integers.

A host with no valued spend needs no device. It acts as the device of one more key, drawn from $H(hk,ak)$. That key is never given out as an address, and it counts in $N_k$ for Theorem 3 only.

### Roster rows

A roster has the label $lab=H(pp,\text{ids})$, with $V$ added to the input if $k=2$. For it the host makes $`n_{\ell}`$ *roster rows*. If $k\ge 3$, party $i$ has two word rows for each partner $j$, for the pads $`p_{ij}`$ and $`\nu_{ij}`$ (the balance page calls the second a blinder). If $k=2$, it has one word row, for $\nu_i$, and two plain rows. Together with the tags, these rows almost always leave room for only one slope (Lemma 3), and that is what binds the pads.

For $a'\in R_q^{n_2}$, let $\mathrm{dig}(a')\in R^{m_2}$ be its balanced ternary digits, and let $\mathsf{D}$ be the matrix with $`\mathsf{D}\,\mathrm{dig}(a')=a'`$. One query $`H_{row}(pp,id,lab,ctr)`$ gives $`a'_1,\ldots,a'_{n_{\ell}}\in R_q^{n_2}`$, and $\Theta$ is the matrix with rows $`\theta_j=\mathrm{dig}(a'_j)`$. Since $\Theta$ will multiply noise, we screen it with an exact test whose acceptance implies $`\lambda_{max}(\Theta_{\iota}\Theta_{\iota}^{*})\le\lambda^{*}`$ at every place $\iota$. Everyone takes the least $`ctr<2^8`$ that passes, and refuses if there is none.

Row $j$ has the vector and sample

```math
a=A_2^T\theta_j,\qquad\bar{b}=\langle\theta_j,t'_0+A_2s_1+e'_1\rangle+e''_j,
```

where $H_k(pp,ak,\xi,lab)$ gives every $`e''_j`$, from $`\mathcal{D}_{\sigma_2}`$, and every $r$. So all rows have the secret $s=s_0+s_1$. The noise is $E=e_0+e_1$ on the key, and $`E=\langle\theta_j,e'_0+e'_1\rangle+e''_j`$ on roster row $j$. The rows are summarized by the digest $`dg_i=H(pp,adv_i,lab,i,\text{all }n_{\ell}\text{ posted rows})`$.

### The first flow and the lock

The host runs the first flow and the lock as in Section C.2 of the balance page, with $lk$ in place of $sk$. Before sending anything, it refuses the roster unless there are exactly $k$ canonical adverts, its own among them, with strictly increasing identifiers, distinct keys $t$, and distinct KEM keys that match their digests.

It then sends each partner a *post*, $`post_{ij}`$. This holds $dg_i$, a KEM ciphertext, its pads for that partner encrypted under the encapsulated key, and a 256-bit check on all three. As in Section D.2 of the balance page, the digest stands in for the roster rows, both here and in the string $X$ below.

The rows themselves travel later, in the *body* of the answer, which also holds the response and the values $`(P,\Upsilon,Y_{ij})`$ and $Z_i$ defined below. The *lock* encrypts the body under a key hashed from shares, which the partners release only when they answer the same context themselves. Its nonce is $bn$, the public name of the device's build.

The context is named by $ctx=H(lab,V,msg)$. Since the answer is also the spend signature, $msg$ must be the canonical encoding of all the transaction's effects: the identifier of the consensus rules, a finite expiry height, all transparent inputs and outputs, all nullifiers, and the pairs (commitment, ciphertext) in the order of the actions. It holds no proof, post or answer.

### The request and the answer

The host refuses to answer if any incoming post is not canonically encoded or fails its check. Otherwise it decrypts the posts and forms, for each partner, the sums of pads $`P=p_{ij}+p_{ji}`$ and $`\Upsilon=\nu_{ij}+\nu_{ji}`$. It also computes a 256-bit nonce $nc=\mathrm{PRF}(lk;ctx,i,bn,\text{all posts of its view})$, which only the device sees. The request $rq$ holds:

- the name of $pp$, the account, $bn$ and $coin$;
- the note openings of $\mathcal{G}$ with their memos, but no anchors or paths (the notes' encryption randomness derives from their openings);
- the roster, as adverts without early proofs, sorted by $id$, with its KEM keys;
- $V$, $msg$, every $(dg_j,P,\Upsilon)$, and $nc$.

The device takes $pp$ from its own list $\mathcal{P}$. It refuses any encoding but the canonical one that $pp$ fixes, and any $bn$ but its own. Then it does the following.

1. It rebuilds $\xi$, $v$, $adv$, $lab$, $ctx$ and every vector, row and word. It applies the host's tests on the roster and checks E2, and recomputes the pairs (commitment, ciphertext) of its outputs in $msg$. It never refuses because of $(P,\Upsilon)$.
2. It shows the owner $v$, the spends, the outputs (with change recognized by its key), $k$, $V$, every transparent output, the fee, the expiry and the partners' identifiers.
3. For each partner it derives the challenge $x=H_x(X)$, where $X=(pp,\text{both ranks},\text{both }adv,lab,\text{both }dg,P,\Upsilon)$ in rank order, and puts $`Y_{ij}=\nu_{ij}+xp_{ij}`$. It masks its value as $`Z_i=v+\sum_jp_{ij}`$. So each pair runs the two-party check on its pads $p$, to show that $P$ is their true sum. If $k=2$ there is no $p$, $P$ or $Z$: $X$ holds $V$, and $Y_i=\nu_i+xv$.
4. It runs Prove once, with witness $S=(1,s,\epsilon)$, label $ctx$ and randomness $\mathrm{PRF}(ck;rq)$. The statement is $(adv_i,lab,i,\text{all rows},L,U)$, whose system expresses the five tags, every $`Y_{ij}`$ and $Z_i$, with $\mu_0+o$ in place of $v$.

The host pads the body to a fixed length, locks it, and releases its partners' shares. The body holds $\bot$ only if Prove output $\bot$. If the device or the owner refuses, is absent or fails, the host sends nothing, neither body nor shares. If any part of the true answer did leave, it counts as the answer.

### Verification

Ver is the balance page's verifier. It reads one $`(P,\Upsilon,Y_{ij})`$ per pair and sets $`Y_{ji}=\Upsilon+xP-Y_{ij}`$. It verifies the early proofs and the $k$ responses, and checks that $\sum Z_i-\sum P=V$ in $F$. If $k=2$, it instead sets $Y_2=\Upsilon+xV-Y_1$, and there is no sum to check. In both cases it requires $`|V|<2^{63}`$, so that balance in $F$ is balance over the integers.

Ver takes no count from the transaction. It checks that $pp\in\mathcal{P}$ and that the roster has exactly the $k$ members that $pp$ names. Every advert, post, answer and close must have exactly the layout fixed by $pp$ and the rank, with one term for each party and each pair. Each action must lie in exactly one advert, and each statement must hold exactly $`M+n_{\ell}`$ rows and the full system. All integers are range-checked before norms are taken over $\mathbb{Z}$.

Ver recomputes $\chi$, $ctr$ and one $dg_i$ per party, and computes $msg$ from the transaction itself.

## C. Lemmas

### Counting the openings of any key

Two openings of a key that have the same $c$ differ by a point of a lattice that depends only on $A$. This is why we can count openings without knowing the key. The lattice, $\Lambda$, consists of the pairs $(z,f)\in R^n\times(q^{-1}R)^M$ with $I_l=G_l\langle a_l,z\rangle/q+f_l\in R$ for all $l$. Let $`\#\Lambda(r)`$ be the number of its points of weighted norm at most $r$, and put $r_1=\sqrt{2}B'$.

[The balance page](../commitments/field-challenge-stateless-balance.md) needs $\Lambda$ to have no nonzero point of norm at most $r_1$. We tolerate something like $2^{100}$ of them, and ask only that each one change one of the key's six words. So let $\Lambda_0$ be the sublattice with $\phi(I_l)=0$ for $l\le 5$, which has index at most $N^6$. We call $A$ *sparse* if $\Lambda_0$ has no nonzero point of norm at most $r_1$.

Three parts of Lemma A2 recur. By part (b), a ball of radius $B'$ holds at most $d_0+1$ points that are pairwise more than $r_1$ apart. By part (d), a nonzero ring element of norm below $\sqrt{q}$ is a unit modulo $q$. Part (e) uses the factorization $`qR=\mathfrak{p}_1\mathfrak{p}_2`$. If a vector $z$ is nonzero modulo $q$, its entries and $q$ generate an ideal $`J\in\{R,\mathfrak{p}_1,\mathfrak{p}_2\}`$, which we call its ideal, and for uniform $a$ the product $G\langle a,z\rangle$ is uniform on $J/qR$.

Since $\Lambda$ has covolume 1, we expect a ball to hold about as many points as its volume. For radius $r$ that volume is at most

```math
\mathcal{V}(r)=(2\pi er^2/d_0)^{d_0/2}s_z^{nd}\prod_ls_l^d.
```

Two corrections turn this guess into a bound. The first is the error $`e(b)=2\sum_{j\ge 1}\exp(-2\pi^2j^2/b^2)`$ of Poisson summation. With $\varsigma=B'\min(s_z,qs_l)/\sqrt{d_0}$, where the minimum runs over all key rows, put $`\mathcal{V}_1=\mathcal{V}(r_1)(1+e(5/\varsigma))^{d_0}`$. The second is the term $\delta'$ of Lemma B8(a), which accounts for the $z$ whose ideal is $`\mathfrak{p}_1`$ or $`\mathfrak{p}_2`$.

**Lemma 1 (counts).** $`\mathbb{E}_A\#\Lambda(r_1)\le 1+\mathcal{V}_1+\delta'`$, and $A$ is sparse except with probability $`\delta_A=\mathcal{V}_1N^{-6}+\delta'`$.

*Proof.* The proof of Lemma B8(a) bounds the mean number of short nonzero points. It counts the candidates $(z,f)$, by a Gaussian sum when $z$ has ideal $R$, and multiplies by the probability that a candidate lies in $\Lambda$. By Lemma A2(e) it covers $G=g$ too, which gives the first claim.

For $\Lambda_0$, suppose first that $z$ has ideal $R$. A word row now has $I_l=gI'$, so $qf_l=gu'$ with $\langle a_l,z\rangle\equiv-u'\bmod q$. This again has probability $q^{-d}$, but the Gaussian sum for $qf_l$ runs only over $gR$. That lattice has covolume $N$, and its dual is the image of $R$ under a map that shrinks norms by a factor of at most $`\max|g_{\iota}|\le 5`$. So Poisson summation bounds the sum, at any width $\varsigma'\ge\varsigma$, by $(\sqrt{2\pi}\varsigma')^d(1+e(5/\varsigma))^d/N$, and each of the six word rows gains a factor $1/N$. For the ideals $`\mathfrak{p}_i`$ we keep the count in $\Lambda$. $\square$

The next lemma is the heart of the balance argument. In it, $(v,w)$ is what a party commits to in $cw$, and $m'/\phi(c)$ is the value that an opening of its key claims.

**Lemma 2 (tags bind the value under any key).** Fix $A$ and any $t,o,v,w$. For an opening of the key $t$, put $m'=m_0+\phi(c)o$. The opening *meets the tags* if

```math
m_l+\chi_lm'=\phi(c)(w_l+\chi_lv)\qquad\text{for }l=1,\ldots,5.
```

Call $\chi\in F^5$ *bad* if some opening meets the tags with $m'\ne\phi(c)v$.

(a) The bad $\chi$ have density at most $`n_1\#\Lambda(r_1)/N^5`$. The mean of this bound over $A$ is at most $`\delta_1=n_1(1+\mathcal{V}_1+\delta')/N^5`$.

(b) If $A$ is sparse and $\chi$ is not bad, at most $n_1$ openings meet the tags, up to the units $\pm X^i$.

*Proof.* (a) The triple $(c,z,f)$ fixes every $m_l$. If $m'\ne\phi(c)v$, the opening meets the tags only for $\chi_l=(\phi(c)w_l-m_l)/(m'-\phi(c)v)$, and its $2d$ unit multiples give the same $\chi$. So we only have to count openings up to units.

For each of the $n_c$ values of $c$, the pairs $(z,f)$ lie in one coset of $\Lambda$ and in the ball of radius $B'$. Take a maximal set of them that are pairwise more than $r_1$ apart. It has at most $d_0+1$ members, and every pair is within $r_1$ of a member. So this $c$ has at most $`(d_0+1)\#\Lambda(r_1)`$ openings. Summing over $c$ and dividing by $2d$ gives the first bound, and Lemma 1 gives its mean.

(b) An opening that meets the tags now has $m'=\phi(c)v$, so $c$ fixes $m_0,\ldots,m_5$. Two such openings with the same $c$ therefore differ by a point of $\Lambda_0$, and by sparseness they are more than $r_1$ apart. So each $c$ has at most $d_0+1$ of them. $\square$

### The roster rows leave one slope

The value is now bound, but up to $n_1$ openings remain, and they might disagree about the pads. By Lemma B9, openings with one slope agree on every word row that has $`4\tau'\beta<1`$. So it is enough to rule out two slopes.

Two slopes give a short nonzero vector $\omega=c'z-cz'$. Both openings can extend to a roster row only if $G\langle a,\omega\rangle/q$ is close to a point of $R$, which is unlikely for a uniform $a$ (Lemma B8(c)). Our $a$ is far from uniform, since its 13 or 14 entries come from only $n_2=8$ random ones. But all that we need to be nearly uniform is the single ring element $\langle a,\omega\rangle$. For almost every setup, a leftover-hash argument gives this for all possible $\omega$ at once.

**Lemma 3 (one slope per roster).** Let $`\mathrm{vol}_d`$ be the volume of the unit ball in dimension $d$. For roster row $`j\le n_{\ell}`$, with error bound $\beta_j$, put $`U_j=\mathrm{vol}_d\cdot(4\tau'\beta_j+d/(2\sqrt{q}))^d`$, and let $U_0=\min U_j$. Put $\varrho_0^2=(nd/s_z^2+\sum_ld/(qs_l)^2)/4$ and

```math
\delta_B=n_c^2\big[\mathcal{V}(2\tau'B'+\varrho_0)q^d+2\mathcal{V}(2\tau'B'+\sqrt{dq}\,\varrho_0)q^{(1-n)d/2}\big]q^{-n_2d}/U_0.
```

Call an output of $`H_{row}`$ *bad* for a tuple $(t,o,v,w,\chi)$, as in Lemma 2, if for some posted roster rows two openings of all the rows meet the tags and have different slopes. Except with probability $\delta_A+\delta_B$ over $(A,A_2)$, the following holds for all tuples at once: if $\chi$ is not bad, the bad outputs have density at most $\delta_2=n_1^2\prod_j2U_j$.

*Proof.* We first list the possible $\omega$. Take two openings of the key with $\omega=c'z-cz'\ne 0$. Since $`|\omega|_{\infty}<q`$, it is also nonzero modulo $q$. Eliminating $t$ between the openings shows that $(\omega,c'f-cf')\in\Lambda$. By Cauchy–Schwarz at each place, this point lies in an ellipsoid $`\mathcal{E}_{c,c'}`$ whose squared axes in the weighted norm are $`2B^{\prime 2}(|c_{\iota}|^2+|c'_{\iota}|^2)`$, with mean at most $(2\tau'B')^2$. Let $\Omega$ be the set of $\omega\not\equiv 0$ that are the first part of a point of $\Lambda$ in some $`\mathcal{E}_{c,c'}`$. It depends only on $A$.

We count $\Omega$ by volume, according to the ideal $J$ of $\omega$. The candidates lie in $R^n\times(q^{-1}R)^M$, which has covering radius $\varrho_0$. Those with $`J=\mathfrak{p}_i`$ lie in the sublattice $`\mathfrak{p}_i^n\times(q^{-1}\mathfrak{p}_i)^M`$, which has index $q^{d_0/2}$ and, by Lemma A2(f), covering radius at most $`\sqrt{dq}\,\varrho_0`$. As in Lemma B8(c), the sum of the ellipsoid and a ball of radius $\varrho$ has volume at most $`\mathrm{vol}_{d_0}\cdot(2\tau'B'+\varrho)^{d_0}`$, and $`\mathrm{vol}_{d_0}\le(2\pi e/d_0)^{d_0/2}`$. A candidate lies in $\Lambda$ with probability $|J/qR|^{-M}$. So $`\mathbb{E}_A\sum_{\omega\in\Omega}|J/qR|`$ is at most $n_c^2$ times the bracket in $\delta_B$.

Now fix $\omega$. Over the choice of $A_2$, the vector $A_2\omega$ is uniform on $(J/qR)^{m_2}$. Two distinct digit vectors $\theta$ and $\theta'$ differ in some entry by an element of norm at most $`2\sqrt{d}<\sqrt{q}`$. That element is a unit, so $\langle\theta-\theta',A_2\omega\rangle$ is uniform on $J/qR$. Consider the distribution of $\langle a,\omega\rangle=\langle\theta,A_2\omega\rangle$ over $a'$. On average over $A_2$, its collision probability is at most $q^{-n_2d}+1/|J/qR|$, so its chi-square distance from uniform is at most $|J/qR|q^{-n_2d}$.

By Markov's inequality and a union bound over $\Omega$, all these distances are at most $U_0$, except with probability $\delta_B$. A set of uniform measure at most $U_j$ then has probability at most $U_j+\sqrt{U_0U_j}\le 2U_j$.

Finally, let $A$ be sparse and take two of the $n_1$ openings of Lemma 2(b), with different slopes. They fix an $\omega\in\Omega$ independently of the output of $`H_{row}`$. If both extend to row $j$, then $G\langle a,\omega\rangle$ lies in a set whose uniform measure is at most $U_j$, by the proof of Lemma B8(c). The rows are independent, so we multiply over $j$ and sum over the pairs. $\square$

### Simulating an honest party

The simulator of Lemma B6 makes a response without the secret and then programs the challenge. This is safe if the prover's first message $W$ is hard to guess. On each row, $W$ is a linear function of the mask, taken modulo 1 and rounded to units of $1/m$, where $m$ belongs to the row's type. Lemma B5 bounds the probability $\varepsilon_W$ of any one value, and our weaker notion of sparseness costs it a factor $N^6$.

**Lemma 4 (simulation).** Let $A$ be sparse and $2B'-\sqrt{Md}\max_l1/(2ms_l)\ge 2\sqrt{d_0}$. Then Lemmas B5 and B6 hold with

```math
\varepsilon_W=N^6(1+\sqrt{8})^{d_0}(\sqrt{2\pi}s_z)^{-nd}+2^{-d_0}.
```

*Proof.* In the proof of Lemma B5, the pairs that give one $W$ lie in a coset of $\Lambda$, and hence in at most $N^6$ cosets of $\Lambda_0$. Apply the packing bound of Lemma A2(c) to each. Lemma B6 uses sparseness only through Lemma B5. $\square$

Simulation also needs rejection sampling to hide the witness $S$. By Lemma B3, it does so when a constant $\mathcal{M}(S)$, computed from the Gram–Schmidt lengths of the vectors $X^igS$, is a little below $\bar{M}$. Our witness includes the host's shift, so a malicious host would like to steer it. But the device derives the shift for itself through $H$, and the host can only choose among random draws.

**Lemma 5 (rejection constant).** Put $`\sigma_{\ell}^2=2\sigma^2\lambda^{*}+\sigma_2^2`$. Let $`\mathcal{M}^{*}`$ be the constant of Lemma B4 for failure probability $\delta_T=2^{-256}$, with $\sigma^2$ replaced by $2\sigma_s^2$ on $s$, by $2\sigma^2$ on key rows and by $`\sigma_{\ell}^2`$ on roster rows.

(a) Fix the $r$ of every word row, and a $\Theta$ that passes its test. If $`(s_0,e_0,e'_0)`$, $`(s_1,e_1,e'_1)`$ and $e''$ are drawn independently, then $`\mathcal{M}(S)\le\mathcal{M}^{*}`$ except with probability $\delta_T$.

(b) Let $|\mathcal{P}|\le 4$. Take one honest key and an adversary who knows all its secrets. The probability that some request has $`\mathcal{M}(S)>\mathcal{M}^{*}`$ is at most $Q^22^{-254}$.

*Proof.* (a) Lemma B4 uses the distributions only through Lemma A1(c). The proof of that lemma needs only the subgaussian bound $`\mathbb{E}\,e^{\langle t,x\rangle}\le e^{|t|^2/2}`$, where $x$ is the vector of all entries, each divided by its width. A ternary entry has $(1+2\cosh t)/3\le e^{t^2/3}$, term by term, since $(2j)!/j!\ge 2\cdot 3^{j-1}$. Independent summands add their squared widths. The roster noise is $`\Theta(e'_0+e'_1)+e''`$, and the test on $\Theta$ gives $`|\Theta^Tt|^2\le\lambda^{*}|t|^2`$. So the joint moment generating function of the roster noise is at most $`e^{\sigma_{\ell}^2|t|^2/2}`$.

(b) At each new query to $`H_{\xi}`$ with this $(hk,ak)$, let the game compute the advert at once. It stops if $\xi$, $pk$, $H(pk)$ or $id$ stood in the corresponding slot of an earlier query by the adversary, which makes four times $Q^2/4$ pairs of queries. It also stops if two values of $\xi$ or two of $id$ agree, which makes twice $Q^2/2$ pairs. Each pair costs $2^{-256}$. Otherwise $\xi$ and $id$ determine each other from their first use.

We can therefore draw the witnesses in advance. For each set, draw the output of $H_k$ for the $i$-th $\xi$. Draw also the $j$-th *batch*, which holds all $`H_{row}(pp,id,lab,\cdot)`$ and $H_k(pp,ak,\xi,lab)$ for the $j$-th new pair of such an advert and a string $lab$. The key, output $i$ and batch $j$ are independent, and $ctr$ depends only on the vectors, so (a) applies to them. Every request uses a pair with $i+j\le Q$, and a union bound over these costs at most $|\mathcal{P}|Q^2\delta_T/2$. $\square$

The last lemma says that the export is enough to compute an advert's rows, that those rows look uniform, and that an honest host can prove its link. In it, $\hat{t}=\Gamma-q\psi$ is a row before rounding, which we treat as public because answers reveal it.

**Lemma 6 (rows from the export).**

(a) Every $(a,\hat{t},u,\mu)$, every statement and every refusal by the device is a function of the export, the request, $H$, and the build's name and list $\mathcal{P}$.

(b) Let $`(t_0,t'_0)`$ be computed from $(A,A_2)$ in any efficient way. Let an advert's $`(s_1,e_1,e'_1)`$ and all its $e''$ be fresh and used only in its samples $\bar{b}$, and let no query hold its $id$ before it is made. Then replacing all its $\bar{b}$ by independent uniform values costs $`\varepsilon_{lwe}+\varepsilon'_{lwe}`$.

(c) Let $\varepsilon_c$ be the probability that E3 fails when $\bar{b}$ is uniform and independent of $(s_1,e_1,r)$. For a key and an advert drawn independently, and a uniform $A$, E3 fails with probability at most $\varepsilon_c+2^{2-nd}$.

*Proof.* (a) Section B computes each $\bar{b}$ and $r$ from the export, and Lemma B1 gives the row and its word. The owner sees only the display, which holds no signing secret.

(b) One Module-LWE instance, with matrix $(A;A_2)$ and secret $s_1$, makes the key's samples and $`t'=t'_0+A_2s_1+e'_1`$ uniform and independent. The rest is Theorem 4.3 of [Boneh, Lewi, Montgomery and Raghunathan](https://eprint.iacr.org/2015/220), carried over to $R$. Write $t'=\mathsf{D}^Ts''+t''$ with $s''$ and $t''$ uniform. Since $\mathsf{D}\theta=a'$, the sample of a roster row is

```math
\langle\theta,t'\rangle+e''=(\langle a',s''\rangle+e'')+\langle\theta,t''\rangle.
```

This is a Module-LWE sample under $s''$, plus a term that the reduction can compute. So the reduction answers each query $`H_{row}(pp,id,\cdot)`$ with the vectors of new samples, and uses the values of those that belong to the accepted $ctr$. Each vector meets only one noise, because both are derived from $lab$.

(c) On the key, $\bar{b}=As+e_0+e_1$. Unless $s=0$ or $|s|>4\sigma\sqrt{nd}$, some entry of $s$ is a unit, and then $As$ is uniform given everything else. With the tail bound of Lemma A1(d), these two exceptions have probability at most $2^{2-nd}$. $\square$

## D. Theorems

Besides the conditions of Section A, we assume that $`4\tau'\beta<1`$ on the roster's word rows. For simulation we also assume the inequality of Lemma 4 and the conditions of Lemma B3: the witness has $d_1\le 5400$ integer entries, and $`\bar{M}\ge\mathcal{M}^{*}e^{4d\eta_0}(1+2^{-100})`$ for every build. At $n+M=24$, as in Section F, we have $`d_1=(25+n_{\ell})d`$, with $`n_{\ell}=2(k-1)`$ for $k\ge 3$. So Theorems 2 and 3 need $k\le 9$. For $k>5$, the assumption $`\varepsilon'_{lwe}`$ needs $`n_{\ell}Q`$ samples in place of $8Q$.

A *setup term* is one that is averaged over the setup. These include $\delta_A$, $\delta_B$, $\delta_1$ and a term $2^{-133}$, which bounds the probability that $M_c$ fails to make $cw$ binding. Someone who picks the setup among $T$ tries multiplies every setup term by $T$, which is why the seeds of $A$, $A_2$ and $M_c$ must be fixed without choice. The lattice reductions would also have to guess the try, which puts $T$ on $`\varepsilon_{lwe}`$ and $`\varepsilon_{sis}`$. If seeds fixed before the game are expanded through further domains of $H$, the bounds hold as stated: the reductions in Lemma 6(b) and Theorem 2 set $A$ and $A_2$ in those domains at the start, and the relation of the early proof takes $A$ and $M_c$ as constants.

The bounds are written for one parameter set. They extend to a list with $|\mathcal{P}|\le 4$ if we sum the setup terms over the list, and take the largest value of each remaining constant, such as $`\beta_{sis}`$. This covers the three Gaussian sets or the three ternary ones, but not all six together.

The theorems hold for any public $msg$. It enters the proofs only through $ctx$ and $rq$, and it is the same string on both sides of the hiding game.

### Balance

**Theorem 1 (balance).** For an adversary with unbounded time, classical queries and any keys, exports and devices, the advantage in the balance game is at most

```math
\varepsilon_{ext}+2^{-133}+\delta_A+\delta_B+Q\big(\delta_1+\max(\delta_2,815/N)\big)+Q^22^{-256}.
```

*Proof.* We name a small set of bad outputs for each query, and show that a close that avoids them all is balanced.

First, $cw$ binds. Opening it to two different $(v,w)$ prescribes the value of $M_c$ at a nonzero point. A pair of seeds and a difference in $(v,w)$ make at most $2^{383+52+695}$ cases, each of probability $2^{-1264}$, which is below $2^{-133}$ in all. So let each $cw$ fix at most one $(v,w)$, and let $A$ be sparse and the conclusion of Lemma 3 hold.

Next, exclude collisions between digests, which cost $Q^2/2^{257}$. Exclude also any query that returns a digest which an earlier input to $`H_{row}`$ or $H_x$ holds as $id$ or $dg$. There are at most $Q^2/4$ such pairs of queries, with at most two slots each. Each $id$ or $dg$ in Ver's inputs to these two domains now names a string that was hashed earlier. The bad outputs are as follows. Where a string, a pair $(v,w)$, a counter or a starred value is undefined or not unique, no output is bad.

- For $\chi$, they are those of Lemma 2, for the $(v,w)$ that $cw$ fixes.
- For $`H_{row}`$, they are those of Lemma 3, if $id$ names an advert whose $cw$ fixes a $(v,w)$ with $tag=w+\chi v$, and whose $\chi$ is not bad.
- For a pair's challenge $x$, the strings named by $dg_i$ and $dg_j$, with the values of $`H_{row}`$ at their labels, fix all the rows of both parties. Suppose that on each side the openings of these rows that meet the tags, for the $(v,w)$ that $cw$ fixes, have one slope. Then Lemma B9 gives each pad one value, which we mark with a star. If $`p_{ij}^{*}+p_{ji}^{*}\ne P`$, the one root of $`(\nu_{ij}^{*}+\nu_{ji}^{*}-\Upsilon)+x(p_{ij}^{*}+p_{ji}^{*}-P)`$ is bad. For $k=2$, the committed values and $V$ take the place of the $`p^{*}`$ and $P$.
- For a response's challenge $c$, suppose that no opening satisfies the statement's system. Then every challenge that can be answered is bad, and by Lemma B7 there are at most 815.

Each bad set depends only on the setup, on earlier queries and on values of $H$ in other domains, whether or not they have been queried yet. So for a fixed setup, Lemma A3(a) bounds the probability that some query returns a bad output. Averaging over $A$ gives the term in $Q$.

Now suppose that Ver accepts, extraction succeeds and no output is bad. By the checks on the layout, each statement holds all $`M+n_{\ell}`$ rows, the ones named by $dg_i$, and it has an opening that satisfies its system. By E1 this opening meets the tags. So its first word has $`\mu_0^{*}+o=v_i`$, and its pads are those that were fixed before $x$. Since $x$ is not bad, each $P$ is the true sum of its pads, and for $k=2$ we get $v_1+v_2=V$ at once. For larger $k$, the final check has one proved $Z_i$ per rank and one hashed $P$ per pair, so $\sum v_i=\sum Z_i-\sum P=V$. This holds in $F$, and since $`|\sum v_i-V|<2^{64}<N`$ it holds over the integers. $\square$

The proof uses neither E2, E3 nor the distributions of the secrets. It never rewinds the adversary, so it loses no square root. But it recovers strings from the digests $id$ and $dg$, so its bad sets depend on earlier queries and Lemma A3(b) does not apply. The balance page's bound against quantum queries, for up to five parties, therefore does not carry over.

To pass from balance to supply integrity, a ledger also needs E0 and the binding of notes, both of which rest on collision resistance.

### Spend authority

Rewinding a forger gives, up to a short multiplier, a short secret for the shifted key. The early proof gives the shift. Their difference is then a short relation for $t_0$ itself, and once $t_0$ has been made uniform, that solves Module-SIS.

**Theorem 2 (authority).** Suppose that every other kind of advert either refuses valued spends or proves E2 under its own, different $ap$, with its extraction error counted in $`\varepsilon_{ext}`$. Put

```math
\beta_{sis}=2B\max(s_z,qs_f)+2\tau\Big(1+\frac{d}{2}\big(b_s^2+(b_r+\sqrt{Md}/2)^2\big)\Big)^{1/2}.
```

The advantage in the authority game is at most

```math
\varepsilon_{ext}+2\varepsilon_{cr}+N_k\big[2\varepsilon_{prf}+\varepsilon_{lwe}+\delta_A+Q_s2^{-163}+Q^2(2^{-253.8}+3\varepsilon_W)+Q/N+\sqrt{Q\varepsilon_{sis}}\big].
```

*Proof.* By E2, the extracted $t_0$ is that of the honest key under its own $ap$, unless $\mathsf{h}$ collides. A win by an advert of another kind gives the same collision, since its $ap$ differs. If the key answered this advert, context and rank for a different list, E0 gives two openings of $gd$, which is again a collision. So we may assume that the key never answered this advert, context and rank. We guess the key, and run all the others as specified.

Next we remove its secret. Replace the PRFs under its seed and under $ck$ by random functions. The seed's other keys, for other accounts or another $ap$, are now independent of this one. Distinct requests, including those to different builds, have independent randomness, and equal requests get equal answers. Exclude the event of Lemma 5(b), and collisions between digests, so that $ctx$ names one context. These cost $Q^2(2^{-254}+2^{-257})\le Q^22^{-253.8}$, over all domains together. The device builds its own statements, so they are true, and Lemmas 4 and 6(a) simulate all its answers from the export. Now $`(s_0,e_0,e'_0)`$ occurs only in $`(t_0,t'_0)`$, which Module-LWE lets us replace by uniform values.

The simulator programs the hash $H_c$ that gives a response's challenge, but only at inputs that hold an answered $(ctx,adv,i)$, so the winning input has its original value. It is one of the $Q$ queries, since Ver makes it, and its value is uniform in $F$. The general forking lemma of [Bellare and Neven](https://doi.org/10.1145/1180405.1180453) (2006) then gives $`acc\le Q/N+\sqrt{Q\,frk}`$. Here $acc$ is the probability of a win in which extraction succeeds and gives the $t_0$ of the guessed key, and $frk$ is that of two such runs, with responses to distinct challenges at one input. That input holds the advert, so both runs have the same $t$.

Given a Module-SIS instance $A'$, set $(t_0\mid A)=G^{-1}A'$ row by row, which is uniform, and draw $A_2$ and $`t'_0`$. As in Lemma B7, the difference $(\bar{c},\bar{z},\bar{f})$ of the two responses has $\phi(\bar{c})\ne 0$, $|\bar{c}|\le 2\tau$, $`\Vert(\bar{z},\bar{f})\Vert_{*}\le 2B`$ and $`\bar{c}\,qt/D\in GA\bar{z}+q\bar{f}+qR^M`$. Take $(s_1,res)$ from the early proof of the first run, and write $qt/D=\lfloor qt/D\rceil+\rho'$ with $`|\rho'|_{\infty}\le 1/2`$. By E3,

```math
Gt_0\bar{c}-GA(\bar{z}-\bar{c}s_1)+\big(\bar{c}(res+\rho')-q\bar{f}\big)\in qR^M.
```

The first two terms are integral, so the last is too. Hence $`(\bar{c},\ \bar{c}s_1-\bar{z},\ \bar{c}(res+\rho')-q\bar{f})`$ is a solution, and it is nonzero because $\bar{c}$ is. Places come in conjugate pairs, so $`|\bar{c}_{\iota}|^2\le(d/2)|\bar{c}|^2`$ and $`|\bar{c}x|\le\sqrt{d/2}\,|\bar{c}||x|`$ for every $x$. The triangle inequality then bounds the solution's norm by $`\beta_{sis}`$. $\square$

Guessing the key puts a factor $N_k$ on the Module-SIS term, and removing it is an open problem.

The requests themselves count in $Q$, at $2^{13}$ passes each. So $N_k$ keys with $2^{64}$ requests each make $N_kQ/N$ at least $N_k^22^{-61.2}$, which is [about 1/2](../../code/signing/authority-balance-answer/constants.out) for $2^{30}$ keys.

If note commitments are binding, the passes need not count in that term. Those of the guessed key are simulated, so suppose that the device of another honest key runs Prove on the winning advert. It rebuilt that advert, so its list is the extracted one unless $gd$ has two openings, a collision as above. It also found each spend of the list to have value zero or its own address. The extracted openings put a valued spend under the address of the guessed key, so some note commitment has two openings. We add the advantage against that binding once, outside the bracket. Then no device of an honest key queries the winning input of $H_c$, and the $Q$ in $Q/N$ and $`\sqrt{Q\varepsilon_{sis}}`$ counts only the queries of the adversary, of Ver and of any devices of other kinds.

The events behind $Q^22^{-253.8}$ do not involve $H_c$, and for $k\le 5$ a request makes fewer than $2^{10}$ queries to other domains, by host and device together. By themselves, the requests then make $N_kQ^22^{-253.8}$ at most $N_k^32^{-105.8}$, which reaches 1 near $2^{35}$ keys.

### Hiding and non-malleability

Both properties follow once an honest advert's rows are uniform. Uniform rows say nothing about the owner or the value, and a uniform key almost never has an opening with which someone else could answer. Let $\delta_0$ be the last term in the bound of Lemma B11, taken at the least $D$ of the key rows, and put $`\delta_{op}=n_c(\mathcal{V}_12^{-d_0/2}+\delta'+\delta_0)`$. The steps that the two games share cost

```math
\begin{aligned}\varepsilon_1={}&\varepsilon_{zk}+2N_k\varepsilon_{prf}+n_h(\varepsilon_{prf}+\varepsilon_{prg}+\varepsilon_{hide}+\varepsilon_{lwe}+\varepsilon'_{lwe})\\&+4n_hN_k(\varepsilon_c+2^{2-nd}+Q2^{-256})+N_kQ2^{-256}+n_hQ_s2^{-163}+\delta_A+Q^2(2^{-253.5}+3\varepsilon_W).\end{aligned}
```

**Theorem 3 (hiding and non-malleability).** The advantage in the hiding game is at most $`\varepsilon_1+n_h\varepsilon_{cca}+n_hQ_s(2^{-256}+k\delta_{kem})`$. In the non-malleability game it is at most $`\varepsilon_1+n_h\delta_{op}+815Q/N`$.

*Proof.* For hiding we follow the six steps in the proof of Theorem 2 of [the balance page](../commitments/field-challenge-stateless-balance.md).

*Step 1 makes the adverts independent and empties their commitments.* Replace the PRFs under the seeds and under $ck$ by random functions. Stop if a query by the adversary holds an honest $hk$, which costs $N_kQ2^{-256}$, or an honest $\xi$, which costs $n_hQ2^{-256}$. A repeated advert is a copy, apart from its early proof. The inputs of each new advert differ from all earlier ones, so its outputs of $H_k$ are fresh and hidden, and we can replace the PRF under $lk$ too. Draw the secrets of the $i$-th advert in advance. By Lemma 6(c) and a union bound over its owner and set, we may assume that E3 never fails. Now simulate the early proofs, make $cw$ uniform, and replace $gd$ by the hash of a fixed list.

*Steps 2 to 4 close the channels between honest parties.* They exclude collisions, idealize the KEM, and replace each locked body by a random string until all its honest shares are released. They carry over unchanged, with one more stop if two nonces $nc$ of an advert collide. Since $dg_j$ is part of a post, a body that is unlocked uses the true $dg_j$ of each honest partner.

These steps need a body to be a function of the input from which its lock is hashed, and ours is. There $bn$ names the build, $ctx$ and $lab$ name $V$, $msg$ and the roster, and the posts give $(dg_j,P,\Upsilon)$ and $nc$. The $id$ names the list and $coin$, the handles name the note openings and memos, and the encoding of $rq$ is canonical. A failed answer sends nothing, and no refusal depends on a decrypted pad.

*Step 5 simulates the responses.* Draw the $j$-th batch of each advert in advance, as in the proof of Lemma 5(b), and apply Lemma 5(a) to each owner, set, advert and $j\le Q$. A request repeats exactly when the host's view and the build repeat, and otherwise has independent randomness. Every build's kernel meets the conditions of Lemma B3, so Lemma 4 applies.

*Step 6 makes the rows uniform.* Apply Lemma 6(b) to one advert at a time, with the reduction making all the keys itself. By Lemma B1, all words are then uniform and independent of every $(a,\hat{t},u)$.

Now $\mu_0$ makes $o$ uniform, and then each $\mu_l$ makes $tag_l$ uniform. Nothing depends on the owner any more. As on the balance page, the pads between honest parties leave only their sum visible in the unlocked bodies, and that sum is the same on both sides. The terms in $2^{-256}$ that we have not named in the bound add up to at most $(3.5Q^2+2Q)2^{-256}$, which is below $Q^22^{-253.5}$. Steps 2 to 4 give $2.5Q^2+2Q$, as on the balance page. A guess at $\xi$ gives $n_hQ\le Q^2/2$. Collisions of nonces give $Q^2/2$, because every request for an answer makes a query.

For non-malleability, skip steps 3 and 4 and compute each body at once. The proof of Lemma B11 holds with the factors $G_l$ and the widths $s_l$, since $\hat{t}\bmod q$ is uniform on word rows too. So no honest key has an opening, except with probability $`n_h\delta_{op}`$. As in Theorem 3 of the balance page, the winning input of $H_c$ was never programmed, and at most 815 of its challenges can be answered. $\square$

In both bounds the passes need count only in the term in $\varepsilon_W$. After step 5 no honest party reads an original output of $H_c$, so $815Q/N$ counts the queries of the adversary and Ver. At fewer than $2^{10}$ queries to other domains per request, $n_h$ adverts with $2^{64}$ requests each make $Q^22^{-253.5}$ at most $n_h^22^{-105.5}$ by themselves, which [reaches 1/2](../../code/signing/authority-balance-answer/constants.out) near $2^{52}$ adverts.

## E. State, and rules that cannot be dropped

### Lost and copied wallets

**Proposition 4 (no state).** Suppose that hosts compute bit for bit as $pp$ prescribes, and that each build of the device has its own name. Then a device's answer is a function of its seed, its build and the request. If $coin$ is not used, every output of a host, apart from the early proof, is either nothing or a function of $pp$, the export, the list with its note openings and memos, what the host was asked, and the device's build name and answer. With $coin$, the same holds with $coin$ as one more input. So loss, rollback, restoration and cloning, also onto another build, can only repeat, drop or vary adverts and requests. The games of Theorems 2 and 3 allow that, with $Q_s$ the number of requests that all copies together serve for one key or advert, repeats included. Nothing counts them, and we assume $Q_s\le 2^{64}$. Theorem 1 needs no honest party.

*Proof.* The device draws only from $\mathrm{PRF}(seed;\cdot)$, $H$ and $\mathrm{PRF}(ck;rq)$. A host with no valued spend runs a build in the same way, under that build's name, with $H(hk,ak)$ in place of the first. The host derives $\xi$ from $hk$ and the advert's inputs. From $\xi$ come the shift, the $r_l$, $sd$, $salt$, the KEM key pair and $lk$, and from $\xi$ and $lab$ the noise and words of the roster rows. The randomness of an encapsulation is $\mathrm{PRF}(lk;lab,j,pk_j)$, as in Section C.2 of the balance page. The checks, shares and lock are hashes of encapsulated keys and public data, and $nc$ is a value of the PRF under $lk$. So equal inputs repeat the whole advert, which the hiding game answers with a copy, and a new parameter set, account, list or $coin$ is a new input. A copy of the wallet on another build sends requests that name that build. $\square$

At $Q_s=2^{64}$, the simulation term $Q_s2^{-163}$ is $2^{-99}$ per key or advert. A host that uses the optional random string $coin$ and then forgets it loses only that advert.

### An advert can close twice

The three bounds survive, but none of them limits how often one $id$ closes. An advert with a valued spend closes only once, provided that the note scheme refuses double spends. A payee's advert need not spend anything. Its stateless host answers any context, and its $id$ holds no nullifier or epoch. ([The balance page](../commitments/field-challenge-stateless-balance.md) avoids this by deriving every advert from at least one nullifier.)

So two payers, a retry or a clone can close such an advert twice. The same note commitment then lands twice, and the two copies share one nullifier, so one payment is burned. The key $t$ also links the two transactions. Either the host must remember its answers, or consensus must refuse the repeated commitment. A stateless variant, in sketch, would put an epoch and at least one nullifier, possibly a dummy, in $\mathcal{G}$, and have Ver check the epoch.

### One key per advert

It is tempting to let an advert spend from several accounts, by linking it to the sum of their keys. But that can be forged. The host of $t_0$ picks a short $`s^{*}`$ and pays itself a note under the key $`As^{*}-t_0`$. The two keys add up to $`As^{*}`$, whose secret it knows, so it can spend both notes without the device. Each account therefore needs its own advert, and the number of adverts is public.

### Who the partners are

Theorem 2 binds an answer to a roster, and says nothing about who made the other adverts. A malicious host can list an advert of its own in place of the payee's and absorb $v$, while the device shows the same $v$, $k$ and $V$. So the owner should approve a $v$ above their share of the fee only against an identifier that came from the payee. That identifier binds the payee's list through $gd$.

Privacy depends on the partners too. An answer among corrupt partners alone reveals $v$, and nobody checks their early proofs before answering. Partners also see the build name $bn$. How rosters are chosen is outside the scheme.

### Timing and faults

The kernel runs a Gram–Schmidt step on secret data, and we do not model its timing.

Our device is deterministic, so it is open to the differential fault attack of [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355). Suppose that a request is sent twice, and that a fault after the mask is drawn makes the device release a second, different response on that mask. The two responses differ by a ring multiple of $S=(1,s,\epsilon)$. Dividing by the first entry gives $s$, and the host subtracts its shift to get $s_0$.

### Attacks on our scheme with a rule left out

The prototype has a switch for each rule in the next three lists, and one for the summed keys above. [Each attack](../../code/signing/authority-balance-answer/runs.py) won all of its 4 to 20 runs with the rule off, and none with it on. Half of the runs use a Gaussian set and half a ternary one, with $k=2$ unless we say otherwise.

These mistakes reveal a hidden value.

- *The hash $\xi$ omits the list, or two builds of the host derive the KEM key differently.* Two adverts then have the same words under different $\chi$, and two tags give $v$.
- *The shift $s_1$ is dropped.* Anyone who knows $t_0$ computes $\mu_0$, and $v=\mu_0+o$.
- *The vectors of the roster rows omit $lab$.* The rows for two rosters then reveal the difference of their pads, and the two values of $Y$ give $v$.
- *The first flow skips the refusals on keys.* The attacker replays a roster with its own KEM key and is sent the pad.
- *The device's randomness omits $nc$.* After one true session, a guess at the partner's value determines the partner's pad, and the attacker forges a post with that pad. If the guess is right, the request repeats. So does the number of passes, which the attacker is allowed to count in this test, as it might by timing the device.
- *A declined answer is sent as a padded, locked failure.* The attacker forges the incoming post and retries. One lock then covers both the known failure and the true body, so an XOR reveals the body.

These reveal the signing secret $s_0$.

- *The host may choose $pp$.* It names a set with narrow masks and no rejection, and reads the secret from one response.
- *The device's randomness does not depend on the request.* Two responses soon share a mask, as after a fault. In our runs this took at most 30 answers.

These mint a value of $2^{62}$.

- *There are no tags, or $\chi$ is fixed before $t$, $o$ and $cw$.* A party then posts a false offset $o$.
- *The early proof lets the words $w_l$ be integers of any size.* Since the map $M_c$ reads 139 bits per word, one $cw$ opens to larger integers with any residues in $F$. A party posts a false offset $o$ and picks them after $\chi$.
- *The early proof is not labeled with $id$.* A party posts a false offset $o$ and shows the proof of a true advert for the same list.
- *Ver drops the range checks and sums norms in 64-bit integers.* The sums wrap, so a long response passes. A host without the signing secret can do this beside an honest partner.
- *Ver does not check the layout.* At $k=3$, the finisher alone adds a fourth $Z$, which enters the sum unproved.

Four more switches show only that the prototype accepts what the rule would refuse.

- *Ver does not count the parties.* The proof depends on the count, since with fewer than $k$ parties there are fewer roster rows and $\delta_2$ can exceed 1. The prototype accepts two parties under a set for three. That test mints nothing, and whether a short roster can is open.
- *The early proof does not check the length of $sd$.* The length matters, since the term $2^{-133}$ counts pairs of 192-bit seeds. The prototype accepts a 1,024-bit seed. This test also mints nothing.
- *E0 does not compare the actions with $\mathcal{G}$.* The prototype accepts arbitrary actions.
- *The norm of $s_1$ in E3 wraps in 64 bits.* The prototype accepts a long $s_1$.

The remaining failures can be seen by inspection.

- If the ledger lets the balance page's adverts spend these notes, the export alone is enough to spend, since those adverts have no link.
- If E3 lets a long $s_1$ pass, nothing but the export is needed to spend here too: since the matrix $A$ has more columns than rows, the host can solve for an $s_1$ that links a key of its own to the owner's $t_0$.
- If the first flow accepts an unsorted roster under a sorted $lab$, reordering the roster sends a pad to the wrong partner, which can reveal $v$.
- If E0 omits $gd$, and $msg$ omits the nullifiers and commitments, the host can prove the same advert again for another list.
- If the device does not show $v$, an advert of the host's own can absorb the change.
- If $msg$ omits the transparent inputs and outputs, a relayer can redirect $V$.
- If $ap$ omits the samplers, two builds can derive two related keys from one seed.

## F. Parameters, sizes and the prototype

### The six sets

We give a Gaussian (G) and a ternary (T) set for each of $k=2,3,5$. All have $q=387420277$, $d_0=3072$ and $B=57.09$. The Gaussian sets have $(n,M,b_s)=(13,11,170.5)$, and the ternary sets $(14,10,42.34)$. The three values of $k$ have $`n_{\ell}=3,4,8`$ roster rows, with $`\lambda^{*}=96d\,(1.145+\sqrt{n_{\ell}/144})^2`$.

In the table, $z_0$ is the challenge part of a proof, whose width [the balance page](../commitments/field-challenge-stateless-balance.md) calls $s_0$. The last column is what Ver reads beside the early proof, counted from the layout at the prototype's fixed length of response. The advert accounts for 3.9 kB of it in the Gaussian sets, and for 3.5 to 3.6 kB in the ternary ones.

| Set | Width of $z_0$ | $s_z$ | $\tau$ | $b_r$ | $-\log_2\delta_1$ | $-\log_2\delta_2$ | Bytes per party |
| --- | --- | --- | --- | --- | --- | --- | --- |
| G, 2 | 1.741 | 405.8 | 20.93 | 5259 | 131.9 | 132.0 | 7,212 |
| G, 3 | 1.651 | 453.6 | 19.85 | 4662 | 131.8 | 132.1 | 7,558 |
| G, 5 | 1.619 | 453.7 | 19.47 | 4818 | 131.6 | 609 | 8,536 |
| T, 2 | 1.680 | 107.1 | 20.20 | 5466 | 131.2 | 132.1 | 6,570 |
| T, 3 | 1.678 | 114.4 | 20.17 | 4862 | 131.2 | 132.3 | 6,932 |
| T, 5 | 1.663 | 116.9 | 19.99 | 4747 | 130.9 | 600 | 7,917 |

Each kind of row has a type $(D,m,s_y,\text{bound})$. The bound is given as $10^6s_l$ for key rows and as $10^4\beta$ for roster rows.

| Set | Key, plain | Key, word | Roster, word | Roster, plain |
| --- | --- | --- | --- | --- |
| G, 2 | 1837998, 95748, 807, 4.79554 | 792697, 41753, 1805, 10.9977 | 36120, 1636, 124299, 48.631 | 65650, 3432, 56828, 23.181 |
| G, 3 | 2001743, 109117, 790, 4.29095 | 899683, 48953, 1766, 9.56396 | 30858, 1649, 132930, 52.096 | none |
| G, 5 | 1938795, 110213, 790, 4.29600 | 870431, 49412, 1767, 9.58286 | 18158, 934, 177169, 78.414 | none |
| T, 2 | 1724370, 88252, 825, 5.03604 | 753477, 38836, 1845, 11.4444 | 28548, 1410, 133260, 54.182 | 62420, 3184, 58411, 23.998 |
| T, 3 | 1942478, 100481, 857, 4.59397 | 847139, 44237, 1917, 10.4358 | 35703, 1703, 133172, 50.849 | none |
| T, 5 | 1910864, 102711, 833, 4.53868 | 872282, 46532, 1864, 10.0199 | 18744, 937, 169002, 76.344 | none |

The sets meet the conditions of Sections A, C and D, with $4\tau'\beta\le 0.998$, $d_1\le 4224$ and $`\mathcal{M}^{*}`$ between 30.1 and 31.1, where 31.75 is allowed. For every set [we compute](../../code/signing/authority-balance-answer/constants.py), in floating point,

```math
\delta_A\le 2^{-721},\quad\delta_B\le 2^{-6950},\quad\delta_{op}\le 2^{-979},\quad\varepsilon_W\le 2^{-3071},\quad\varepsilon_c\le 2^{-211}.
```

The last is a Chernoff bound. The factor of $Q$ in Theorem 1 comes mostly from $815/N$. It is at most $2^{-128.2}$ for one set, $2^{-128.08}$ for the three Gaussian sets and $2^{-127.9}$ for the three ternary sets.

The next table gives [our core-SVP estimates](../../code/signing/authority-balance-answer/baseline_size.py) of the BKZ block size for each assumption. For Module-LWE we use the primal formula, and rescale a ternary secret to the width of the noise. [With the dual and hybrid attacks](../../code/shared/lattice_prices.out), the ternary keys cost 9 to 10 bits more than ML-DSA-65, the Gaussian keys 13 more, and the roster rows the same.

| Instance | Gaussian sets | Ternary sets | ML-DSA-65 |
| --- | --- | --- | --- |
| Module-LWE of rank $n$, for keys and shifts | 669 | 671 | 624 |
| Module-LWE of rank $n_2$, for roster rows | 625 | 625 | 624 |
| Module-SIS, with $`\beta_{sis}\le 0.006q`$ | 1,136–1,179 | 961–990 | 638 |

These attacks use few samples, but $`\varepsilon'_{lwe}`$ allows $8Q$. On the roster rows, [the published formulas](../../code/delivery/lwe-diversified-addresses/many_samples.out) put [coded-BKW](https://eprint.iacr.org/2016/310) above $2^{423}$, with about $2^{407}$ samples, and [Arora–Ge](https://doi.org/10.1007/978-3-642-22006-7_34) above $2^{2000}$.

Theorem 2 takes Module-SIS under a square root, which halves its bits. If $`\varepsilon_{sis}`$ is the time over the core-SVP cost, and the two runs of the game take time $2Q$, then $`\sqrt{Q\varepsilon_{sis}}`$ is [at most](../../code/signing/authority-balance-answer/baseline_size.out) $Q2^{-165}$ for the Gaussian sets and $Q2^{-139.8}$ for the ternary ones, beside $Q/N=Q2^{-138.1}$.

### The early proof and other costs

We estimate the circuit over a binary field, in hash calls of 10,416 AND gates, the cost of one BLAKE3 compression. Nearly all of it is the link. Our $q$ has no number-theoretic transform, since $X^d+1$ splits into only two factors. So the circuit takes a quotient $x$ as a further witness, and checks

```math
G(t_0+As_1)+res-\lfloor qt/D\rceil=qx
```

over the integers. The witnesses are bit strings of fixed widths, which bound them at no cost in AND gates. With $GA$ reduced modulo $q$ and $|s_1|\le b_s$, both sides then stay below $2^{42}$. It is therefore enough to check the equation, and the two norms, modulo two primes of 23 bits that do have a transform. Ver computes the rounded key $\lfloor qt/D\rceil$, and the statement holds its digest.

[We count](../../code/signing/authority-balance-answer/costs.py) the modular products, and price them by the circuit for [a shifted ML-DSA-87 key](../keys/stock-verifier-key-shift.md), which checks a relation of the same shape. There 29,696 products take 393 calls with adders, or 117 on [the product lane](product-lane-signature-proof.md). Each entry below gives these two prices, and the totals are rounded only once.

| Part of the link | Gaussian sets | Ternary sets |
| --- | --- | --- |
| Transforms | 285; 85 | 285; 85 |
| Products with the entries of $GA$ | 484; 144 | 474; 141 |
| The other terms of the equation | 139; 41 | 129; 38 |
| The norms | 81; 24 | 34; 10 |
| Hashing $t_0$ | 86 | 77 |
| A digest of the rounded key | 84 | 77 |
| Total | 1,159; 465 | 1,076; 428 |

For $cw$ the generator takes 3 calls, and the five tags take about 7. The hash $gd$ takes one call, plus one for every two actions.

For each party, Ver computes 5,800 to 16,400 ring products. It also expands 17 to 45 kB of hash output into the vectors $a'$, when it samples them by rejection from 29 bits of each 32, as the prototype does. A circuit that verified a close would spend 270 to 710 hash calls per party on that expansion alone.

### Balance with a separate signature

The balance page's close takes 6,380, 7,119 and 7,698 bytes per party for $k=2,3,5$, at the fixed lengths of its prototype. [The table](../../code/signing/authority-balance-answer/costs.out) adds one key and signature to each.

| Signature | Its bytes | $k=2$ | $k=3$ | $k=5$ |
| --- | --- | --- | --- | --- |
| None needed (our Gaussian sets) | | 7,212 | 7,558 | 8,536 |
| Set 3 of [list rejection](../keys/list-rejection-signature.md) | 2,881 | 9,261 | 10,000 | 10,579 |
| Our baseline signature, Gaussian | 3,105 | 9,485 | 10,224 | 10,803 |
| [ML-DSA-87 under a shifted key](../keys/stock-verifier-key-shift.md) | 7,219 | 13,599 | 14,338 | 14,917 |

So one answer saves 2.0 to 2.4 kB against the smallest of these sums. On the other hand, the balance page's adverts serve every size of roster up to a chosen maximum, while ours serve one.

The *baseline signature* is our own proof system used only to sign, under a shifted key with plain rows, an empty linear system and its own modulus. We [searched a grid](../../code/signing/authority-balance-answer/baseline_size.py) of ranks, moduli and widths for the fewest bytes that reach the block sizes of ML-DSA-65 and keep the rejection constant within $\bar{M}$. The slack in its norm bounds is fitted to that of our six sets. In [the prototype](../../code/signing/authority-balance-answer/honest.out) its key and signature take 3,105 bytes, or 2,993 with ternary secrets. Priced as above, its link would take about 530 calls with adders, or 210 on the product lane. It serves only as a yardstick for size, and has no security proof.

### The prototype

The prototype runs Section B in integer arithmetic, from key generation to Ver, on all six sets. It [accepted](../../code/signing/authority-balance-answer/honest.out) all 40 honest closes and none of 760 altered ones.

We know how often an honest party's random tests pass only from these runs. The test on $\Theta$ passed at $ctr=0$ for all 116 answers. Prove took 36 to 71 passes on average, depending on the set, against its limit of $2^{13}$. Of the responses that survived rejection sampling, 44% to 77% met the bounds on norm and length.

The KEM and the early proof are ideal tables, and the second is filled only after E0 to E3 are checked on the witness. Notes are placeholders without ciphertexts, memos or paths, and $msg$ is a simplified transaction. SHAKE256 with ChaCha20 serves as every hash, PRF and generator. Requests, posts and closes are passed as parsed arrays, so only the locked bodies have a byte encoding. There is no display, and no separate key for a host without a valued spend.

The prototype also approximates where the proofs assume exactness. The test on $\Theta$ and the tables that encode responses use floating point, and the rejection test compares 320 bits. Its kernel has no certified bound on its error. The kernel of [the balance page's prototype](../commitments/field-challenge-stateless-balance.md#f4-the-prototype) has one of $2^{-17.5}$, which is within our $\eta_0$. The code is not constant-time.
