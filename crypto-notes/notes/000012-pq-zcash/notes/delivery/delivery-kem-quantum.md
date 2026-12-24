# Private delivery in the cell design, against quantum attackers

In the [cell design](../systems/cell-design.md), which builds each transaction from identical two-action cells, a wallet finds its payments by trying to decrypt every ciphertext on the chain. A ciphertext should hide its contents and its recipient, even from an attacker who submits ciphertexts of its own and learns whether some wallet accepts them. The classical proofs rest on one trick. A wallet accepts only what it can re-encrypt, and the encryption randomness is a hash value, so whoever made an acceptable ciphertext must have made that hash query. A reduction can therefore decrypt with no key, by looking through the attacker's queries.

A quantum attacker queries in superposition and leaves no list to look through. We adapt a known substitute to each of the design's two KEMs. For our *diversified KEM*, in which one key serves any number of unlinkable addresses, the game searches the whole oracle for an input that explains the ciphertext. Any one input is so unlikely to do so that the search can run on the short database of a compressed oracle, and the attacker will not notice. For *wrapped ML-KEM*, encryption is almost surely injective, across all honest keys at once. So the shared key might as well be a hash of the ciphertext, which the reduction can compute.

Both KEMs, the first at [its sets L34 and L35](lwe-diversified-addresses.md), are then private in the quantum random-oracle model, under Module-LWE (Theorems QD and QM). The design's privacy theorem follows in a narrower scope (Section 4). The price is a square root on one Module-LWE term, which also loses a factor for the public keys and the payments to each. With $2^{30}$ wallets and $2^{40}$ addresses and payments, the terms for guessing secrets reach 1 at $2^{111}$ queries for the diversified KEM and at $2^{103}$ for wrapped ML-KEM. The term for decryption failures, which our proofs sum over all wallets' keys, reaches 1 sooner, at about $2^{103}$ for L34, $2^{66}$ for L35 and $2^{69}$ for wrapped ML-KEM-1024. One step of the design's theorem gives only about $2^{51}$, or $2^{69}$ if the compression function of its hash is itself a random oracle. If we set the reductions' quadratic running time against core-SVP estimates, the rooted Module-LWE term reaches 1 before the terms for guessing and failures (Section 5). These figures are limits of the proofs, and a low one is not an attack.

## The game

The [specification](../systems/cell-specification.md) asks three things of its KEM that concern us. *Delivery* (DK1) says that an honest ciphertext decrypts to what was sent. *Privacy*, or anonymity (DK2′), is defined below. *Binding* (DK3) says that, beside one note commitment, a ciphertext can be shown to pay only one address.

A wallet's *detection key* $\mathsf{dt}$ derives a key seed $\mathsf{sd}$. A 128-bit *diversifier* $d$ picks an address, which also holds a tag $\mathsf{sg}$ hashed from $(\mathsf{dt},d)$, a public key and a payment key $\mathsf{pk}$. Encryption is deterministic in a secret seed $\mu$ and a public *label* $\mathsf{ad}$. It takes its randomness from the hash $G_c$, sends $d$ masked as $x=d\oplus M(\mu,\mathsf{ad})$, and yields the note key $k=G(\mathsf{note};\mu,\mathsf{ad},d,\mathsf{pk})$. A cell with no payee carries *filler* in place of a ciphertext.

In the privacy game, from Section 1 of [the classical delivery proofs](cell-labeled-kem.md), the attacker $\mathcal A$ adaptively asks a challenger $\mathcal C$ to create wallets, to issue addresses (Issue), to pay an address and return the ciphertext and $k$ (Chal), and to let a wallet try a *slot*, which is a label and a ciphertext (Dec). It chooses owners, labels and $\mathsf{pk}$ as it goes, and an accepting Dec returns $(d,\mu)$. In the ideal game, addresses show only which of them share a public key, and Chal returns filler and a uniform key. Dec accepts a challenge slot for its owner, and judges other slots by a test on each address that uses no secret key. In both games Dec withholds a challenge's $\mu$. We write $`e_{\mathrm{DK}}`$ for the advantage between them.

The attacker makes $T$ quantum queries in $D$ rounds, its *depth*. Of these, $T_1$ queries in $D_1$ rounds come before its last call to $\mathcal C$, and the rest of the system makes $l$ classical queries. There are $n_W$ wallets, $n_A$ addresses and $n_C$ challenges, at most $n_1$ per public key and $m$ per label, and $`n^*`$ is $n_W$ times the most addresses of any wallet. Dec makes $q_D$ trials on $n_S$ slots. The failure rate, averaged over keys, is $\delta$. All hashes outside circuits, including those of FIPS 203, are random oracles on disjoint inputs. We put $p=2^{-256}$ and $p'=2^{-247}$, and call a term *tiny* if it is below $2^{-240}$ for counts up to $2^{64}$ and $q_D,T\le2^{128}$.

## 1. Tools

We build on [the oracle lemmas K1 to K4](../quantum-proofs/quantum-oracle-kit.md), in the model and under the conditions (K7) stated there. K1 is one-way to hiding, and K2 bounds a search for outputs of density $e$ by about $4DTe$. K4 concerns the compressed oracle of [Zhandry](https://eprint.iacr.org/2018/276), which keeps the oracle as a superposition of databases $\mathsf{Db}$ with at most one entry per query.

K3 turns hashes of secrets into fresh randomness. The challenger *closes* some inputs of the oracle $H$, typically a *row*: all inputs that hold a given secret. In the real world this changes nothing. In *world R* its own calls at closed inputs go to an independent oracle $H'$, while the attacker sees $H$ until the input is *released*. Let $\mathsf{Cl}$ and $\mathsf{Rel}$ be the closed and released sets, and $\alpha_s$ the probability in R that round $s$ touches $\mathsf{Cl}\setminus\mathsf{Rel}$. The worlds differ by at most $2\sqrt{D\sum\alpha_s}$, plus the cost of the closes. In general the $r$-th costs $\sqrt{2\beta_r}$, where $\beta_r$ is the probability that its set already meets $\mathsf{Db}$. A close is *coined* if its set is keyed by randomness drawn at that moment, and holds any one input with probability at most $p_r$. Coined closes add under one root, as $2\sqrt{T\sum p_r}$. The challenger halts if secrets collide or an honest call hits a closed input. [Lemma K3c](../quantum-proofs/closing-atomic-runs.md) gives the same saving for a chain of dependent rows that starts from fresh randomness.

### Puncturing

A challenge's seed is still present in world R, inside a lattice ciphertext, and only Module-LWE hides it. To apply that assumption we need an event that an efficient reduction can observe. So we *puncture* the oracle: before each round, we measure whether it touches a closed input. The technique, and the factor 4 below, are due to [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904).

**Lemma P (puncturing).** Let a run start in a unit vector and apply isometries $V_1,\dots,V_D$. Let $\psi_s$ be the state before $V_s$, let $P_s$ be a projector, and put $\alpha_s=\Vert P_s\psi_s\Vert^2$. If $P_s$ is measured before each $V_s$, the probability $P_f$ that some test fires is at most $4\sum\alpha_s$.

*Proof.* The part of the state in which no test has fired is $\chi_1=\psi_1$, $`\chi_{s+1}=V_s(1-P_s)\chi_s`$, and $P_f=\sum\Vert P_s\chi_s\Vert^2$. The gap $g_s=\psi_s-\chi_s$ starts at 0 and obeys $`g_{s+1}=V_s((1-P_s)g_s+P_s\psi_s)`$. So $`\Vert g_{s+1}\Vert^2=\Vert g_s\Vert^2-\Vert P_sg_s\Vert^2+\alpha_s`$, and summing gives $\sum\Vert P_sg_s\Vert^2\le\sum\alpha_s$. Finally, $\Vert P_s\chi_s\Vert^2\le2\alpha_s+2\Vert P_sg_s\Vert^2$. ∎

The bound does not depend on $D$, so we may add tests between rounds.

**Lemma K3P (closing with a test).** In K3 and K3c the first term may be replaced by $2\sqrt{DP_f}$, where $P_f\le4\sum\alpha_s$ is the probability that a test for an input in $\mathsf{Cl}\setminus\mathsf{Rel}$, made before each round of R, ever fires. The challenger may also take steps that are diagonal in $\mathsf{Db}$ outside $\mathsf{Cl}$, such as reading it. Here $\beta_r$ is taken in the tested run. It is at most $Tp$ if the closed set is keyed by 256 fresh bits, either drawn at that moment or taken from a value of $H'$ first called then.

*Proof.* As in K3, let $\Psi$ and $\Phi$ be the purified states of the two worlds, and let $W$ swap $H$ and $H'$ on $\mathsf{Cl}$. Let $\Phi_0$ be the part of R in which no test has fired. A round $O$ maps $\Psi-W\Phi_0$ to $O(\Psi-W\Phi_0+WP_s\Phi_0)$. Since $\sum\Vert P_s\Phi_0\Vert^2=P_f$, the rounds add at most $\sqrt{DP_f}$ to its norm, and $\Phi-\Phi_0$ obeys the same bound. K3's analysis of a close needs only four properties of $W\Phi_0$: its norm is at most 1, $H'$ is untouched outside $\mathsf{Cl}$, $\mathsf{Db}$ has at most $T$ entries, and later randomness is independent. Diagonal steps commute with $W$ and keep all four. A value of $H'$ not yet called is uniform and unentangled in $\Phi_0$, which bounds $\beta_r$, and Lemma P bounds $P_f$. ∎

### Chains of games

A long chain of games gathers bad events. Rather than pay for them at every hop, we bound one direction only, carry them along, and pay where they are easiest to bound.

In a *game*, $\mathcal C$ may also read an oracle as a whole function, read $\mathsf{Db}$, and record the tests of Lemma P. Let $\omega$ be any part of the randomness that the run touches only in the standard basis. *Events* are commuting projectors on the final state that commute with $\omega$ and with $\mathcal C$'s history, and "1" is the event that $\mathcal A$ outputs 1. A *flag* $\mathsf{fl}$ is a predicate of $\omega$ and the history that stays true once it is true. Two games with the same distribution of $\omega$ *agree until* $\mathsf{fl}$ if, wherever $\mathsf{fl}$ is false, they start in the same state and take the same next step.

**Lemma O (one-sided chains).**

(a) Let $Y$ and $Y'$ agree until $\mathsf{fl}$, and let their events $E$ and $E'$ be equal wherever $\mathsf{fl}$ is false. Then $`\Pr_Y[E\wedge\neg\mathsf{fl}]=\Pr_{Y'}[E'\wedge\neg\mathsf{fl}]`$ and $`\Pr_Y[\mathsf{fl}]=\Pr_{Y'}[\mathsf{fl}]`$, so $`\Pr_Y[E]\le\Pr_{Y'}[E'\vee\mathsf{fl}]`$.

(b) Let games $Y_0,\dots,Y_k$ carry events $F_0,\dots,F_k$, the first and last empty, and put $B_i=1\vee F_i$. Suppose that each hop is of one of three kinds:

- a *flag hop*: the two games agree until $\mathsf{fl}$, $`F_{i+1}=F_i\vee\mathsf{fl}`$ and $\epsilon_i=0$;
- a *payment*: the game stays the same, $`F_i=F_{i+1}\vee F`$ and $\epsilon_i\ge\Pr_i[F]$;
- a *bounded hop*: $`\Pr_i[B_i]\le\Pr_{i+1}[B_{i+1}]+\epsilon_i`$.

Then $\Pr_0[1]\le\Pr_k[1]+\sum\epsilon_i$. If $\mathcal A$ always outputs a bit in $Y_0$ and $Y_k$, and the same $\epsilon_i$ serve every attacker with the given budgets, then $\vert\Pr_0[1]-\Pr_k[1]\vert\le\sum\epsilon_i$.

(c) The one-sided bound holds with any events $E_i$ in place of 1, provided that they are equal where (a) needs it and across payments. If some hops are instead *root hops*, with $`\sqrt{\Pr_i[B_i]}\le\sqrt{\Pr_{i+1}[B_{i+1}]}+\Delta_i`$, then $\sqrt{\Pr_0[E_0]}\le\sum\Delta_i+\sqrt{\Pr_k[E_k]+\sum\epsilon_i}$.

(d) Let $Y$ agree with $Y'$ until $\mathsf{fl}$, with the same $\mathsf{Cl}$ and $\mathsf{Rel}$, and halt there, with no further query or close. Then its $\alpha_s$ and $P_f$ are at most those of $Y'$, and so is its $\beta_r$ if $\omega$ holds no value of $H$.

*Proof.* (a) Pad both runs to one length, and split the state into blocks by $\omega$ and history. A step keeps $\omega$ and at most extends the history, so an unflagged block comes from a single unflagged block, by the same map in both games. By induction the unflagged blocks are always equal. (b) Flag hops and payments are bounded hops, by (a) and a union bound, so the inequalities add. For the other direction, flip the attacker's output. (c) Induct from the end, using $(u+\sqrt v)^2+b\le(u+\sqrt{v+b})^2$. (d) The three values are sums over blocks, since their projectors commute with $\omega$ and the history. Flagged blocks give 0 in $Y$, and the others are equal, also in the tested runs. ∎

A bound on the distance between final states, as from K1, K3, K3P or Lemma E, gives both a bounded hop and a root hop. A hop under an assumption is bounded if the reduction can compute the carried events, so any others are paid for before it.

### Searches

Decrypting by a scan of the database is how Zhandry proves the Fujisaki–Okamoto transform secure. [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2021/280) bound such a reading in mid-run by a commutator, as the next lemma does, and [Hövelmanns, Hülsing and Majenz](https://eprint.iacr.org/2022/365) combine it with one-way to hiding for explicit rejection, as Theorem QD does.

**Lemma E (reading in mid-run).** Let $V$ output the first $x$ in a set $X$ whose oracle value lies in a given set $L_x$, of density at most $v$. Running $V$ on the whole oracle and running it on $\mathsf{Db}$ differ by at most $2\vert X\vert\sqrt v$ in norm.

*Proof.* The two are $SVS$ and $V$, where $S=\bigotimes S_x$ changes each input's register to the compressed basis. With the other registers fixed, $V=L_x\otimes o_1+(1-L_x)\otimes o_2$, where $o_1$ and $o_2$ write an output, so $\Vert o_1-o_2\Vert\le\sqrt2$. K4a gives $\Vert[S_x,L_x]\Vert\le\sqrt{2v}$. Telescope over $X$. ∎

The attacker can search too. It chooses the inputs of $G_c$, so it can run Grover's algorithm for randomness that fails to decrypt. Call an input *valid* for a slot if its value explains the ciphertext, in a sense fixed at each use.

**Lemma Fl (failures).** Give each input of $G_c$ a set of *bad* values, fixed by the keys and the other oracles, and let $e$ be the mean of their largest density. Let $\mathcal C$ read $G_c$ only at Chal and to name, for each slot, one valid input or none. Let $\eta$ bound the probability, summed over slots, that resampled values make a slot valid. Then an input of Chal or a valid input has a bad value with probability at most

```math
\mathrm{Fl}(e)=\Big(2\sqrt{D_1T_1e}+\sqrt{(n_C+n_S+l)e+\eta}\Big)^2.
```

*Proof.* As in K2, sample $G_c$ from a table $O_0$ of good values, a table $O_1$ of bad ones, and a bit $b$ at each input that chooses between them. Let $\mathcal C$ read $O_0$, and halt if $b=1$ at an input that it uses, or at one that is valid under $O_1$. By K1, give the attacker $O_0$ too. Now only the halts read $b$ and $O_1$, and the two kinds have probability at most $(n_C+n_S+l)e$ and $\eta$. ∎

## 2. The diversified KEM

We treat the sets L34 and L35 of [our diversified KEM](lwe-diversified-addresses.md), named for the ranks of the key and of the sender's randomness. A wallet has one secret $s$. Each *name* $a=(d,\mathsf{sg})$ hashes to its own matrix $A$, through an oracle $\mathsf X$, and its public key $b$ is $As+e$, rounded. A ciphertext is $(\mathbf u,\mathbf v,x)$, where $(\mathbf u,\mathbf v)$ encrypts the 247-bit $\mu$ with the randomness $G_c(\mu,\mathsf{ad},a,H_b(b))$. That input is valid for a slot under $\mathsf{ad}$ if its name has been issued and it reproduces $(\mathbf u,\mathbf v)$.

From that page we take the Module-LWE advantages $\mathsf{key}=\mathrm{Adv}^G$ and $\mathsf{snd}=\mathrm{Adv}^B$, for $b$ (Lemma 7) and $(\mathbf u,\mathbf v)$ (Lemma 8), and the Gaussian sampler's error $`e_\chi=2^{-193}`$. The failure rate $\delta$ assumes exact sampling, so we pay $`e_\chi`$ separately, once for each wallet and each address. By Lemma 18(a) there, a fresh value of $G_c$ gives any fixed $\mathbf u$ with probability at most $v=2^{-1448}$.

**Theorem QD (privacy of the diversified KEM).** In the ideal game let $\mathsf X(a)$ be resampled at Issue, and let an address accept a slot if and only if some $\mu$ encrypts to it. Then, with $`A_S,A_S'\le1.09\,n_An_1\mathsf{snd}`$,

```math
\begin{aligned}e_{\mathrm{DK}}\le{}&\mathsf{key}+A_S+2\sqrt{DA_S'}+\mathrm{Fl}(n^*\delta)\\&+2\sqrt{DTn_Wp}+4\sqrt{D(T+n_S)mp'}\\&+2\sqrt{T_1+l+n_S}\,\big(\sqrt{n_Ap}+\sqrt{n_Cp'}\big)+f,\end{aligned}
```

where $`f=(n_A+n_W)e_\chi+(q_D+n_A^2+(l+2n_W)n_W)p+(l+n_S+n_C)mp'+(n^*)^22^{-441}+\text{tiny}`$.

The first line pays for the lattice and its failures, the second for guessing a wallet's or a challenge's seed, and the third for the closes and small terms.

*Proof.* We chain seven steps by Lemma O.

1. *Hide the wallets' seeds.* Close the rows of $\mathsf{dt}$ and $\mathsf{sd}$ at the start (K3). The two key different oracles, so any one input is closed with probability at most $n_Wp$.
2. *Reject unissued diversifiers.* The tag of an unissued $d$ is unread, and at most one tag reproduces $\mathbf u$ (Lemma 18(c) of the KEM's page), so this costs $p$ per trial. Also make the sampler's $n_A+n_W$ draws exact.
3. *Fix the addresses in advance.* The tag is fresh at Issue, so $\mathsf X(a)$ can be resampled there (K3b). Draw at the start a *table*, the matrix and noise, for each of the $`n^*`$ addresses that wallets might issue.
4. *Decrypt by search.* Let Inj be the event that no two inputs under one label give the same $\mathbf u$. Given the tags, each of the $2^{256}$ labels has $`2^{375}n^*`$ candidates, so Inj fails with probability at most $`(n^*)^22^{-443}`$. Now let Dec answer challenge slots from its records, and otherwise name the first valid input over all issued names, then check $x$ and the owner. It searches each pair of slot and name once, and keeps the result. Whatever the real Dec accepts is valid, and a valid input is accepted if its randomness is *good* (Fact 3 there), which does not depend on $\mu$. Call a value bad if it is not good for some table with that $H_b(b)$, and apply Lemma Fl with $\eta=n_Sn_A2^{247}v$.
5. *Make the public keys uniform.* The search takes exponential time, but Lemma E moves it to $\mathsf{Db}$ for $n_Sn_A2^{248}\sqrt v$, which is tiny. The game is now efficient and uses $s$ only in $b$, so Lemma 7 applies. Move the search back to the oracle and let it skip the rows of the challenges $`(\mu_j,\mathsf{ad}_j)`$, with a flag if a skipped input other than Chal's own is valid. Chal's own would fail the check of $x$. Move the search to $\mathsf{Db}$ again.
6. *Hide the challenges' seeds.* By K3P, let Chal draw $\mu_j$ and close its rows of $G_c$, $M$ and $G$. These closes are coined, with $p_r=p'$. In world R the randomness, the mask and $k$ are fresh, and the flag needs an unread value to be valid, which has tiny probability. Let U be R with every $(\mathbf u_j,\mathbf v_j)$ uniform. Lemma 8, over $n_An_1$ hybrids, gives $P_f\le A_S'+P_f(\mathrm U)$. In U, move the search back by a root hop, and stop skipping. The runs agree until Dec names a closed input, which adds one tested query per slot. Now nothing reads $\mu_j$, and Lemma P gives $4(T+n_S)mp'$.
7. *Make the challenges uniform.* Pass from R to U for $A_S$, move the search back, stop skipping, and pay for the halts. This is the ideal game.

The failure of Inj is paid for four times: at steps 4, 5 and 7, and once so that at most one address accepts. ∎

The reductions keep $T+l+n_C$ database entries in quantum memory, read tables of $n_A+n_C$ entries in superposition, and take time $O(T(T+q_D))$ if $l+n_A+n_C=O(T+q_D)$. To meet that time, a search reads the entries of classical calls directly, from a list indexed by ciphertext, and scans only the others. Lemma E then telescopes over fewer inputs. Each scanned entry carries its ciphertext, its name's place in the table and a mark if it lies in a challenge's row. These are renewed at queries, Issue and Chal, so a scan reads no table. Dec accepts filler with probability $`\mathsf{fil}<2^{-11500}`$ (Theorem 2(e) there).

**Delivery.** Against an outsider, the cost of steps 1 to 4 bounds a failure. A holder of $\mathsf{dt}$ can search twice: for a diversifier whose address fails unusually often, and then for randomness that fails there. Treat an address's table as one oracle value, and apply K2 to each search, with the threshold rate $\sqrt{n_W\delta}$. A failure then has probability at most

```math
2\big(2\sqrt{DT}+\sqrt{n_A+n_C}\big)^2\big(\sqrt{n_W\delta}+e_\chi\big)+n_We_\chi+n_W^22^{-128}.
```

A party that picks $\mathsf{sd}$ has a third search. Here we have only a sketch, in which a third use of K2 gives about $12DT\delta^{1/3}$.

**Binding.** Collision resistance fixes $(\mu,\mathsf{ad},d)$, and also $b$ if the two inputs of $G_c$ are equal. Each 256-bit hash costs $8T^3p/3$ by K4c, or $12DT^2p$ by K4d if that is smaller. For distinct inputs, treat all values of $G_c$ at one such triple as a single output. Two of them give one ciphertext with probability at most $2^{-424}$ (Lemma 18(d) of the KEM's page), so K2 adds about $4T^22^{-424}$.

## 3. Wrapped ML-KEM

The instance MK uses ML-KEM unchanged. A wallet has eight key pairs, so there are $n_K=8n_W$ in all, and $d$ selects one. The sender encapsulates the message $G_c(\mu,\mathsf{ad},d,\mathsf{sg})$, gets $(K,\mathsf{ct})$, and sends $\mathsf{ct}$, $x$ and $w=\mu\oplus G_w(K,\mathsf{ad})$. Dec decapsulates under each key, unmasks $\mu$ and $d$, and accepts if $d$ selects that key and encapsulating again gives $(K,\mathsf{ct})$. Filler is an encapsulation to a throwaway key, with uniform $w$ and $x$.

In this section $m$ is ML-KEM's message and $h$ the hash of a public key. ML-KEM computes $G'(m,h)=(K(m,h),R(m,h))$, and a PRF $P$ expands $r=R(m,h)$ to a secret $y$ and noise. The ciphertext $E_h(m)$ compresses $\mathbf u=A^\top y+e_1$ and a part $\mathbf v$ that carries $m$. We write $e_4$ and $e_5$ for the Module-LWE advantages against a key and a ciphertext, which have four and five samples at ML-KEM-1024. Everything here holds at ML-KEM-768 and ML-KEM-512 too, with that set's rank, noise widths and $\delta$.

**Lemma X (injectivity).** Over the honest keys, the map $(h,m)\mapsto E_h(m)$ is injective except with probability $\xi=n_K^22^{-183}$.

*Proof.* Take the keys' matrix seeds and hashes to be distinct. There are at most $2^{511}n_K^2$ pairs of inputs, and $R$ is independent of the matrices and of $P$. Under one key with $r=r'$, the two $\mathbf v$ differ somewhere by about half the modulus $q=3329$, so there is no collision.

Take one key and $r\ne r'$. At ML-KEM-1024, a compressed coefficient has at most two preimages, which are adjacent, so a fresh $e_1$ gives a collision with probability at most $`(5/8)^{1024}<2^{-694}`$. At the smaller sets it has up to four. But then, for all but a share $2^{-788}$ of matrices, the compressed $\mathbf u$ fixes $y$ (Section 2 of [trial decapsulation](trial-decapsulation.md)), and each value of $y$ has probability below $2^{-859}$.

Take two keys. The value $r'$ is read at an input that holds the second key's hash, so it is uniform and independent of both matrices and of $r$, and so is $y'$ independent of the second matrix $A'$. Fix the first ciphertext and $y'$. Except with probability $2^{-859}$, $y'$ has a nonzero entry. With coefficients at most $\eta_1\le3$, that entry has field norm at most $(16\eta_1)^{256}$, so it vanishes in at most 61 of the ring's 128 factors. Hence in each of the two or more entries of $A'^\top y'$ the top 134 coefficients are uniform and independent, and a collision has probability at most $`(4/q)^{268}<2^{-2599}`$. Sum over the pairs. ∎

**Theorem QM (privacy of wrapped ML-KEM).** In the ideal game let each class of addresses that share a key have a uniform public key, let Dec use the test of step 3 below, and let Chal return real filler. Then, with $c,c'\le n_Kn_1e_5$ and $l'=l+16q_D$,

```math
\begin{aligned}e_{\mathrm{DK}}\le{}&n_Ke_4+c+2\sqrt{3Dc'}+n_C(e_4+e_5)+\mathrm{Fl}(n_K\delta)\\&+2\sqrt{DTp}\,\big(\sqrt{n_K}+6.32\sqrt{n_C}\big)\\&+2\sqrt{17n_C(5T_1+5l')p}\\&+2\xi+q_D2^{-247}+9(l'+n_K+n_C)(n_K+n_C)p+\text{tiny}.\end{aligned}
```

*Proof.* Again we chain seven steps.

1. *Hide the wallets' seeds.* Close the rows of $\mathsf{dt}$, $\mathsf{sd}$, the key-generation seeds and the keys' noise seeds at the start (K3).
2. *Decapsulate by inversion.* Under Lemma X, let Dec use $K(m_0,h)$ if $\mathsf{ct}=E_h(m_0)$, and reject if there is no such $m_0$. This differs only if $G_c$ returns $m_0$ and $m_0$ fails to decrypt, so apply Lemma Fl with all failing messages bad and $\eta=q_Dp$. Next reject any $d$ whose address the attacker was not given. Its tag is unread, and at most 256 tags give $m_0$, except with probability $1/256!$ in each of $2^{896}$ cases. Last, reject a challenge's $`\mathsf{ct}_j`$ in any slot but its own, with a flag if a second input of $G_c$ gives its message $m_j$ there.
3. *Hash the ciphertext.* Following [Saito, Xagawa and Yamakawa](https://eprint.iacr.org/2017/1005), put $`K(m,h)=J^*(E_h(m))`$, here with one new random oracle $`J^*`$ for all honest keys. Under Lemma X the distribution is the same. Dec now computes $`K=J^*(\mathsf{ct})`$, then $\mu$, $d$, $\mathsf{sg}$ and the message $m'$, and tests $E_h(m')=\mathsf{ct}$. It needs no secret key.
4. *Make the public keys uniform,* for $n_Ke_4$, programming their matrices at the start.
5. *Hide the challenges' secrets.* By K3c and K3P, let each challenge close in turn the rows of $\mu_j$, $R(m_j,h)$, $P(r_j)$, $`J^*(\mathsf{ct}_j)`$ and $G_w(K_j,\cdot)$. A query to $G'$ now takes five rounds, three that compute and are tested, and two that uncompute. In world R the only secret still read is $m_j$, by $`\mathsf{ct}_j`$. Replacing each $`\mathsf{ct}_j`$ by a compressed uniform value gives $P_f\le c'+8Tn_Cp+\text{tiny}$, since such a value is an encryption with probability below $n_K2^{-4700}$.
6. *Make the challenges uniform,* for $c$. Pay for the flag and the halts, and drop the rule on $`\mathsf{ct}_j`$.
7. *Pass to filler.* Every oracle input of a filler holds its key seed, matrix seed, noise seed, $h$ or $r$, and none of these is read once those calls are private. K1 makes them private, at density $2n_Cp$. It is applied to the attacker's own oracle, where $G'(m,h)$ counts as hit if $R(m,h)$ is a filler's $r$ or noise seed. Each challenge then costs $e_4+e_5$, outside any root.

The failure of Lemma X is paid for once for steps 2 and 3, and once after step 4. ∎

The reductions simulate the oracles ([K6](../quantum-proofs/quantum-oracle-kit.md#k6-reductions)) and read tables of $n_K+n_C$ entries in superposition. With a compressed oracle on plain gates, and the entries of classical calls kept in a list, they take time $O(T(T+l'+n_K+n_C))$, and $e_4$ and $e_5$ are taken at that size. A PRF secure against quantum queries, with quantum RAM for the tables, makes the time about $T+l'+n_K+n_C$, and adds its advantage, also under the root.

For a classical attacker the same steps leave $c'$ outside the root, with the guessing term $T(n_K+4n_C)p$. Neither form needs ML-KEM's implicit rejection to be pseudorandom.

### Comparing shared keys only

A wallet can save its eight encapsulations. It still tests that $d$ selects the key, and in place of encapsulating again it tests only that $K(m',h)$ equals the decapsulated key.

**Theorem QK (the $K$-only test).** Even if the attacker holds all keys, the $K$-only Dec and the re-encapsulating Dec differ with probability at most

```math
\kappa=\xi+\Big(\sqrt{8T'^3p/3}+15\sqrt{q_DT'p}\Big)^2,
```

where $T'$ is $T_1+3n_S+25$ plus the other honest calls to $G'$ or to the implicit-rejection hash $J$.

*Proof.* The two differ only if two inputs of $K$ or $J$ have one value. Compress only these oracles, and run the re-encapsulating Dec, which needs them only when $\mathsf{ct}$ is an encryption, and so by Lemma X for one key per slot. K4c bounds a collision in $\mathsf{Db}$. Without one, each of the $8q_D$ pairs of trial and key needs two more calls to show a difference, which they do with probability at most $(\sqrt{24T'}+2)^2p$ (K4b, K4e). These probabilities add. ∎

The term $8T'^3p/3$ is the generic bound for a collision in any 256-bit hash, which the algorithm of [Brassard, Høyer and Tapp](https://arxiv.org/abs/quant-ph/9705002) meets at about $2^{85}$ queries. For our shortcut it is tight: a collision of $K$ between any message and one that $G_c$ derives from a known seed gives a ciphertext that the wallet credits although no seed encrypts to it, so nobody can prove its delivery. Each trial under keys that the attacker picked adds 24 to $T'$. If all $2^{74}$ trials of Section 5 are such, then at $T_1=2^{64}$ the bound $\kappa$ rises from $2^{-62.5}$ to $2^{-18.8}$. Theorem K of [the classical proofs](cell-labeled-kem.md) has the classical bound for honest keys.

**Delivery and binding.** A failure has probability at most $\mathrm{Fl}(n_K\delta)+\xi$, even against holders of $\mathsf{dt}$, since $d$ only selects among fixed keys. Against a party that picks $\mathsf{dt}$, two uses of K2 give about $8DT\sqrt{128\delta}$, which covers rejection but not a wrong answer. Binding needs only collision resistance, priced as in Section 2. Counting preimages gives $\mathsf{fil}\le2^{-238}$.

## 4. From the KEM to the design

Two more results of [the classical delivery proofs](cell-labeled-kem.md) count queries. Lemma S says that $n$ hidden note keys hide the commitments, values and memos made from them. Its term $\mathsf{hid}$ is the PRF advantage against the commitment.

**Lemma S (quantum form).** Lemma S holds against quantum attackers with its term $(2T+n)np$ replaced by $2\sqrt{DTnp}+4\sqrt{(T_1+l)np}+(l+2n)np$.

*Proof.* Close the rows of each $k$ and of its memo key by K3c. World R does not read $k$, so $\mathsf{hid}$ stays outside the root. ∎

Theorem KE says that a server with every detection key still cannot read payments to addresses, each declared when it is issued, whose $\mathsf{pk}$ it lacks. The payers must be honest, with hedged builds and a hidden $\mathsf{ovk}$ or $\mathsf{fs}$, the provers that make and spend the payments must be honest, and no payment may be disclosed. At most $\nu$ addresses share a diversifier, and here $n$ counts the payers' secrets as well as the note keys. Section 5 sets this $n$ to the number of payments, and five more secrets for each payment cost its figures for this theorem under 2 bits.

**Theorem KE (quantum form).** Theorem KE holds against quantum attackers with the query term

```math
2\sqrt{D\big(\mathsf{hid}+4T(\nu+n+n_S)p\big)}+\big(n_A+2(n+n_S)\big)\sqrt{2(T_1+l)p}.
```

*Proof sketch.* Close the rows of the payers' secrets, the rows that hold a hidden $\mathsf{pk}$, and those of the note keys and memo keys derived from it. World R still reads $\mathsf{pk}$ inside commitments, so apply K3P, and bound $P_f$ once these are uniform. ∎

The same difficulty arises in Theorem 5 of [the design's privacy proof](../zero-knowledge/cell-privacy-theorem.md), which says that two histories of wallet commands with the same visible pattern are indistinguishable. In its notation, $n$ bounds the cells and addresses and $U$ the accounts, $e_P$ is the PRF advantage against the hashes that circuits compute (in the design's keyed-data mode of BLAKE3), and $\mathsf{spk}$ is the largest probability of one value of $\mathsf{pk}$. When any one input is closed with probability at most $jp$, K3 costs $\mathrm K(j)$, whose leading term is $2\sqrt{DTjp}$. The theorem's bound is a sum of such terms, $e_P$, $`e_{\mathrm{DK}}`$ and several others. One of them, $\mathsf{circ}$, pays for a hidden $\mathsf{pk}$ that keys an oracle while circuit hashes also read it, and needs a quantum form of its own.

**Theorem 5 (quantum form).** Under that theorem's assumptions, read against quantum attackers, its parts (a) and (b) hold with the term

```math
\mathsf{circ}=2\sqrt{De_P}+4\sqrt{DTnp}+2\sqrt{2n(T_1+l)\mathsf{spk}}+2nU\,\mathsf{spk},
```

for games without the retry rules Y1–Y4, enrollment of shared accounts, plans chosen by the attacker or the viewing key $\mathsf{vk}$.

*Proof.* Steps 1 and 8 of its proof are uses of K3, and steps 3, 4 and 7 are straight-line reductions. They pass queries on to the oracles of their own games, and keep the private tables as lists, since only single points are released. Steps 2 and 9 set aside a tiny share of oracles, collisions, which the term $\mathsf{col}$ prices for quantum queries, and events on fresh uniform values. Step 5 is Theorem QD or QM with one challenge per label, after Theorem QK for all wallets if they use the $K$-only test. Later steps fix $G_c$ or $G'$, which the ideal Dec reads, and leave it out of K3. For L34 and L35 their reductions search $\mathsf{Db}$ (Lemma E), at the cost given in Section 2. Step 6 closes inputs that hold a hidden $\mathsf{pk}$, or the owner word $\mathsf{ow}$ behind it. World R still reads these, so apply K3P. The reductions of step 7 know $\mathsf{pk}$, $\mathsf{ow}$ and $k$, so they can test for closed inputs. After them $\mathsf{pk}$ and $\mathsf{ow}$ are uniform 256-bit values that nothing reads, and they key different oracles, so Lemma P gives $P_f\le e_P+4Tnp$. The closes come before step 7, and are priced with $\mathsf{spk}$. ∎

With L34 or L35 no two addresses share a key, so the game has no classes to choose. The theorem's term $n^2p'$ pays for their 247-bit seeds. With MK the theorem does not cover a wallet that shows $\mathsf{dt}$ and redraws $d$ to choose an address's key, since it would branch on a diversifier that was never sent.

**The weak step.** The term $\mathsf{circ}$ arises only if some $\mathsf{pk}$ is hidden, or the key of a wallet's own output is disclosed. Even at the ideal value $e_P=\mathrm K(5n)$ it takes a root of a root, and at the counts of Section 5, with $2^{46}$ closes in $\mathrm K$, it reaches 1 at $2^{50.5}$ queries. We can do better in *model M*, where the compression function is itself a random oracle. There K3 bounds $\sqrt{P_f}$ directly, by about $\mathrm K(5n)$, and this *root form* gives $2^{69.2}$. Better still, both kinds of hash can be closed together.

**Lemma M67 (steps 6 and 7 at once).** Work in model M with ideal proofs, in the scope above, under that page's hypotheses SYM and DF on a wallet's branches and data flow. Let the nullifier key $\mathsf{nk}$ be shown only as part of $\mathsf{pak}$, the key given to a prover. Leave aside two parts of step 7: the calls of an account's key tree (from $\mathsf{lf}$ to $\mathsf{pol}$) and the trials of dummy inputs. Then the rest of steps 6 and 7 costs $\mathrm K(5n)+2^{-214}$, with no term $\mathsf{circ}$.

*Proof sketch.* Use K3 once, leaving out all inputs outside the rows to be closed. At its first use, close each compression call that holds a hidden key, and treat its output as a key while it is not shown. These are the calls of $`H_{\mathrm{ow}}`$ under $\mathsf{nk}$, $`H_{\mathrm{pk}}`$ under the blinding value, the second block of $`H_{\mathrm{cm}}`$ under the commitment's randomness, both blocks of $`H_{\mathrm{nf}}`$ and of $`H_{\mathrm{lk}}`$, and the rows of step 6. A trial opening of an output that $\mathcal C$ did not build is closed exactly when $\mathsf{pk}$ is hidden. By the game's Rule X, a hidden $\mathsf{pk}$ meets only hidden randomness, and a hidden $\mathsf{ow}$ only a hidden blinding value, so world R reads no key. Each key, $\mathsf{pk}$ included, is now a uniform 256-bit value. The hashes' last blocks differ in length, so any one input is closed with probability at most $5np+Bp^2$, where $B$ bounds the closes: $41n$ of them, with those of $`H_{\mathrm{cm}}`$ counted three times. Wherever $\mathrm K(5n)\le1$, the part $Bp^2$ adds at most $Bp/10n$ to its leading term. ∎

Section 7 of the privacy proof sketches the two remaining parts, for $\mathrm K(5n+U)$ in all.

**An observer of the chain.** Part (c) of Theorem 5, a sketch, treats an attacker who sees only final blocks. A transaction of our design can be proved in several *versions*, and one that is cut from a merged proof leaves a digest there, hidden by a 16-byte salt. The extra reduction, on that salt, is straight-line and so carries over.

Let at most $\nu_s$ versions of a transaction be cut at any one *anchor*, the root of the note tree that it spends from. A single guess of the salt is tested against them all, so in model M we estimate the cost of the attacker's queries at $2\sqrt{DT\nu_s2^{-128}}+2\sqrt{T_1n2^{-128}}$, as Section 7 of the privacy proof does. Doubled, at the counts of Section 5 and $\nu_s=1$, it reaches 1 at $2^{62}$ queries. For our design this is tight to a factor of 4: if another version is mined and has a single cell, a Grover search over the salt links the two. Each doubling of $\nu_s$ takes half a bit off the bound, down to $2^{42}$ queries at $2^{40}$ versions. A 32-byte salt, at 16 more bytes per version, lifts this term to the level of the other guessing terms.

## 5. Numbers

The table gives $\log_2T$ where a term reaches 1, with all hashes ideal, $T_1=T$ and, unless stated, $D=T$. The *design's counts* are those of Theorem 5: $2^{30}$ wallets, $2^{40}$ addresses, payments and slots, $m=1$, $q_D=2^{74}$ and $l=2^{76}$. At these counts terms are doubled, as that theorem doubles them, except in the row and the entry marked †. The third column has all counts $2^{64}$, with $m\le2^{10}$ and $q_D=2^{128}$, and the last has one wallet with counts $2^{20}$. One wallet may hold all the addresses, so $`n^*=2^{70}`$ at the design's counts and $2^{128}$ in the third column. Figures in parentheses hold if the owner of each address is fixed in advance, so that $`n^*=n_A`$. [A script](../../code/delivery/delivery-kem-quantum/) computes them all. Figures are rounded down.

| Term | Design's counts | The same, $D=2^{40}$ | Counts $2^{64}$ | One wallet |
|-|-|-|-|-|
| Guessing secrets, L34 or L35 | 111.0 | 182 | 95.0 | 121 |
| Guessing secrets, MK | 103.3 | 166 | 91.8 | 114 |
| Failure, L34, $\delta=2^{-278.6}$ | 102.8 (117.8) | 165 (195) | 74.3 (106.3) | 128 |
| Failure, L35, $\delta=2^{-204.3}$ | 65.6 (80.6) | 91 (121) | 37.1 (69.1) | 91 |
| Failure, MK on ML-KEM-1024, $\delta=2^{-174.8}$ | 69.4 | 98 | 52.9 | 84 |
| Failure, MK on ML-KEM-768, $\delta=2^{-164.8}$ | 64.4 | 88 | 47.9 | 79 |
| Failure, MK on ML-KEM-512, $\delta=2^{-138.8}$ | 51.4 | 62 | 34.7 | 66 |
| † Failure against a holder of $\mathsf{dt}$, L34; L35 | 60.6; 42.0 | 81; 44 | vacuous | 68.1; 49.5 |
| Collisions in MK: $\kappa$ and binding | 84.5 | 106 †, binding only | 84.8 | |
| Lemma S | 106 | 172 | 95 | 117 |
| Theorem KE and $\mathsf{circ}$, root form | 69.2 | 127 | 61.8 | 76.5 |

Adding the rest of Theorem 5's guessing terms, as sketched there in model M, lowers the first two rows to 103.1 and 102.2. The last row gives 83 for a single note. It leaves out the closes of $\mathsf{circ}$, which count only the $T_1$ queries made while wallets run, and which reach 1 sooner in the two middle columns, at 118 and 56.

Among these rows the failure terms are often the first to give out, because the proofs know only the mean rate $\delta$ and sum it over all keys. ML-KEM's rates are those of FIPS 203, which are heuristic estimates ([Barbosa et al.](https://eprint.iacr.org/2025/1562)). Against classical attackers, the first column would read 207.6 for L34 and 133.3 for L35. Against a party that picks its own key seed, the sketch of Section 2 gives about 44 bits for our L34 and 32 for our L35. The like term for MK gives about 40, 37 and 31 at the three sets.

Some terms matter well before they reach 1. At the design's counts and $T_1=2^{64}$, either KEM's closes cost $2^{-63}$ and those of Theorem KE cost $2^{-46}$. The closes of $\mathsf{circ}$ cost $2^{-27}$, in the root form at $D=2^{40}$. The failure term is $2^{-77}$ for L34, $2^{-10}$ for MK on ML-KEM-1024 and $2^{-3}$ for L35. At counts $2^{64}$, even with $T_1=0$, the closes cost $2^{-57}$ for the diversified KEM, $2^{-25}$ for MK and at most $2^{-28}$ in Theorem KE, and the three failure terms are $2^{-85}$, $2^{-42}$ and $2^{-10}$.

The Module-LWE terms come on top. The rooted one reaches 1 when $Dn_An_1\mathsf{snd}$ nears $1/4$, or for MK when $Dn_Kn_1e_5$ nears $1/12$. To see the scale, model an advantage as the reduction's time, $T(T+q_D)$ or for MK $T(T+l')$, divided by the quantum [core-SVP cost](../../conventions.md#block-sizes) of the primal attack on the sender's instance. The next table gives $\log_2T$ where the rooted term then reaches 1, with $D=T$, doubled at the design's counts and rounded down as before. In the column after the block size, one key may take all $2^{40}$ payments. In the next, the payments are spread evenly over the keys, so that $n_An_1$ and $n_Kn_1$ are $2^{40}$.

| Set | Block size | Design's counts, $n_1=2^{40}$ | The same, spread | One wallet, $n_1=2^{20}$ |
|-|-|-|-|-|
| L34 | 624 | 3 | 23 | 41 |
| L35 | 860 | 34 | 54 | 61 |
| MK on ML-KEM-1024 | 877 | 37 | 54 | 68 |
| MK on ML-KEM-768 | 625 | 4 | 20 | 46 |

For ML-KEM-512, with a block size of at most 405, at the design's counts, and for every set at counts $2^{64}$ with $n_1=2^{64}$, the term exceeds 1 from the start. So in this model it gives out before the guessing and failure terms of Theorems QD and QM, in every column of the first table. If MK's reductions take time $T+l'$ instead (Section 3), the 37 rises to 75, past the failure term.

## 6. Open problems

Can the Module-LWE terms come out from under the root? For one challenge, implicit rejection and an injective encryption, [Kuchta et al.](https://eprint.iacr.org/2021/454) remove the root from the Fujisaki–Okamoto transform, at a loss of order $D^2$. [Maram and Xagawa](https://eprint.iacr.org/2022/1696) point to this route for round-3 Kyber, with the injectivity bounds of Ding, Esgin, Sakzad and Steinfeld (ACISP 2022). Lemma X is a bound of that kind, for all honest keys at once. The question is whether the rewinding of Kuchta et al. carries over to many challenges that are closed as the game runs.

Can a hidden $\mathsf{pk}$ be handled without the root in $\mathsf{circ}$ and without model M? With commitments that hide statistically it can (Lemma CK in C.6 of [the sealed-cell design](../systems/sealed-cell-design.md)), and the question stays for the keyed-data mode.

Is there a failure bound for the worst key? Without one, the bound on failures against a holder of $\mathsf{dt}$ gives 68.1 bits against quantum queries for one L34 wallet and 49.5 for L35. The classical term $T^2\delta/2$, from Theorem 2 of the KEM's page, gives 139 and 102.
