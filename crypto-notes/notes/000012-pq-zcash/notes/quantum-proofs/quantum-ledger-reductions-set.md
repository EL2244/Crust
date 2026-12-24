# Supplement: one parameter set under one quantum theorem

This page continues [the quantum reductions for a shielded ledger](quantum-ledger-reductions.md), which we call the main page. That page and its supplements offer many interchangeable pieces. What do we get if we choose one of each, and shrink the proofs as well?

We call the result *set W*, and Theorem E bounds the probability that a quantum attacker violates its safety. With ideal values for the hash, the bound on inflation, double spends and altered payments reaches 1/2 near $2^{63}$ queries and $2^{-20}$ near $2^{44}$, and it never falls below about $2^{-31}$. These figures count the work of wallets, relays, block provers and validators on a full chain, all of which the reduction reruns. They charge the attacker one step for each query, and leave out mining and wallets' scans. Enough scanning makes the bound vacuous, and so does enough mining, unless the proof of work is ideal too, miners draw a fresh random nonce for each try and publish only a try that wins, and the rule on difficulty bounds the blocks that they can be led to find. For theft, lost outputs and freezing we give no figure, since on a full chain that bound is vacuous for the prototype's signer, SLH-DSA-128f. With this signer, on a chain that is twenty years old, a payment uploads 366 kB, against 710 kB for the ledger that we start from.

Section S13 states the set and the theorem, which rests on three new pieces. A wallet proof with seven rounds halves the upload (S14). The reduction moves to a faster way of rewinding, and allows long signature keys (S15). A block proof tested at the Johnson radius saves bytes on chain (S16). Sections S20 and S21 give the figures and describe a prototype.

Notation, and results cited without a source, are those of the main page. The other S sections are in the supplements on [the clock](quantum-ledger-reductions-segments.md) (S1–S3, S6–S9), [options](quantum-ledger-reductions-options.md) (S4, S5, S10–S12) and [memos](quantum-ledger-reductions-memos.md) (S17–S19). Theorems A, B, C and L and the claim Restore are [the flat ledger's theorems](../systems/flat-ledger-theorems.md), and B1 and B2 are in [the page on privacy](quantum-ledger-privacy.md).

## The setting

The flat ledger has no recursion. A payment is a *transaction*, which goes on chain, and a *wallet proof*. The proof's Merkle tree and message digests use a fixed hash $h$, and its challenges come from a random oracle $G$. Only the digests, called the *stub*, stay on chain. The rest is the *proof body*, which includes the *ports*, public inputs that stay off chain. Two tests that call only $h$, Check and Tie, verify a body and match its ports to the transaction.

A *block prover* then makes a *block proof*, with a second oracle $G'$, that a list of transactions have such bodies. A reduction recovers the bodies with the block proof's *reader*. We call the round-by-round soundness of the two proofs (CK) and (RB). Their errors per round, after the prover's proof of work (*grinding*), are $\hat{\varepsilon}$ and $\epsilon$. A *type* of wallet proof fixes a circuit for $n$ inputs and a capacity of $K$ past epochs. An epoch here is $2^{15}$ blocks, about 28 days, so $K=256$ lasts twenty years.

Safety excludes six events: inflation (Sup), a double spend (Dbl), an altered payment (Dev), a lost output (Lost), theft (Thf) and a frozen note (Frz). The attacker makes $q$ superposed queries to each oracle, and the chain holds at most $N$ transactions.

Our quantum rewinding yields only one witness, so each transaction must be true or false by itself, given its history. Section 5 arranges this with *pins*, which are statistically binding commitments. Section 6 instead adds *clause 6* to the relation: the proof body holds the short part $sw$ of the witness, encrypted under a 32-byte key $ke$. Decrypting takes that key, which the sender's computer derives and never publishes. A key is *valid* if it yields a witness that is correct for the history, and a transaction is false if it has no valid key.

The reduction picks a transaction in superposition, with a *label* that holds its statement, first message and history. An operator called the *energy* measures how lucky its proof was. The algorithm *Cut* keeps the part of low energy, *Fill* rewinds it to collect Merkle columns, and *Find* turns the columns into a collision. True transactions have to be removed before the rewinding, and there are two ways to do that.

- The *searched variant* looks for the key by a Grover search, in time $t_K$, a little over $2^{128}$ hash calls.
- The *read variant* lays out the witness so that the proof contains the inner product of a challenge with $ke$. A Fourier transform on that challenge, the *read*, then tests for a valid key.

Theorem E assumes nothing about $h$. Its bound instead contains the success of explicit programs compiled from the attacker. $\mathrm{Col}(f)$ is a program's probability of finding a collision of $f$, and $\mathrm{Clp}(f)$ is its gap in the collapsing game, where it must tell a measured preimage from an unmeasured one. Here $f$ is $h$, its truncation $h_d$ to a digest, or its truncation $`h_{\omega}`$ to a note commitment $cm$. In both variants, some collision finders run the key search. This is complexity leveraging, and their terms are collected as Lev.

## S13. One set and one theorem

### The set

Set W is the ledger of Section 6, with the wallet proof of Section S14, the block proof of Section S16 and the memos of Section S17. Its $sw$ holds the digest $kd$ of the account's signature key rather than the key itself, so that key may be long (Section S15).

We compare W with the *base* set of the flat ledger, and with the *middle* set of Section 8, which lowers the base set's errors. The middle set's wallet proof opens more columns, and draws the first challenge over $\mathrm{GF}(2^{128})$ in place of $\mathrm{GF}(2^{112})$. The table is for two inputs and $K=256$. The middle set and W include the key, which would add 0.7 kB to the base set's body. [One script](../../code/quantum-proofs/quantum-ledger-reductions-set/readings/parameters.py) gives the wallet proofs' errors, and [another](../../code/quantum-proofs/quantum-ledger-reductions/readings/varying_fill.py) the on-chain bytes, from [the mean sizes of block proofs](../../code/shared/keccak-block-proof/means.out). These leave out the required memo, which adds 1,168 bytes with ML-KEM-768.

| | Base | Middle | W |
| --- | --- | --- | --- |
| Rounds; opened columns | 6; 128 | 6; 151 | 7; 62 |
| Wallet proof's error $\hat{\varepsilon}$ | $2^{-113.9}$ | $2^{-130.5}$ | $2^{-130.9}$ |
| Block proof's error $\epsilon$ | $2^{-116}$ | $2^{-130}$ | $2^{-134}$ |
| Bytes in a digest; in $cm$ | 52; 57 | 52; 57 | 59; 60 |
| Proof body | 710 kB | 815 kB | 366 kB |
| On-chain bytes per payment, at 910 per block | 908 | 962 | 870 |
| The same, at 75 per block | 3,935 | 4,505 | 2,398 |

W's other widths are those of the base set, and its wallet proof's parameters are at the end of Section S14. In the terms of Section S16, its block proof uses the coding bound called count (j) and sends no value at level 0, with the challenges of step 7 in $F$ and those of step 8 in $\mathrm{GF}(2^{256})$.

The proof body grows with the chain's age, from 334 kB at $K=128$ to 430 kB at $K=512$. Although it is smaller than the base set's, it is slower to verify: Check, which every relay runs, takes 5.6 ms on one core, against 3.1 ms (Section S21).

The saving on chain comes entirely from the block proof. W's transaction and stub take 673 bytes against 566, and with such a block proof the base and middle sets would leave only 766 and 799 bytes (Section S16). The figure at 75 per block also uses a longer code, which is slower to prove. Blocks that vary in size cost more per payment (Section S21).

### Hypotheses

We take [the flat ledger's assumptions](../systems/flat-ledger-premises.md), with a sound transparent pool, (Tr), and the model, compiler, caps and game of Sections 2 to 6. The game tries $N_F+2$ seeds for each dummy input, where $N_F\le 2^{60}$ bounds the nullifiers of two epochs. We also assume the following.

**Wallet proofs.** Every type ever admitted uses the proof of Section S14, with errors at most $\varepsilon_i$ and at least $b_i$ grinding bits in round $i$. In a round with $b$ grinding bits, its prover may try $2^{b+11}$ nonces. Its digests are truncations that extend $h_d$. It has at least 200 columns, in strata whose size divides $2^{32}$. All types have clause 6, with $kd$ in $sw$. The number of columns $\ell$, the number opened $t$ and the length $\bar{\ell}$ of a Merkle path are maxima over types.

**Correct circuits.** The constraints have the form given in Section 6 of the flat ledger's theorems. They hold exactly when the relation does, for every statement $x$ of the type's class that passes the tests of format and range, whose epoch index is $e\le K$, and whose derived fields $m,id,e,p$ are computed from it.

**The key's layout.** The witness is a table of rows of bits. For the read variant, the 256 bits of $ke$ sit at the same position, the *entry* $`I^{*}`$, in 256 of these rows. They are tied to the rest of the witness as Section S14 says, and no other constraint reads that entry. The last is a mechanical check of the circuits. W needs it in both variants, because its prover fills the entry $`I^{*}`$ of all other witness rows with random bits.

**Block proofs.** They are those of Section S16, with the rule (Pl) of Section 3. Their constraints hold exactly when Check and Tie pass, and honest proving fails only by running out of nonces, which have eight bits more than the round grinds. In the letters of that section, each level has $k\ge 2$ and $\ell\ge A\ge(1+1/2\bar{m})\sqrt{k\ell}$ for an integer $\bar{m}\ge 3$, and sends a value unless it is level 0. Steps 1 to 7 grind by that section's rule. The error of Theorem S16.2 is at most $\epsilon$ for every *format*, the levels listed for one size of block. [We compute it](../../code/quantum-proofs/quantum-ledger-reductions-set/toy-build/formats.py) for the seven formats at $K=256$, and Section S16 scales them to the fullest chain.

**Tie** includes the flat ledger's test that each input's second nullifier port is zero when $p=0$, that is, when the transaction shows nullifiers for only one epoch. Lemma 16(b) needs this to turn a valid key into a witness.

**Upgrades** are fixed code and meet Lemma B(a) of [the flat ledger's supplement](../systems/flat-ledger-theorems-details.md), so they keep timing, tree depths and block capacity. They also keep the ports, Tie, clause 6 and the history digest $zid$, which is taken at the epoch index $e$ of the transaction that cites it. Validators may prune, as in Section S7, but not across an upgrade.

**Freezing.** The event Frz has both of its guards from Section 4 of the flat ledger's theorems, without which a request made stale by an upgrade would count. Our validator has no rule on timestamps. If consensus adds one, the game grants it to the next block's header, as it grants the mining work, because the game's attacker mines every earlier block and chooses its timestamp.

The last three hypotheses come from Theorems A1 and A2, and apply equally to Theorems K3, K4 and S16.2 and to Corollary S14.4.

### The bound

We rewind with the *flat energy* of Section S4, a single quadratic form that replaces the main page's nested tests. We do without the *clock* of Section S1, a further speedup that needs the steps of the run to be addressable. The reduction has free parameters, fixed with its code, which trade the size of the terms against running time. We give them first for the searched variant.

*The energy* has a stiffness $\mathsf{x}\ge 2^{40}$, a slack $\mathsf{l}>0$ and a threshold $\mathsf{e}>0$, with $\mathsf{l}^{+}=1+\mathsf{e}/\mathsf{l}\le 4$. The round error that it sees is

```math
\bar{\varepsilon}=\max_i 2^{-b_i}\Big(\sqrt{\varepsilon_i}+\sqrt{(1+\mathsf{l})/\mathsf{x}}\Big)^2.
```

A larger $\mathsf{x}$ brings this closer to $\hat{\varepsilon}$, but the time for rewinding grows as $\sqrt{\mathsf{x}}$. We require $\tau_i\le 2^{-20}$, where

```math
\gamma_i=1+\sqrt{\mathsf{x}\varepsilon_i/(1+\mathsf{l})},\qquad\tau_i=2^{b_i}\bar{\varepsilon}/\gamma_i,\qquad\bar{\mathsf{x}}=\mathsf{x}+4+\max_i\sqrt{\mathsf{x}\varepsilon_i(1+\mathsf{l})}.
```

*Cut* separates energies below $`\mathsf{e}_1=\mathsf{e}+2^{-10}`$ from those above some $`\mathsf{e}_2>\mathsf{e}_1`$. Its length $\mathsf{n}$ is a multiple of 16, and $`\delta<1`$ is its error in Lemma S4.5, at $`\sin^2\vartheta_j=\mathsf{e}_j/\bar{\mathsf{x}}`$.

*Fill* may lose $\zeta,\zeta_1>0$, and runs for $`\bar{J}=\lceil\log_{1.63}(t/\zeta_1)\rceil<2^{29}`$ epochs of its own. We require $\zeta/(2.25\bar{J}\ell)\le 1.63^{-\bar{J}}/1000$, and that a margin $`\zeta_0=1-\mathsf{e}_2-\zeta_1-\zeta-2^{-9}>0`$ is left.

*Amplitude amplification* picks out a false transaction among $N\ge 4$. Its length is $\mathsf{m}'\ge 1$ (Theorem Q's $\mathsf{m}$), with $\mathsf{b}=(4\mathsf{m}^{\prime 2}-1)/3N\le\frac{1}{4}$. It is tried $C\ge 1$ times, and $C'\ge 1$ times in a second rewinding, which serves theft and freezing. Put $`\mathsf{W}_0=1-(1-\mathsf{b}+1.1\mathsf{b}^2)^C`$ and $`\mathsf{W}'_0=1-0.82^{C'}`$.

Now for the terms. As on the main page, $p_0=2^{-256}$, the whole run makes $Q$ queries, and a block proof covers at most $N_1$ transactions. The queries for wallet proofs' challenges enter as $\Lambda=2q+\sqrt{q_c+7N}$, where $q_c$ counts the classical ones, and those for block proofs as $\Lambda'$. The first term pays for a block proof from which the reader cannot recover the bodies:

```math
\kappa=\Big(\Lambda'\sqrt{\epsilon}+8\sqrt{N_1Q^3p_0}\Big)^2+(4Q+29Q^3)p_0.
```

The second bounds the attacker's luck in wallet proofs. Its summand $\Lambda^2\bar{\varepsilon}$ gives the main term, and its gaps belong to the *entry games*, which measure a proof's messages:

```math
\bar{\Psi}=1.0274\big(\Lambda^2\bar{\varepsilon}+64Q^3p_0\max_i\gamma_i\big)+N\sum_i\gamma_i\big(\mathrm{Clp}(h_d)+(i-1)\mathrm{Clp}(h)\big).
```

The next two pay for the two rewindings:

```math
p_h=\frac{\mathsf{l}^{+}(1.63\bar{J}\bar{\ell}\,\mathrm{Clp}(h)+4\,\mathrm{Col}(h)+\delta)}{(1-\delta)\zeta_0\mathsf{W}_0},\qquad p'_h=\frac{1.63\bar{J}\bar{\ell}\,\mathrm{Clp}(h)+\mathrm{Col}(h_{\omega})+C'\delta}{\zeta_0\mathsf{W}'_0}.
```

The last holds a signature forger's success euf and the KEM's failure rate cor, for $U$ accounts with $J$ addresses each:

```math
\varepsilon_u=U(\sqrt{\mathsf{euf}}+T2^{-127})^2+UJ\Lambda_1^2\mathsf{cor}+\sum_i\mathrm{Col}_{|d_i|}+T^22^{-251}.
```

Here $T$ is the time of a run, $\Lambda_1\le 2T+1$ is as in Theorem A1, and $`\mathrm{Col}_j`$ is the probability that one run shows a collision on $j$ bits in the clear. Lev is as in Theorem A2.

*The read variant* differs in four places. The square in $\bar{\varepsilon}$ gains $1/\mathsf{x}$ at $i=6$, and $\bar{\mathsf{x}}$ gains 1. In $\mathsf{b}$, the number $y=N\mathsf{l}^{+}$ replaces $N$. Finally,

```math
p_h=\frac{1.63\bar{J}\bar{\ell}\,\mathrm{Clp}(h)+\mathrm{Col}(h)+C\mathsf{b}y\delta}{(1-\delta)\zeta_0\mathsf{W}_0}.
```

**Theorem E (safety of set W).** Under the hypotheses above, the following hold in either variant, each with its own free parameters.

- (a) Even if the attacker holds every seed, Sup, Dbl or Dev has probability at most $`\varepsilon_E=\kappa+\mathrm{Col}_{254}+1.002\bar{\Psi}/\mathsf{e}+p_h+\mathrm{Lev}`$.
- (b) If Ver accepts every output of Sign, the probability that any of the six events occurs is at most $`\varepsilon_E+p'_h/(1-\delta)+\varepsilon_u`$.

*Proof.* Corollary S14.4 and Theorem S16.2 give (CK) and (RB), and so replace the hypotheses of Theorem A2 on the two proofs. Theorem K3 then gives both sums, in which each term is charged the full budget of queries.

Theorem S gives $\kappa$, and Lemma 7 gives $\bar{\Psi}$. In the searched variant, $p_h$ comes from Theorem K1, with $N_0=y=N$ and $\Gamma=1$. In the read variant it comes from Theorem K2, by Lemmas S14.2 and S14.3, whose condition holds since $`4/|\mathbb{B}|=2^{-14}<2^{-10}`$. Theorem S4.6 gives $`p'_h`$, with $N_0=1$, $y=4$, $\delta_W=0$ and its own $\mathsf{m}=1$. That rewinding has no read, so the theorem's condition on the field drops out. Its false labels are the charged ones outside the $\Theta^{+}$ of the first rewinding, so the two share $\bar{\Psi}$.

Lemma S15.1 makes each gap of Fill that of a single program, and Section S15's bound on Stop, the event that honest proving fails, gives the last term of $\varepsilon_u$. The new memos keep the argument for Lost (Section S17). ∎

The bound is only as meaningful as its programs are fast. We estimate their times by counting steps on quantum-addressable memory; on plain circuits the times are about squared. The time $T$ bounds the sum of four things:

- the run;
- the test Sel that a transaction is accepted, which reads one body out of its block proof (the procedure Bd) and runs Check and Tie;
- the test Ref of a charge (Section S15), which runs Ver and $h^{\mathsf{vk}}$;
- a pass over the flags of classical queries, Fill's table of columns and its *boxes*, the registers that receive new columns (Section S4).

In the read variant, $T$ also covers the test Val for a valid key, computing the symbol of Lemma S14.2, and copying $z_6$ and $`\mu_{\le 6}`$. The time $T'$ adds Rd, the reading of a transaction's history $Z$, the test *sound* that the statement agrees with $Z$, an index of $Z$, the decoder, Brk, all readers and a table of the calls seen in the clear. The label holds the index and the outcome of that test, so Val reads them within $T$. With $K_0$ as in Section 4, at the least $\tau_i$, put

```math
t_x=2T\sqrt{\bar{\mathsf{x}}},\qquad t_F=\big(3.55\bar{J}^2\ell/\zeta+2^{12}(\bar{J}+2)\big)t_x,\qquad t_C=(9\mathsf{n}/8+4)T.
```

| Program | Its success appears as | Time, or that of its first stage | Second stage |
| --- | --- | --- | --- |
| Entry games | Clp in $\bar{\Psi}$ | $2T'$ | $(2K_0+2)T$ |
| Fill | Clp in $p_h$ | $T_2=2C\mathsf{m}'t_K+t_C+t_F$ | $12.7\bar{J}\ell t_x/\zeta$ |
| Find | Col in $p_h$ | $T_2+T'+t_K$ | |
| Fill′ | Clp in $`p'_h`$ | $`T'_2=2C'(t_C+2T')+t_F`$ | $12.7\bar{J}\ell t_x/\zeta$ |
| Find′ | Col in $`p'_h`$ | $`T'_2+T'`$ | |
| One run | $`\mathrm{Col}_{254}`$ and $`\mathrm{Col}_{\vert d_i\vert}`$ | $T'$ | |

In the read variant, $T_2=2C\mathsf{m}'(t_C+2T')+t_F$ and Find takes $T_2+T'$, so only the finders of Lev run a search.

### What the bound is worth

To get figures, we put in the values that Col and Clp would have for an ideal hash (Section S3). This is a heuristic, since no circuit can evaluate such a hash. We use the four *hash bounds* of Section S20. Y is our bound for a random function, and R is a more cautious value with a square root. M is our bound for an ideal sponge, and M₂ is M with time counted more cautiously.

On the worst of the four, and taking the better variant, [we compute](../../code/quantum-proofs/quantum-ledger-reductions-set/readings/digits.py) that bound (b) without $\varepsilon_u$ reaches 1/2 at $2^{63.3}$ queries, $2^{-10}$ at $2^{56.0}$ and $2^{-20}$ at $2^{44.3}$. It never falls below about $2^{-31}$. Bound (a) is almost the same. These figures allow $2^{26}$ steps of honest work for each transaction, where W's programs take $2^{24.6}$. They leave out scans and mining. Section S20 gives the count, and shows how such work lowers the figures or makes the bound vacuous.

It helps to see [one choice term by term](../../code/quantum-proofs/quantum-ledger-reductions-set/checks/term_count.js). Take the searched variant with two inputs, $q=2^{63}$ and $N=2^{38}$. Then $T=2^{67.6}$, $T'=2^{73}$ and $t_K=2^{131.7}$, in units of which a hash call takes eight. Choose $\mathsf{x}=2^{116}$, $\mathsf{l}=\frac{1}{2}$, $\mathsf{e}=0.7$, $`\mathsf{e}_2-\mathsf{e}_1=0.005`$, $\zeta=0.2$, $\bar{J}=15$, $\delta=2^{-80}$, $\mathsf{b}=\frac{1}{4}$ and $C=C'=4$.

The main term is then $10.6q^2\hat{\varepsilon}=2^{-1.5}$, and $\kappa=2^{-6.0}$. The table gives the hash terms, as $\log_2$. A program's *weight* is the factor that multiplies its success, and the last four columns give the product.

| Program, and its target | Time of each stage | Weight | R | Y | M | M₂ |
| --- | --- | --- | --- | --- | --- | --- |
| Entry games, on $h_d$ and $h$ | 74, 125.8 | 42.4, 44.5 | −4.9 | −173.2 | −87.8 | −48.8 |
| Fill, on $h$ | 154.8, 152.4 | 14.5 | −8.9 | −32.7 | −30.4 | −24.1 |
| Find, on $h$ | 154.8 | 8.4 | −38.7 | −38.7 | −37.7 | −34.7 |
| One run, on 254 bits | 73 | 0 | −34.5 | −34.5 | −34.5 | −31.5 |
| Lev, on $h$ (two keys), $`h_{\omega}`$ and $h$ | 132.7 | 42, 40, 75 | −38.5 | −38.5 | −37.5 | −34.5 |
| Fill′ and Find′, on $h$ and $`h_{\omega}`$ | 154.5, 152.4 | 13.2, 5.2 | −9.7 | −10.9 | −10.9 | −7.9 |

In all, bound (b) without $\varepsilon_u$ is at most 0.40 on R and 0.37 on the others. The wallet proof's error accounts for most of this, even though the programs that attack the hash run for up to $2^{155}$ units.

The read variant needs its own tuning, since this choice gives it 1.08 on R. With $\mathsf{x}=2^{117}$, $\mathsf{e}=0.75$, $`\mathsf{e}_2-\mathsf{e}_1=0.05`$, $\zeta=0.1$, $\delta=2^{-52}$ and $C=2$, its Fill takes $2^{157.7}$ units, and its sum is at most 0.39 on all four bounds.

We give no figure for theft, lost outputs or freezing. The forger behind euf runs for $2^{64}$ steps or more whatever $q$ is, with up to $2^{64}$ signatures per key. That is too long for the prototype's signer, SLH-DSA-128f, whose hash values have 16 bytes: ideal values make $\varepsilon_u$, and so the whole of bound (b), vacuous at every $q$, even for one account. For SPHINCS+ at these sizes, Theorem 3 and Table 1 of [Hülsing and Kudinov](https://eprint.iacr.org/2022/346) give terms of order $t^22^{-128}$ and $16\cdot 12t\,2^{-64}$ for $t$ quantum queries, and both reach 1 by $t=2^{64}$. For [our own signer](../signing/hash-signer-many-keys.md), with its hash taken as a random function, 18-byte values keep the bound on theft below 1/2 up to $2^{63.2}$ queries, apart from the KEM's term.

For cor, FIPS 203 gives ML-KEM-768 a heuristic estimate of $2^{-164.8}$. At $2^{63}$ queries, the KEM's term in $\varepsilon_u$ is then about $2^{-36.8}$ per address (Section S8), which passes 1/2 for $2^{30}$ accounts with 64 addresses each.

W owes its small sizes to two coding results: [the polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md), and count (j), which is Theorem 9.2 of [Bordage, Chiesa, Guan and Manzur](https://eprint.iacr.org/2025/2051). Theorem 4.1 of [Ben-Sasson et al.](https://eprint.iacr.org/2020/654) can replace both, if we test only up to half the code's distance. Theorem E then holds with six rounds, by Theorem L and Lemma 6. For the middle set at W's widths, it reaches 1/2 at $2^{62.8}$ queries and $2^{-10}$ at $2^{56.1}$. That set uploads 815 kB, and its wider digests and commitments add 48 bytes to the middle set's bytes on chain.

### Other forms of the theorem

**Classical attackers.** Theorems A and C and Restore hold on W, under the flat ledger's assumptions. The classical extractor gives whole witnesses. Clause 6, the key's ties and $zid$ only restrict the prover, and the game's honest prover meets them. The term for Stop gains $Tp_0$. With ideal oracles, the bound on Sup, Dbl and Dev then has 120.2 bits, against 112.1 for the base set. This is on hash bound L of Section S9, which applies Claim 1 of TurboSHAKE's designers, [Bertoni et al.](https://eprint.iacr.org/2023/342), at work $2^{240}$.

**Short signature keys.** With only $kd$ in $sw$, a valid key $ke$ no longer shows that the signature verifies. So for theft or freezing the run writes a *charge*, which names the suspect transaction, and the reduction rewinds that one too. This is the term $`p'_h`$. If the signature key is short, as in the prototype, $sw$ can keep $vk,uw,k$ as in Section 6, for 64 more bytes of proof body. Bound (b) is then $\varepsilon_E+\varepsilon_u$. Theorem K4 covers signers that may refuse.

**Parallel queries.** For queries made in parallel layers, take $\Lambda$, $\Lambda'$ and $\kappa$ from Section S2, and its $\varepsilon_Z$ in place of $64Q^3p_0$, with the $66\Sigma^2$ of Section S15 in the searched variant. This adds the hypotheses of Section S2: a schedule fixed in advance, common positions for the grinding bits and, on the block proof's levels, four grinding bits per round and $\mathsf{L}\le 2^{31}$.

**Pins.** W's proofs also serve the ledger with pins. Bound (a) becomes the $\varepsilon_a+\varepsilon_1$ of Theorem A1, by Lemmas S14.2 and S14.3, Theorem S4.6 and Corollary Q′. It has $`N'_0=2`$, $y\ge\max(4,2\mathsf{l}^{+})$, $\delta_W=2^{-63}$ and $\Gamma=N$, and for two inputs the read covers $|\mathcal{I}|=112$ polynomials.

**Privacy (sketch).** Theorems B1 and B2 carry over, by Sections S14 to S16, and [the last step of Theorem B](../zero-knowledge/privacy-theorem-last-step.md) remains a sketch for this set. If an address's blinding value $bl$ is disclosed, B2(c) gains the whole bound of Theorem S4.6 for one charge. The memos of Section S17 change $pid$ and the devices, and privacy is then Theorem B3 of that section, which has three more terms.

### A key or pins?

Both are there to make the reduction work, and on W's proofs they nearly tie. On the worst hash bound, (a) reaches 1/2 at $2^{63.4}$ queries with the key and at $2^{62.9}$ with pins, and its least values are $2^{-31.3}$ and $2^{-29.8}$.

The key leaves notes and addresses as they are, and leaks two items fewer (Section 7). It also has a better bound against parallel attackers. For queries in $D_q=2^{32}$ layers, on hash bound M, bound (a) reaches 1/2 at $qD_q=2^{123.5}$, against $2^{104.9}$ with pins, or $2^{117.2}$ after two changes to the format of block proofs (Section S20).

The key's price is the leverage. However small the attacker, the finders of Lev take about $2^{133}$ units, with searches $2^{128.6}$ deep and weights up to $2^{75}$. The argument depends on $ke$ being short, so it has no asymptotic form. Pins need no search, and their slowdown is polynomial in the queries, $N$ and $1/\delta$. Either must be in every type from the first block. Section S10 relaxes this for the key in one case, outside Theorem E, and even there $cm$ must have its 60 bytes from the start.

The key also leaves a lasting ciphertext in every proof body, which holds the notes' secrets $nk,bl,rcm$, their values and $kd$, and opens the encrypted signature. And we have put $ke$ exactly where the proof can read it. That is a hazard of our construction, if a prover ever uses one *tape*, its seeded randomness, under several sets of challenges. The rules of Section S14 forbid this, but faulty code could do it. Two messages would then lead straight to the key, and W lengthens both paths with random bits. The letters are those of Section S14, and the counts are [computed here](../../code/quantum-proofs/quantum-ledger-reductions-set/readings/parameters.py).

The message $v$ is a random combination of all witness rows over a 128-bit field, plus a multiple of one masking row over that field. So each set of challenges reveals 128 linear equations on the bits at the entry $`I^{*}`$. If these were only the key's 256 bits and the mask's 128, three sets would reveal the key. This is why W fills the entry in all other witness rows. At $K=256$ there are 21 blocks of 8,192 rows, so $v$ has $172{,}032+128$ unknown bits at that entry, which take 1,345 sets.

The opened columns give 62 values of each committed polynomial per set, and its masks are 128 coefficients. They hide two sets of columns. Take an observer who can guess what the rows of a key's polynomial hold above $`I^{*}`$. It is left with a polynomial of degree below 136, which three sets determine. So the prototype also randomizes, in these 16 polynomials, the next 45 entries, which no constraint reads. That raises the bound on the degree to 496, which takes eight sets.

None of this makes a reused tape safe, since zero knowledge holds for one set of challenges only. These counts cover only $v$ and the columns, and other messages leak too: the masks of $g$, for one, cancel between two sets. From the third set on, the columns give linear equations on every row of the witness, and after about 241 sets enough distinct columns are open to interpolate all of it.

## S14. Seven rounds, and the read at a later round

Most of a wallet proof is opened columns, so we want each to be worth more. An opening is worth $\log_2(\ell/A)$ bits of soundness, if a table must fit $A$ of the $\ell$ columns. In the base set that is 0.73 bits, and the Johnson radius, $A\approx\sqrt{k\ell}$ for a code of dimension $k$, would give 1.15. With [the polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md) it gives 1.8. That test combines the committed polynomials with random polynomials, rather than random scalars, and the prover sends the result $g$ in full.

The test proves less than the usual one, and this causes two difficulties. First, it shows only that the committed words are fractions. For example, a prover can commit to the values of $1/(X-c)$, for a point $c$ outside the domain. This passes whenever its multiplier vanishes at $c$, which in our field has probability about $2^{-32}$, far too much to rule out. So we take each fraction's polynomial part as the witness. That works because the prover's last claim is linear: if a linear combination of the fractions equals a polynomial $v$, then so does the same combination of their polynomial parts.

Second, the columns alone do not determine the fractions. The prover is bound only once $g$ is sent. The challenge that batches the constraints must therefore wait for $g$, which costs a seventh round. So must the challenge of the read, which Lemma 6 takes from round 1. We move it to round 6.

### The protocol

We keep the masks and letters of the six-round proof, in Section 6 of [the flat ledger's theorems](../systems/flat-ledger-theorems.md), and recall it briefly. Its fields are $`\mathbb{B}=\mathbb{F}_{2^{16}}`$ and $\mathbb{K}$, of size $2^{128}$. The prover packs the witness into polynomials $`f_i\in\mathbb{B}[X]_{<k}`$, and commits to their values at $\ell$ points, one *column* per point.

Put $Y=\sigma(X)$, for a binary $\sigma$ of degree $\mu$, and $k=\mu k_0$. With a basis $(e_u)$ of $\mathbb{B}$, each $f_i$ is a sum of $16\mu$ terms $`e_uX^p\varphi_{up}(Y)`$. The binary polynomials $`\varphi_{up}`$ are its *components*, and $p$ is their *phase*. A row of the witness is one component, and its $k_0$ bits are its *entries*, of which the lowest $t'$ are masks.

Three sumcheck messages $P_i$ reduce the constraints, batched by $\lambda$, to claims $v=w(r)$ and $v_0=w^0(r)$ about linear combinations of rows. A last combination $z$ of the $f_i$ proves these at a random $\theta\in\mathbb{K}$, whose minimal polynomial is $`m_{\theta}`$. Check (0) tests degrees, and checks (1) to (3) test the sumcheck. Check (4) is $\mathrm{rd}(z)(\theta)=(v+\xi v_0)(\theta)$, for a fixed $`\mathbb{F}_2[Y]`$-linear map rd. Check (5) opens one column in each of $t$ equal *strata*, and tests that it *fits* the formulas for $g$ and $z$.

Now let $`\mathbb{F}=\mathbb{F}_{2^{32}}`$, with basis $\kappa_0,\kappa_1$ over $\mathbb{B}$, and let $`X_0,\ldots,X_{\mathsf{m}}`$ be a basis of $`\mathbb{B}[X]_{\le\mathsf{m}}`$. Give each $i\le M$ a monomial $`\mathrm{mon}_i`$ of its own, of degree at most $\mathsf{d}$. Let $\mathcal{I}$ be a set of indices whose $f_i$ hold witness rows; these will hold the key. The seven rounds are as follows.

1. The prover commits to $(f_1,\ldots,f_M,U_0,U_1)$, where the masks $U_p$ are uniform of degree below $k+\mathsf{m}$. The challenge consists of scalars $`\mathsf{u}_j`$ and vectors $`\mathsf{u}'_j`$, all independent and uniform over $\mathbb{F}$. They give the multipliers $`\alpha_i=\sum_j\mathsf{u}_j\mathrm{mon}_i(\mathsf{u}'_j)X_j`$.
2. It sends $`g=\sum\kappa_pU_p+\sum\alpha_if_i\in\mathbb{F}[X]_{<k+\mathsf{m}}`$, and receives the challenges that give $\lambda$.
3. It sends $P_1$ and receives $r_1$.
4. It sends $P_2$ and receives $r_2$.
5. It sends $P_3$ and receives $r_3$.
6. It sends $v$ and $v_0$. It receives $\theta$ and $\xi$, which with the $r_i$ fix the polynomials $R_i$, and a vector $\mathsf{a}\in\mathbb{B}^{\mathcal{I}}$. This vector is raw oracle output, at fixed positions apart from the grinding bits, the link and the words that give $\theta$ and $\xi$.
7. It sends $`z=\sum_{i<M}R_if_i+m_{\theta}(Y)\big(f_M+\sum_{i\in\mathcal{I}}\mathsf{a}_if_i\big)\in\mathbb{B}[X]_{<k+128\mu}`$, and receives the points to open.

The sum over $\mathcal{I}$ is there only for the read, and it costs no bytes. Check (4) sees $z$ only modulo $`m_{\theta}`$, so the quotient is free to carry an inner product with $\mathsf{a}$.

All else is as for six rounds: the constraints, the other masks (with $\mu t'\ge t$ and $t\le k_0-128$), the distributions of the other challenges, and the checks, with these degrees and formulas. Challenges are drawn from oracle answers as in Section 5. The type's digest ty fixes the number of rounds, the fields and bases, $\mathsf{m}$, the monomials, $t'$, $\mathcal{I}$, the challenges' positions, the strata, the $b_i$, the truncations and the widths of nonces.

The tape is keyed by $ck_1$, which depends on ty, the software build, $x$ and the witness, and it also reads the ports and the witness. It supplies all masks, including $U_p$ and $f_M$, the salts, the digest key and the random bits at entries that no constraint reads. These inputs fix the rows, and the prover always takes the least nonce. So one tape meets only one set of challenges.

### Soundness and zero knowledge

We use the polynomial-multiplier test in this form. Let $A\ge k+3\mathsf{m}$ with $\mathsf{m}\ge 1$, or let $A>k+2\mathsf{m}$ with $(X_j)$ a Lagrange basis, whose nodes may lie in the domain or not. Fix any columns. Except for a bad set of $\alpha$, of density

```math
\varepsilon_1=\Big(\frac{\mathsf{d}+1}{|\mathbb{F}|}\Big)^{\mathsf{m}+1}\binom{\ell}{k+2\mathsf{m}+1}\Big/\binom{A-\mathsf{m}-1}{k+\mathsf{m}},
```

the following holds on every set of $A$ or more columns that fit some $g$. There are polynomials $D\ne 0$ and $P_i^{\circ}$ over $\mathbb{B}$, with $\deg D\le\mathsf{m}$ and $`\deg P_i^{\circ}<k+\mathsf{m}`$, such that $D$ times the word committed as $f_i$ equals $P_i^{\circ}$ there, for all $i$.

This is Theorem 1G of [the test's page](../short-proofs/reed-solomon-polynomial-multipliers.md) with its Lemma 4, taking each line $X_j$ as a group with a block of its own, and $`\xi_j=\mathsf{u}_j`$. We only have to add that a nonzero sum $`\sum\pi_i\mathrm{mon}_i`$ vanishes with probability at most $\mathsf{d}/|\mathbb{F}|$, by Schwartz–Zippel.

Recall that (CK), column knowledge, gives each challenge but the last a bad set, of density $\varepsilon_i$. If none is bad, and the verifier accepts with all openings inside some set of columns with probability above the last error, then a decoder finds a witness from those columns. (Z1) says that the messages and opened columns can be sampled from the instance and the challenges alone.

**Theorem S14.1 (the seven-round proof).** Let $A$ be as above, and also $A\ge k+128\mu+\mathsf{m}$. Then (CK) holds with the errors

```math
\varepsilon_1,\qquad\frac{8}{|\mathbb{K}|},\qquad\frac{d_i}{|\mathbb{K}|-m_i}\ \ (i=1,2,3),\qquad\frac{k_0+16\mathsf{m}-1}{|\mathbb{K}|-2^{64}}+\frac{1}{|\mathbb{K}|},\qquad\Big(\frac{A-1}{\ell}\Big)^t,
```

where $d_i$ bounds the degree of $P_i$ and $m_i$ is the size of its domain. The last error gains the factor for draws of Section 5, unless the strata's size divides $2^{32}$. For all challenges, (Z1) holds and the proof is perfectly complete. A failed draw counts towards the event Stop.

*Proof of (CK).* Suppose that $\alpha$ is not bad and that $A$ columns fit $g$. Take $D$ and $P_i^{\circ}$ for the set of all columns that fit, and put $\varphi_i=P_i^{\circ}/D$. Any solution on $A$ of these columns gives the same fractions, because the cross differences have degree below $k+2\mathsf{m}$. So the columns, $\alpha$ and $g$ determine $\varphi$, and we fix $D$ by some rule. If there is no $\varphi$, all later bad sets are empty.

*Fractions have components too.* The $e_uX^p$ are a basis of $\mathbb{B}(X)$ over $`\mathbb{F}_2(Y)`$. So every fraction has components, which do not depend on $D$, and its degree is the largest $`p+\mu\deg\varphi_{up}`$ among them. To bound their degrees, let $`\chi_D\in\mathbb{F}_2[Y]`$ be the characteristic polynomial of multiplication by $\sigma$ on $\mathbb{B}[X]/D$, which has degree $16\deg D$. By Cayley–Hamilton, $D$ divides $\chi_D(\sigma)$. So $\chi_D(\sigma)\varphi_i$ is a polynomial. Its components have degree below $k_0+16\mathsf{m}$, and dividing them by $\chi_D$ gives those of $\varphi_i$.

*The decoder.* Let pp take the polynomial part of each component, modulo $Y^{k_0}$. It is linear over $\mathbb{B}$ and over $\mathbb{K}$, and $`\mathrm{pp}\,\varphi_i=(P_i^{\circ}\ \mathrm{div}\ D)\bmod\sigma^{k_0}`$. The decoder takes $k+2\mathsf{m}$ columns of its set that fit $g$. For each $i$ it finds a fraction of the allowed degrees on them, by interpolation and Euclid's algorithm. By the same count of degrees, this fraction is $\varphi_i$. It outputs the rows of $`\mathrm{pp}\,\varphi`$.

*The bad sets.* Let a star mark the true value of a quantity for those rows, and let $v^{\circ},v_0^{\circ}$ be $w(r),w^0(r)$ computed on the fractions themselves. If the rows are not a witness, these challenges are bad:

- in round 2, a root of $`\sum_{\mathrm{grid}}\Phi^{*}-\sum\lambda_{\iota}y_{\iota}`$, the defect of the batched constraints, which is not constant because the sum of the mask $`\Psi^{*}`$ is fixed before $\lambda$;
- in rounds 3 to 5, an $r_i$ at which $P_i$ agrees with $`P_i^{*}`$, although $`P_i\ne P_i^{*}`$;
- in round 6, a pair $(\theta,\xi)$ for which $\chi_D\cdot\big(v-v^{\circ}+\xi(v_0-v_0^{\circ})\big)$ vanishes at $\theta$, although $(v,v_0)\ne(v^{\circ},v_0^{\circ})$.

Counting roots gives the stated densities. No bad set depends on $\mathsf{a}$ or on the decoder's set of columns.

*The witness.* Acceptance with probability above the last error gives checks (0) to (4), and $A$ columns of the set that fit both $g$ and $z$. Subtract from $z$ its formula at $\varphi$, and multiply by $D$. The result has degree below $A$ and vanishes on those columns, so

```math
z=\sum_{i<M}R_i\varphi_i+m_{\theta}(Y)\Big(\varphi_M+\sum_{i\in\mathcal{I}}\mathsf{a}_i\varphi_i\Big).\tag{∗}
```

Multiply this by $\chi_D(\sigma)$, apply rd and put $Y=\theta$. The terms with $`m_{\theta}`$ vanish. Since $(\theta,\xi)$ is not bad, check (4) gives $v=v^{\circ}$ and $v_0=v_0^{\circ}$. As pp is linear and fixes $v$ and $v_0$, they are also the true values for the decoded rows. Checks (3), (2) and (1) then show that these rows are a witness, as in Theorem L.

*Proof of (Z1).* Steps (i) to (vii) in the proof of Theorem L do not use $\alpha$, $g$ or the order of the challenges, and they use $z$ only modulo $`m_{\theta}`$. In step (viii), $f_M$ masks the quotient of $z$, which has degree below $k$, and then the $U_p$ mask $g$. Their openings follow from check (5), since $`m_{\theta}`$ has no root in $\mathbb{B}$. ∎

The powers $X^p$ and the basis of the entries may be replaced by any binary bases graded by degree, as in the prototype. Likewise, "modulo $Y^{k_0}$" may be any one binary projection onto degrees below $k_0$, such as dropping the higher basis elements, and the decoder then applies it to $`P_i^{\circ}\ \mathrm{div}\ D`$. We use pp, here and below, only as a linear map on components that fixes those degrees.

### The key's place, and the block proof

The constraints and Lemma R are those of Section S1 of [the flat ledger's supplement](../systems/flat-ledger-theorems-details.md), with the additions of our Section S7. Let $\Omega$ be the secret that the reduction reads, called the *word*. For $i\in\mathcal{I}$, the 16 components of $f_i$ of phase 0 are witness rows, and each holds one bit of $\Omega$ at the entry $`I^{*}=t'`$, just above the masks. So one coefficient of $f_i$ is 16 bits of $\Omega$. The cross equations of Section S7 tie these bits to the rest of the witness.

The key takes $|\mathcal{I}|=16$ polynomials. Pins take $16(3n+1)$, or $4(25n+4)$ with the option "hits" of Section S4.

The block proof needs small changes to its five groups of constraints, in Section S2 of that supplement. Its tables name a tower of fields $\mathbb{B}\subset\mathbb{F}\subset F$. Groups 1 to 3 take seven digests and set a padding word of $g$ to 0, and group 5 reads the longer $g$. Group 4 tests both fits at a point $y$ at once, by

```math
g(y)+\kappa'z(y)+\sum\kappa_pU_p+\sum(\alpha_i+\kappa'R'_i)(y)f_i=0.
```

Here $U_p,f_i$ are the column's values and $\kappa'\in F\setminus\mathbb{F}$. We put $`R'_M=m_{\theta}(\sigma)`$ and otherwise $`R'_i=R_i+\mathsf{a}_im_{\theta}(\sigma)`$, with $`\mathsf{a}_i=0`$ outside $\mathcal{I}$. The weights still depend only on ty, $x$ and the challenges, and the depth is still 3. So that supplement's Lemma S2.1 and Theorem S2.2, and with them (RB), hold as proved, and the rule (Pl) is kept.

### The read

The read uses a *symbol* $\mathsf{y}$, computed from the proof, that equals $`\langle\mathsf{a},\Omega^{*}\rangle+\mathsf{y}_0`$ on *good* transcripts. These are defined in (CK′) of Section 4: they are accepted with no bad challenge, and all the accepting challenges of the last round count as bad unless their density exceeds the last error. Here $`\Omega^{*}`$ is the word of the decoded witness, and neither it nor $`\mathsf{y}_0`$ depends on $\mathsf{a}$. Condition (SY) of Section 4 asks for this in round 1, with $`\Omega^{*}`$ fixed by the columns. We now let $`\Omega^{*}`$ depend on earlier rounds too. In (SY°), and from Lemma S14.3 to the end of this subsection, the letters are those of the main page.

**(SY°)** At some round $`i^{\circ}<r`$, the *challenge cell* $`\mathsf{C}_{z_{i^{\circ}}}`$, the register for the oracle's answer, holds $\mathsf{a}$ raw, apart from the grinding bits. The symbol $\mathsf{y}$ is an efficient function of the proof body and the record (statement, digests and challenges). The circuit's tables, $x$, the columns, the messages $`\mu_{\le i^{\circ}}`$ and the challenges $`\rho_{<i^{\circ}}`$ fix $`\Omega^{*}`$, and fix a function $`\mathsf{y}_0`$ of that cell that does not read $\mathsf{a}$. The rest is as in (SY).

**Lemma S14.2 (the symbol).** The seven-round proof meets (SY°) at $i^{\circ}=6$, with symbols in $\mathbb{B}$.

*Proof.* Let $L$ apply pp and take the coefficient at phase 0 and entry $`I^{*}`$. Put $`\mathsf{y}=L(z/m_{\theta})`$ and $`\Omega_i^{*}=L(\varphi_i)`$. The components that $L$ reads are witness rows, so $`\Omega^{*}`$ is the word of the decoded witness. A good transcript is accepted, given its first six challenges and all its messages, with probability above the last error, so (∗) holds. Dividing it by $`m_{\theta}`$ and applying $L$, which is $\mathbb{B}$-linear, gives

```math
\mathsf{y}=\sum_{i\in\mathcal{I}}\mathsf{a}_i\Omega_i^{*}+\mathsf{y}_0,\qquad\mathsf{y}_0=L\Big(\varphi_M+\sum_{i<M}R_i\varphi_i/m_{\theta}\Big).
```

Of round 6's challenge, $`\mathsf{y}_0`$ reads only $\theta$ and $\xi$. We set $`\Omega^{*}`$ and $`\mathsf{y}_0`$ to 0 if there is no $\varphi$, and $`\mathsf{y}_0`$ to 0 if Derive fails in a cell that it reads. Neither test reads $\mathsf{a}$. ∎

Two things could now go wrong. The earlier challenges are in superposition, so $`\Omega^{*}`$ is no longer a fixed string. And the symbol has only 16 bits, whereas Section S4 asks for a field of size at least $2^{10}\sqrt{\mathsf{x}}$, which is $2^{68}$ at $\mathsf{x}=2^{116}$. The next lemma deals with both. In it, $\mathbb{F}$ is the field of the symbol, and $\varkappa=|\mathbb{F}|-1$.

**Lemma S14.3 (the read at a later round).** Theorems Q and S4.6 and Corollary Q′ hold under (SY°), with two changes. Round $i^{\circ}$, which may depend on the type, replaces round 1 wherever the read meets it, that is, in $[i=1]$, $\tau_1$, $S_1$, $`\Phi_{\lambda,1}`$ and $`\mathrm{Bad}_1`$. And in the condition of Section S4, $4/|\mathbb{F}|$ replaces $\sqrt{\mathsf{x}}/|\mathbb{F}|$.

*Proof.* Build the $\iota$ and Test of Lemma 8 on the image of each $`\Pi_{\mathsf{s},\mu}`$ of round $i^{\circ}$, with $(\mathsf{s},\mu)$ as controls, and let $`E_{\lambda}`$ be the sum. It is still 0 on $\Theta$, because Val depends only on the label.

Within one such block, $`\Omega^{*}`$ is a function of the challenge cells of lower rounds. Let the projector $\mathsf{V}$ say that it is valid, and let $\mathrm{Tru}\preceq\mathsf{V}$ say that the symbol's equation holds as well. In place of the fixed phases of Lemma 8, put

```math
\iota_{*}=\varkappa^{-1/2}\sum_{\upsilon\ne 0}\mathrm{ph}\big(\upsilon(\langle\mathsf{a},\Omega^{*}\rangle+\mathsf{y}_0)\big)\,\mathsf{V}\otimes|\upsilon\rangle.
```

Only the analysis uses this operator, so it is never computed. Being a function of challenge cells, it commutes with the steps of the run and with the flags. It maps the image of $\bar{P}$ into the sum of the images of the $`Y_{\Omega}`$ for valid $\Omega$, and

```math
\iota^{*}\iota_{*}=\Pi_{\mathsf{s},\mu}\big(\mathrm{Tru}-(\mathsf{V}-\mathrm{Tru})/\varkappa\big).
```

So the proof of Lemma 8 runs with $\mathsf{V}\xi$ and $`\iota_{*}`$. The vector $(1-\mathsf{V})\chi$ joins the part outside Tru, and $\zeta'$ keeps its form.

In Lemma S4.1, let $\iota_0$ carry $(\mathsf{s},\mu)$. Now $\mathrm{Tru}=\mathsf{V}(\varkappa\mathrm{Tru}'+1)/|\mathbb{F}|$. That proof bounds the contribution of the last summand through $\lVert\xi\rVert$, which costs the factor $\sqrt{\mathsf{x}}$. We use $S\xi=\chi-\psi$ instead:

```math
|\langle\chi|\mathsf{V}S\xi\rangle|=|\langle\mathsf{V}\chi|\chi-\psi\rangle|\le\lVert\chi\rVert^2+\lVert\chi\rVert\lVert\psi\rVert.
```

We have $\lVert\psi\rVert^2\le\langle H\rangle$, and there is nothing to prove unless $\langle H\rangle\le\lVert\Xi\rVert^2$. So the right side is at most $2\lVert\Xi\rVert^2$. The lemma's last step doubles this, which gives $4/|\mathbb{F}|$. Lemmas 7 and 9 use nothing more about the round. ∎

*Sketch for the other options.* The same changes serve the clock (Section S1 and Theorem S4.7, where $`\mathsf{x}_1`$ moves too), and the options "hits" and "memory" of Section S4. For the clock, $`\iota_{*}`$ also commutes with $\mathcal{J}$, so Lemma S1.4 runs as Lemma 8 did. In Theorem S4.7, $\psi$ carries $(\mathsf{s},\mu)$ and the term $3.5/\varkappa$ stays; for 16-bit symbols, $7/\varkappa$ is $`0.11\mathsf{e}_0`$. For hits, Peek measures the block. For memory, split $`\iota_{*}`$ by the values of the lower cells, in the order of their links. Each term sets fewer than $r$ more cells, so we raise the caps on $`Y_{\Omega}`$ and on the kept space by $r$.

The move has a small price, because round 6's error is close to $\hat{\varepsilon}$. In Section 4 it doubles $\gamma_6$, which weighs six entry games. On the flat energy with $\mathsf{l}=\frac{1}{2}$, [we compute](../../code/quantum-proofs/quantum-ledger-reductions-set/readings/parameters.py) that $\bar{\varepsilon}$ grows by 0.1 bit at $\mathsf{x}=2^{116}$ and by 0.4 bit at $2^{112}$. The small field costs almost nothing: it enters Theorem Q and Corollary Q′ only through $\zeta'=0.03+2/(\varkappa-1)$, which narrows the margin $\zeta_0$ by a further $2^{-15}$.

**Corollary S14.4 (the ledger on seven rounds).** Theorems A1, A2 and A, and Restore, hold for types that use this proof, with $r=7$. Theorem S14.1 replaces Theorem L, and Theorem Q is read through Lemmas S14.2 and S14.3. The layout above replaces that of Section S7, and the block proof's constraints take the changes above.

*Proof.* Theorems C and D use only (CK), and Theorem Q also uses (SY°). Lemmas 13 to 17 concern only the constraints. ∎

Types with six and seven rounds may share a chain, since (SY) is (SY°) at $i^{\circ}=1$. We then take the least $\varkappa$, and the worst errors and truncations over all types ever admitted, and charge the read's terms in both rounds 1 and 6.

Several options carry over too. Queries in layers (our Section S2) do, because their frames fix functions of challenge cells. Lemma S15.1 and Section S19 read no symbol, and Theorem S10.1 sees its upper types only through Theorem A2. Whether Sections S5, S11 and S12 carry over is open.

*Sketch for privacy.* Theorems B, B1 and B2 use only the theorems above, (Z1), completeness, the tape's blocks, the length of the challenges and the numbers $r,\ell,b_1,|d_1|$, so they carry over. So does B2(c) for a key that is read, because listed records agree with their cells and $`\iota_{*}`$ is a function of cells.

### The parameters

For two inputs and $K\le 576$, set W takes $\mu=8$, $k=13{,}312$ and $t'=16$. It opens $t=62$ columns, one from each stratum of 1,024, so $\ell=63{,}488$ and $\bar{\ell}=11$. The multipliers have degree $\mathsf{m}=1{,}679$, and $A=18{,}366$. The monomials are in three variables, with exponents below 16, 16 and 8, so $\mathsf{d}=37$ and they serve $M\le 2^{11}$ polynomials. The sumcheck's domains have 64, 32 and at most 128 points. The grinding takes as many tries in all as the base set's. [A script](../../code/quantum-proofs/quantum-ledger-reductions-set/readings/parameters.py) computes the errors, which we round down, and the counts below.

| Round $i$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| $-\log_2\varepsilon_i$ | 119.4 | 125 | 119.7 | 120.7 | 118.6 | 113.1 | 110.9 |
| Grinding bits $b_i$ | 18 | 18 | 18 | 18 | 18 | 18 | 20 |

The last round gives $\hat{\varepsilon}=2^{-130.9}$. Its 62 openings are worth 110.9 bits, where they would give 44.9 at half the distance and under 70 at the Johnson radius. Round 2 falls to 124 bits with the further challenges for ML-DSA in Section S15.

Larger types need more monomials, since the bound $\varepsilon_1$ fails if two coincide. Four variables with exponents below 8, 8, 8 and 16 serve $2^{13}$ polynomials, and five with exponents below 8 serve $2^{15}$, both with $\mathsf{d}\le 36$. This covers the largest type, with $n=16$ and $K=1{,}022$, which has 270 blocks of rows and $M=17{,}302$. There round 5 has 115.6 bits. At the choice of Section S13, this leaves $\hat{\varepsilon}$ and $\bar{\varepsilon}$ as they are, and raises the weights of the entry games by less than 0.1 bit.

The first error is sensitive, so $\ell$, $\mathsf{m}$, $\mathsf{d}$ and $A$ must be chosen together. One column in $A$ is worth 3.3 bits of it, and raising $\mathsf{d}$ to 38 would cost 63 bits. The size is much less sensitive. [A search over other shapes](../../code/quantum-proofs/quantum-ledger-reductions-set/readings/shape_search.py) with about the same errors gets from 366 kB to 358 kB with a Lagrange basis, and to 350 kB at best.

The multipliers take 27 kB of oracle output, and evaluating them costs Check $tM(\mathsf{m}+1)$ products, or $1.4\cdot 10^8$ at $K=256$. Validators need far less, since the block proof asks only for a sum of these values, weighted by one challenge for each bit of their index. The prototype aligns the pairs (point, $i$) with that index, takes the exponents from its bits, and has a basis of $\mathbb{K}$ with $`\zeta_{16c+u}=\zeta_{16c}\zeta_u`$. For each $j$ the sum then splits into a factor for the points and one for each of the 11 bits of $i$, so it takes about $(t+30)(\mathsf{m}+1)=1.5\cdot 10^5$ products.

By schoolbook interpolation on $k+2\mathsf{m}$ points and $\mathsf{m}$ steps of Euclid's algorithm for each polynomial, the decoder takes under $2^{40}$ products, or $2^{42.5}$ for the largest type. That is counted in $T'$, and for Theorem C in $T$.

## S15. The key on the flat energy, and long signature keys

Theorem A2 uses the slow rewinding of Section 4, and every proof body encrypts the whole of the account's signature key, the verification key $vk$. Can we use the faster flat energy instead? And can we sign with a scheme such as ML-DSA, whose keys are long and whose signer may fail? We take these questions in turn, and then sharpen two terms of the bound. Letters are those of the main page and of Section S4, in [the supplement on options](quantum-ledger-reductions-options.md).

### The search and the read

The run names at most $N_0$ transactions, and we want to bound the probability $`p_{\Theta}`$ that an accepted one has its label in the set $\Theta$ of false labels. The number $\Psi'=1.002\Psi$ measures the attacker's luck in wallet proofs, and $`\Psi'_X`$ is its part on a set $X$ of labels. As before, $\mathsf{l}^{+}=1+\mathsf{e}/\mathsf{l}$.

Section S4 sets two facts against each other. If false labels are accepted more often than luck explains, then a share of the state has low energy (Lemma S4.2). But by that section's inequality (†), any state that we can prepare has a mean energy near 1 or above, unless the hash terms are large compared with its weight, that is, its squared norm.

We first tidy (†). It comes from Lemma S4.4, on one epoch of Fill, which assumes that the energy and Fill's penalty together are at most the weight $\mathsf{W}$. We do not know in which epoch that assumption fails, so Section S4 needs a program for each. It turns out to be unnecessary when the epoch's precision $\mathsf{h}$ is fine enough.

**Lemma S15.1 (an epoch on any input).** If $\ell\mathsf{h}\le 1$, Lemma S4.4 needs no bound on $`y'=\mathbf{E}\langle H+\mathrm{Pen}_{\mathsf{u}}\rangle`$.

*Proof.* By Lemma S4.3, $`\mathbf{E}[1_{\mathrm{stop}}+1_{\mathrm{ret}}\langle H'\rangle]`$ is at most both $y'$ and $\mathsf{W}$, up to an error of $(2\mathsf{h}+2^{-40})\mathsf{W}$. Lemma S4.4 has $`\mathsf{h}\le\mathsf{u}/1000<10^{-3}`$, so the histories that return have energy at most $1.003\mathsf{W}$, whatever the input. We may also bound this mean by the mixture $(1-v)y'+v\mathsf{W}$, for $v=\ell\mathsf{h}/1.788$. The residual in the proof of Lemma S4.4 adds $v(\mathsf{W}+y')$. The terms in $vy'$ cancel, and that proof's constant 2.24 stands. ∎

Fill has $`\ell\mathsf{h}=\zeta/(2.25\bar{J})<1`$. So its gap in (†) is that of a single program, which draws an epoch and a link of the Merkle path at random.

Now take the searched variant, in which the search raises a *flag* on labels for which it finds no valid key. Theorem S4.6 runs Cut inside every step of its amplitude amplification, Amp, because there Cut is what removes the true transactions. Here the flag does that. So we amplify the flag alone, and run Cut just once, afterward. Unless luck explains the flagged transactions, Cut keeps a constant share of them, and that is enough.

**Theorem K1 (Theorem D on the flat energy).** Assume the hypotheses of Theorem D: (CK) holds, a unitary of time $t_K$, controlled by the label and acting only on fresh registers, surely raises a flag on $\Theta$, and on the set $\Theta^{+}$ of labels where it can raise it, the label and any witness give a collision of $h$ with probability at least 1/4 in time $t_K$. Take the conditions of Theorem S4.6, including $`\bar{J}<2^{29}`$, but with no read: no $Y_0$, no terms $[i=1]$ and no bound on $|\mathbb{F}|$. Let $y\ge N_0$ and $`\mathsf{m},\mathsf{b},C,\mathsf{W}_0`$ be as in Theorem Q, and put $`\mathrm{Hash}=1.63\bar{J}\bar{\ell}\,\mathrm{Clp}(h)+4\,\mathrm{Col}(h)`$. Then

```math
p_{\Theta}\le\frac{\mathbf{E}\Psi'_{\Theta^{+}}}{\mathsf{e}}+p_h,\qquad p_h=\frac{\mathsf{l}^{+}(\mathrm{Hash}+\delta)}{(1-\delta)\zeta_0\mathsf{W}_0}.
```

If $h$ has no key, no mean is taken over drawn functions, and $`p_h<1`$, then also

```math
p_{\Theta}\le\frac{\Psi'_{\Theta^{+}}}{\mathsf{e}(1-p_h)}+\frac{N_0p_h}{y}.
```

*Proof.* Fix the key of $h$, if it has one. As in Theorem D, the flag leaves a vector $`v_{\lambda}`$ beside each label $\lambda$, of norm at most 1 and exactly 1 on $\Theta$. Let $\varsigma$ be the flagged weight, and put $y_1=N_0\varsigma$ and $`y_2=\Psi'_{\Theta^{+}}/\mathsf{e}`$. Then $y_1$ is at least $`N_{\Theta}`$, the expected number of accepted false labels.

Try Amp on the flag $C$ times. It succeeds with weight $`\mathsf{W}\ge\mathsf{W}_0\min(1,y\varsigma)`$. Measure $\lambda$, which lies in $\Theta^{+}$, and map the state into the flat energy's space by $\mathsf{j}$. Run one Cut, measure it, and keep the part that it accepts.

The proof of Lemma S4.2 applies to the vector $`\bigoplus\mathsf{j}\Pi_{\lambda}M_Z\varphi\otimes v_{\lambda}`$, of weight $y_1$, because $`\lVert v_{\lambda}\rVert\le 1`$. It shows that a share of at least $(1-y_2/y_1)/\mathsf{l}^{+}$ has energy up to $`\mathsf{e}_1`$. So we keep a weight

```math
\mathsf{W}'\ge(1-\delta)\,\mathsf{W}\,(1-y_2/y_1)_{+}/\mathsf{l}^{+},
```

of which at most $\delta$ has energy above $`\mathsf{e}_2`$. In Lemma S4.1, let Co say that a Merkle path differs from the table's or that a witness is decoded. Either gives a collision with probability at least 1/4. Dephase and (†) now give $\zeta_0\mathbf{E}\mathsf{W}'\le\mathrm{Hash}+\delta$.

Hence $`\min(1,y\varsigma)(1-y_2/y_1)_{+}`$ has mean at most $p_h$. It is at least $\min(1,y_1)-y_2$, which gives the first bound. For the second, we may assume that $y_1>y_2$. The same quantity then equals either $1-y_2/y_1$ or $y(y_1-y_2)/N_0$, and we solve for $y_1$. ∎

We estimate the time up to the end of Fill at $T_2=2C\mathsf{m}t_K+(9\mathsf{n}/16+2)T_c$, plus Fill's own time from Section S4. Here $T_c\le 2T$ is the time of one turn, and $t_K$ also covers the run and the label, as in Theorem D. Find adds $T'$ for the decoder, and then $t_K$.

The read variant needs no new argument, since the key can play the part of the word $\Omega$. Recall from Section 6 that a label is *sound* if its statement and circuit agree with its history, and that $\Theta$ consists of the sound labels with no valid key.

**Theorem K2 (reading the key).** Let the constraints of all types imply the clauses that *valid* tests. Lay $ke$ out as in the remark of Section 6 in each type with six rounds, and in 16 polynomials as in Section S14 in each type with seven. Let Val say "the label is unsound, or $\Omega$ is a valid key", where *sound* is a bit computed with $Z$, and let $T$ cover Val. Then Theorem S4.6 bounds $`p_{\Theta}`$ with no search, with $\Gamma=1$, $\delta_W=0$, $\Theta^{+}=\Theta$, and $\mathrm{Col}(h)$ in place of $`\mathrm{Col}(h_{\omega})`$.

*Proof.* The set $\Theta$ is exactly the labels with no valid word. Lemma 6 gives the read for six rounds, and Lemmas S14.2 and S14.3 for seven. Lemma 16(a) gives the hypothesis (W), that a witness whose word is not valid yields a collision. Its two calls give one node of the note tree or of an epoch tree, and these nodes are whole 64-byte outputs of $h$. ∎

### Long signature keys

Why encrypt the verification key at all? A note commits to it only through $kd$, the digest of the key $vk$ and the upgrade word $uw$ (a field reserved for a later change of signature scheme). Counting value never looks below $kd$. Only theft and freezing need to know that a signature verifies, and each concerns a single transaction, which the run can name. Our rewinding yields one witness, and here one is enough.

So let $sw$ hold $kd$, tied to the output of the call that computes it, in place of $vk$, $uw$ and the key $k$ that encrypts the signature $\sigma$. This saves 64 bytes even when $vk$ has only 32. The change is made in all types, and is never a wallet's choice. Whoever finds $ke$ now learns $kd$, and so the account, as well as $\sigma$, but not $vk$. The test *valid* takes $kd$ as given, and drops Ver and clause 5, the encryption of $\sigma$. A valid key therefore gives only a *partial witness*.

For Thf or Frz, the run writes one charge, as in Section 5 but on the flat ledger's notes. It names an input of a transaction, the opening $o$ of the victim's note, and the victim's $vk^{\circ}$ and $uw^{\circ}$. The test Ref says that the charge refutes the transaction. It keeps its first conditions, that the label is sound (a bit computed with $Z$) and that the input's port is $y_f(o)$, the value behind a nullifier of $o$. Of its four rules it keeps only (r4): the note belongs to $vk^{\circ}$ and $uw^{\circ}$, yet the signature $`\sigma^{*}`$ that $o$ decrypts from the ports does not verify.

Let $`p'_h`$ be the $p_h$ of Theorem S4.6 for the transactions that pass both Sel and this Ref. It has Val false, $N_0=1$, $y\ge\max(4,\mathsf{l}^{+})$ and the same $\mathsf{x},\mathsf{l},\mathsf{e}$, and $T$ covers Ver and $h^{\mathsf{vk}}$. Its programs are a second Fill and a Find aimed at $`h_{\omega}`$, and neither runs a search.

**Theorem K3 (safety with the key, on the flat energy).** Assume the hypotheses of Theorem A2 or of Corollary S14.4, including those on upgrades, Tie and freezing in Section S13. Let $\varepsilon_K$ be the bound of Theorem K1 for the flag of Section 6, or that of Theorem K2 if all types have its layout, with $N_0=N$, $\Gamma=1$ and all of $\Psi'$.

- (a) Sup, Dbl or Dev has probability at most $`\kappa+\mathrm{Col}_{254}+\varepsilon_K+\mathrm{Lev}`$, with either form of $sw$.
- (b) For any of the six events, add the $\varepsilon_u$ of Theorem A1, whose last term the claim on Stop below lowers if the game makes one more try. With long keys, also add $`p'_h/(1-\delta)`$, where $\delta$ bounds the errors of both Cuts.

With long keys, (a) needs less than correct circuits. The constraints must imply clause 1 (from one $kd$, the word in $sw$), clauses 2, 3 and 6, and the computation of the plan's digest $B$. For Theorem K2, they must also make the word at $`I^{*}`$ the $ke$ of clause 6. The constraints of the signature check may mean anything. They need only have the form of Section 6 of [the flat ledger's theorems](../systems/flat-ledger-theorems.md), at addresses of their own, and the block proof's constraints must still imply check (3) on their symbols.

*Proof.* The proof of Theorem A2 accepts any bound on $`p_{\Theta}`$, which settles short keys. For long keys, Lemma 16(a) and (c) stand, and the proof of (b) gives a partial witness, with its paths and absence proofs. We need a new Lemma 17: with partial witnesses, each event gives one of that lemma's cases Short, X1 and X2, or a charge with Ref.

An opening of a note stops at $kd$. So steps (i) to (iv) in the proof of Theorem A, and its arguments for Sup, Dbl, Dev and Lost, use none of $vk,uw,k,\sigma$. At the input that Thf or Frz tests, the port is $y_f(o)$, unless there is a collision in the clear, (Sc). If $`\sigma^{*}`$ verifies, then either it is a forgery or the message $m$ is in the account's log, and that proof goes on by (ii) and (iv). If it does not verify, the charge has Ref.

Next we check (W) for a charged label. A whole witness computes the port $y_i^d$ by a call with the tag nf or dm. Descend from $y_f(o)$ through the calls nf, cm, ow, pk, ak, kd and vk, all of which but cm keep their 64 bytes. Unless we meet a collision of $`h_{\omega}`$, the witness has the $kx$ and $bl$ of $o$, and the key $vk^{\circ}$. Then $`k=k^{*}`$ and $`\sigma=\sigma^{*}`$, which contradicts clause 4, the signature check.

Finally, we must avoid paying for luck twice. A charged label in $\Theta^{+}$ either lies in $\Theta$ or has two keys, for which Lev pays. Theorems K1 and K2 use $\Psi$ only on $\Theta^{+}$, so Corollary Q′, in the form that Section S4 gives it, can charge the remaining labels to the remaining part of $\Psi$. Its proof holds for any set of labels in place of those outside $\Theta$. ∎

Accounts that sign by a quorum get the bounds on Sup and Dbl in this way. The other events would need new definitions of Approve and its log (Section S6 of [the flat ledger's supplement](../systems/flat-ledger-theorems-details.md)).

### Signers that may refuse

So far we have assumed that Ver accepts every output of Sign, as it does for SLH-DSA. A signer that uses rejection sampling may run out of tries, however, and our reduction needs a strict bound on its time. We handle this by counting a request as approved before the signer runs. The rules below serve both the key and pins. They change the device and the host, the computer that drives it.

- The ledger's identifier $pid$ fixes all bounds on the loops of Gen and Sign, and a number $j_S\ge 1$. For a standard scheme, the bounds must be ones that its specification allows. The time $T$ counts $t_S$ steps per call.
- If Gen overruns, it gives a fixed $vk$ and no secret key.
- The game logs a request once it passes the tests of Approve, and only then runs Sign. Devices and hosts answer $\bot$ if a loop overran or Ver refuses the output.
- "Approved", and "signed" in the event Forge, now mean logged. So a forgery on a refused $m$ is not a theft from the account that logged it, and Dev still holds that transaction to its plan. Accounts whose Gen overran share $kd$, and for another of them it counts as Forge.
- If a payment has no real input, the host ignores the device's $\sigma$ and tries $j_S$ throwaway keys. It draws them from $G(hk,\cdot,\theta,m,\text{try})$, under a role of their own, rather than from $ck_0$.

The *bounded scheme* is Gen, Sign and Ver under these rules: its signer answers $\bot$ if there is no secret key, if a loop overruns, or if Ver refuses the output. Now euf is the success of a chosen-message forger against this scheme. This is the game in Definitions 7 and 8 of [Devevey et al.](https://eprint.iacr.org/2023/245), with their oracle unused. Following Section 2.2 of [Kosuge and Xagawa](https://eprint.iacr.org/2025/904), let $`\mathsf{cor}_S`$ be the largest probability of $\bot$ on a fixed message, over the randomness of Gen, since Sign is deterministic.

An attacker may also look for a message that an honest device refuses. Let $\mathsf{tuf}$ be the success of a quantum program of time $T$ in the following game. It is given $vk$ from Gen, asks the bounded signer classically for signatures on distinct messages, and wins if an answer is $\bot$. Definition 12 of Devevey et al. has such a game for the case that only Sign's loop can fail, where an attacker wins by making Sign run too long.

**Theorem K4 (signers that may refuse).** Under these rules, drop "Ver accepts Sign" from the hypotheses of Theorems A1, A2 and K3.

- (a) Their bounds on Sup, Dbl and Dev stand. So do their bounds on Thf and Lost, and on Frz for an answered request ($\sigma\ne\bot$) with a real input.
- (b) For Frz with no real input, add $`(2T+1)^2\mathsf{cor}_S^{j_S}`$.
- (c) For Frz on an unanswered request with a real input, add $U(\sqrt{\mathsf{tuf}}+T2^{-127})^2$. With this term in the bound on Frz, Restore holds as stated.

*Proof.* Only the argument for Frz used the dropped hypothesis. The forger keeps a table of all answers, including $\bot$, so it simulates the devices exactly, and unless Forge holds, $m$ is logged. With no real input, $m$ does not depend on the throwaway keys. So all $j_S$ keys under one $(hk,\theta,m)$ fail with probability at most $`\mathsf{cor}_S^{j_S}`$, and we apply the step *Search* in the proof of Theorem A1 to these groups of oracle answers.

In (c), the account is never revealed, and its device answered $\bot$ to a logged request. We bound this event as the step *Forge* of that proof bounds a forgery. Take one account, stop the run if its seed is revealed, and pass from $G$ to $\hat{G}$, which moves the square root of the probability by at most $T2^{-127}$. Under $\hat{G}$, the randomness of Gen is uniform and is read by nothing else, and Sign is deterministic. So a program can take $vk$ from the game for tuf, forward each new $m$ once and do the run once, and it wins whenever this account's device answers $\bot$. Sum over the accounts. Restore says only that a certain request is logged and may be named for Frz, and neither depends on the answer. ∎

*Sketch for privacy.* If no blinding value $bl$ is disclosed, Theorems B, B1 and B2 hold with $`(U+C_k)\mathsf{cor}_S`$ added to the probability that their game halts, where $C_k$ bounds the number of plans on every run. Proposition P5 (fewer keys) of [the page on privacy](quantum-ledger-privacy.md) pays this twice. Only hop (1) of Theorem B uses the dropped hypothesis. Let the games sign $m$ at the move Plan, and halt at the first $\bot$ or on naming an account whose Gen overran. This test reads no key of hops (2) to (5).

Run the last game on past both of these halts, until a Release or Job passes its tests and needs a refused $\sigma$, and bound the events Blind and Stale there. (Such a move concerns a disclosed deposit, whose change address the leak then shows.) In that game each $m$ is independent of its throwaway key. It is independent of its account's key too, since $ak$ is planted and $k$ is replaced. So a union bound applies.

With a disclosed $bl$, a message may depend on its account's key. The last game draws that key uniformly and, while the account is unrevealed, uses its secret only to sign. So we expect the guess in (c) to bound the halt with a further $`U\,\mathsf{tuf}`$. That tuf is small is a third assumption on the signer, beside euf and $`\mathsf{cor}_S`$.

### ML-DSA (a sketch)

Section S6 of [the flat ledger's supplement](../systems/flat-ledger-theorems-details.md) gives constraints for ML-DSA-87, with an expanded key $E$ in place of $vk$ and a bounded verifier Ver′. They have three new kinds of equation: links of the NTT, chains along the rows for bytes and weights, and further ties. Does the wallet proof still batch them soundly?

Theorems L and S14.1 allow equations on any bits of the witness, and ask only that their weights $`\lambda_{\iota}`$ be distinct nonconstant monomials in the challenges. Their term $8/2^{128}$ is the Schwartz–Zippel bound for monomials of degree at most 8. So give each new kind 16 challenges of its own, named by ty, at positions of their own. An equation with a 15-bit address gets the first challenge, times those at the address's 1 bits. For two inputs, [the tables](../../code/systems/flat-ledger-theorems-details/mldsa-rows/tables.py) need 14, 11 and 14 bits for the three kinds, and ML-DSA-44 and -65 need no more. The degree is now at most 16, so the error of round 2 doubles, and the challenges that a validator derives grow by 768 bytes. (Z1), the read and the form of the block proof's argument are unchanged.

The bounds then hold for any circuits whose constraints imply the clauses listed after Theorem K3 and that meet three further conditions. Their tables pass the mechanical check (degree 4, one equation per address, and none on the masks or on $`I^{*}`$). The block proof has constraints of depth 3 for the new symbols and public columns $c(r)$, all its constraints hold exactly when Check and Tie pass, and $\epsilon$ is computed for its levels. And for Thf, Frz, Restore and privacy, that supplement's Assumption (tables) holds, for the ties of its Lemma S6.2 and of the root of $E$, and the constraints can be met exactly when the relation holds, with clause 6 and Ver′. The script above makes the mechanical check on its own tables.

Thf, Frz, Restore and privacy would then rest on the games above, for the set of ML-DSA that $pid$ binds, under the standard's Verify with loops no shorter than ours. Devices and hosts answer $\bot$ when Ver′ refuses the output, so $`\mathsf{cor}_S`$ and tuf count those refusals. [Devevey et al.](https://eprint.iacr.org/2023/245) and [Barbosa et al.](https://eprint.iacr.org/2023/246) analyze such signatures with the hash as a random oracle. Our circuit computes that hash, so we leave these terms as symbols.

### Other options, and privacy

Queries in layers carry over because the proofs use frames only through Lemmas 3 and 4, and as homomorphisms that fix functions of challenge cells.

*Sketch for Section S10.* That section treats a chain whose types have clause 6 only from a fixed height on. The proof of Theorem S10.1 fixes the outcome of the attacker's first, classical stage, and treats it like a key of $h$. For the later types it can use any keyed bound on $`p_{\Theta}`$ that asks only that, given this outcome, the start can be prepared and tested and the run makes at most $q$ queries. So it takes K1 or K2, and partial witnesses serve its events.

*Sketch for privacy.* On six rounds or seven, the $`p_{\Theta}`$ of Theorem B2(c) may be bounded by K1, with $N_0=2$ and $y=4$, or by K2, with $y\ge\max(4,2\mathsf{l}^{+})$. Its finders at time $2t_K$ stay. This is because Lemmas S4.1 to S4.5, like Theorem Q, see the run only through frames and Sel, and because the ties avoid the masks and so keep (Z1).

With long keys, $kd$ lies behind a uniform pad if the plan is undisclosed, and otherwise the simulator computes it. Theorem B's bound on stray chains looks below $kd$ just once, in the argument for theft of a disclosed nullifier under a disclosed $bl$. There either $`\sigma^{*}`$ verifies, or the disclosed $o,vk,uw$ make a charge with Ref. So if a $bl$ is disclosed, we add the whole bound of Theorem S4.6 for one charge at the offending transaction, with the parameters of $`p'_h`$.

### Stop: one more try

The last term of $\varepsilon_u$ in Theorem A1 pays for Stop, the event that honest proving fails. Most of it comes from dummy inputs. The game tries $N_F+1$ seeds $s$ for each, to find nullifiers that avoid the $N_F$ published ones, and a single coincidence can defeat it. With one more try, it takes two.

**Claim.** With the key or with pins, let the game try $N_F+2$ seeds for each dummy input, where $N_F\le 2^{60}$. In Stop, replace "a dummy's seed $s$ repeats" by "all tries for one input are refused". Then $T^22^{-251}$ may replace $T^2N_F^22^{-245}$.

*Proof.* Set aside the collisions already paid for, which are Clear with pins, and (Sc) and X1 with the key. Then a refused seed either uses up a published nullifier, or repeats an earlier one of the $j=16(N_F+2)$ seeds under $(hk,\theta,m)$. So two seeds must be repeats. Given the seeds before it, the $i$-th is a repeat with probability at most $(i-1)p_0$, so two repeats have probability at most $(j^2p_0/2)^2/2\le p_0$. Derive and the block prover as specified each add $p_0$, and running out of nonces adds $0.01p_0$. The step *Search* multiplies these by $(2T+1)^2$, and $3.01(2T+1)^2\le 32T^2$. ∎

### Names in layers, with the searched key

The reading Rd recovers a transaction's history $Z$ by looking up *names*, the oracle's digests, in the compressed oracle's database. The term $\varepsilon_Z$ pays for how far the attacker's queries disturb the result. For queries in layers, Lemma S2.2(b) charges for each of the $\mathsf{L}$ lookups, and a long history has a great many. But we care only about readings that succeed entirely. Along such a reading, each query can affect only one lookup, since the lookups ask different places. So we make the reading give up at the first fault, and the factor $\mathsf{L}$ disappears. This changes only the analysis.

Let a lookup also report whether it has a second answer, within the time $T'$. Let Rd give $\bot$ at the first lookup that does not have exactly one answer, well formed for the answers before it, and let $Z$ list the calls found. Let Cons also ask that there be no second answer; Lemmas 2 and S2.2(a) pay for this, since they bound every repeat. The Rd of Section 6 is then still a 1-reading that satisfies Lemma 5. The set $\Theta$ and the bad sets are those of the old, shorter $Z$, and only $Z\ne\bot$ has sites. The reading of block proofs, and its $`\varepsilon'_Z`$, are unchanged.

**Claim.** For a layer $O'$ of $k$ name queries, with $kp_0\le 2^{-16}$,

```math
\sum_{Z\ne\bot}\lVert[M_Z,O']v\rVert^2\le 33kp_0\lVert v\rVert^2.
```

So $66\Sigma^2$ may replace $80\mathsf{L}\Sigma^2$ in the $\varepsilon_Z$ of Lemma S2.2(b), and $132\mathsf{k}p_0$ may replace $\bar{p}$ in Section S1.

*Proof.* The letters $U,k',\mathsf{n}$ are local. Fix the layer's addresses and all cells that it does not ask. The commutator has two parts, $(1-M_Z)O'M_Z$ and $M_ZO'(1-M_Z)$, with orthogonal ranges. The projector $M_Z$ is a product over cells of $[=y]$, $[\ne y]$ or 1. So by Lemma 1(i) the first part has squared norm at most $8kp_0$, and it remains to bound the second by $25kp_0$ in all.

View the reading as a tree. A *node* $\mathsf{n}$ is a prefix of answers, with projector $`\mathrm{Pre}_{\mathsf{n}}`$, and the layer has $k'$ addresses at the place of its next lookup. Let $`U_{\mathsf{c}}`$ say that the call $\mathsf{c}$ is that lookup's one answer, and let $U$ sum these over well-formed $\mathsf{c}$. Another reading leaves the path to $Z$ either by failing or by taking another answer, so

```math
1-M_Z=\sum\mathrm{Pre}_{\mathsf{n}}(1-U)+\sum\mathrm{Pre}_{\mathsf{n}}(U-U_{\mathsf{c}}),
```

where the sums run along that path. The places differ, so $\sum k'\le k$ along any path, and $`\sum k'\mathrm{Pre}_{\mathsf{n}}\preceq k`$ over the whole tree. We use Cauchy–Schwarz with the weights $k'$, noting that terms with $k'=0$ vanish, and that $`\sum M_Z\preceq U_{\mathsf{c}}`$ over the $Z$ that pass through $(\mathsf{n},\mathsf{c})$.

In the first sum, the $`\mathrm{Pre}_{\mathsf{n}}(1-U)`$ are orthogonal. The layer can move a vector $w=Uw$ out of $U$ in three ways.

- It removes the answer, or adds a second to one that lies outside the layer. This has squared norm at most $8k'p_0$.
- It leaves two answers $i,j$ in the layer. Each pair has amplitude at most $`\sqrt{8p_0}\,(\lVert U_iw\rVert+\lVert U_jw\rVert)+8p_0\lVert w\rVert`$, which gives $(4\sqrt{k'p_0}+5.7k'p_0)^2$ in all.
- It leaves one answer that is ill formed. Two cells must move, and summing over rows gives $(8k'p_0)^2$.

So $\lVert(1-U)O'U\rVert^2\le 24.2k'p_0$. In the second sum two cells must move as well, so $`\lVert\sum U_{\mathsf{c}}O'(U-U_{\mathsf{c}})\rVert\le 8k'p_0`$, which gives $64k^2p_0^2$ in all. Finally, $`(\sqrt{24.2}+2^{-5})^2<25`$. ∎

This sharpens the last claim of Section S12, for a reading with no block proofs in it. Giving up matters. In [small cases](../../code/quantum-proofs/quantum-ledger-reductions-set/toys/all_or_nothing.py) we compute constants up to 14 in place of 33, but 36 for a reading that goes on past a missing answer.

## S16. The block proof at the Johnson radius

The flat ledger's block proof tests its commitments up to half the code's distance. A cheating prover may then fit more than half of the columns, so an opening is worth less than one bit, however long the code. At the Johnson radius, an opening of a code with length $\ell$ and dimension $k$ is worth about $\frac{1}{2}\log_2(\ell/k)$ bits. For a full block, that is 1.8 bits on the first commitment and over 5 on the last.

There are two prices. Many more challenges may be bad, up to about $2^{111}$ by the bound that we use, so we draw them from $\mathrm{GF}(2^{256})$. And a commitment may now be close to a whole list of tables, which is why we also call this the block proof *on lists*. The reader never has to decode that list. The proof's last message shows which columns to trust, and interpolating on them shows the same for the commitment before.

### The protocol

We keep the letters of Section S2 of [the flat ledger's supplement](../systems/flat-ledger-theorems-details.md), writing $|F|$ for its $q$. The names *Steps*, *Folds* and *Log* refer to parts of the proof of its Theorem S2.2.

In that proof, step 0 commits to a *table* $\varphi$ of $2^R$ polynomials of degree below $k$, by the oracle $U$ of their values on $\ell$ points of $B=\mathrm{GF}(2^{32})$. Steps 1 to 6 are sumchecks over $F=\mathrm{GF}(2^{128})$, and step 7 turns their result into a linear claim on the table. Step 8 proves this claim in *levels*. At each level, $R$ *folds* combine the polynomials into one, $g$, whose coefficients are the next level's table, and $t$ opened columns test the combination. The last $g$ is sent whole. A plus sign marks the next level's quantities, and $A$ is the number of columns that a table must fit.

Now let $F'$ be a finite field over $B$, and let $\tilde{\varphi}$ be the multilinear extension of a table's coefficients, in $\bar{k}\ge R+\lceil\log_2k\rceil$ variables. Steps 0 to 6 stay, and we make three changes.

- *Values.* A level may single out one table of its list. After its root, the verifier draws $\zeta\in F^{\prime\bar{k}}$, in a round of its own. The prover puts the *value* $\hat{v}=\tilde{\varphi}(\zeta)$ in its next message, before step 1 or before the points of the level below are drawn.
- *Step 7.* Let $`\mathrm{co}_i:F\to F'`$ be the identity if $F\subseteq F'$, and otherwise the four coordinates over $B$. The prover sends the $\Xi_j$, and the verifier tests $v$ and draws $`\varsigma_{li},\varsigma'\in F'`$. The new claim is that the table, under the weights $`\sum\varsigma_{li}\mathrm{co}_i(\Psi^{2^l})+\varsigma'\mathrm{eq}(\zeta,\cdot)`$, sums to $`v=\sum\varsigma_{li}\mathrm{co}_i(\sum e_j\Xi_j^{2^l})+\varsigma'\hat{v}`$. The verifier folds these weights in $F\otimes_BF'$.
- *Step 8.* Challenges, messages, later tables and $g$ lie in $F'$. When the points are drawn, one more independent weight merges the equation $\tilde{\varphi}^{+}(\zeta)=\hat{v}$ into the claim.

The level list fixes $F'$, the bases, the $`\mathrm{co}_i`$, each challenge's field and the levels that send a value. It is hashed at step 0, and is part of the proof's shape. The count $\bar{r}$ of rounds gains one per level. Every round keeps at least four grinding bits, which [our figures for queries in layers](quantum-ledger-reductions-segments.md) assume.

### Bad folds and lists

A fold replaces the two halves $U',U''$ of an oracle by $(1+y)U'+yU''$. As in *Folds*, call $y\in F'$ *bad* if the result fits a tuple of polynomials on a set of at least $A$ columns on which no pair of tuples fits $(U',U'')$. Bounds on the number of such $y$ are known as mutual correlated agreement. A column is *found* if the reading Pf finds it in the oracle's database; other columns read 0 and never fit.

**Lemma S16.1 (counts).** The number of bad $y$ is at most $\mathsf{E}$, in each of these cases. In the first two, $k\ge 2$ and $\bar{m}\ge 3$ is an integer.

- (j) If $A\ge(1+1/2\bar{m})\sqrt{k\ell}$, then $`\mathsf{E}=\mathsf{E}_0=(\bar{m}+\frac{1}{2})^7\ell^{3.5}/(3k^{1.5})`$.
- (j′) If $A\ge(1+1/2\bar{m})\sqrt{(k-1)\ell}$, then $\mathsf{E}=\frac{8}{3}(\bar{m}+\frac{1}{2})^3\ell^2/(k-1)$.
- (c) If $(A/\ell)^3>(k-1)/\ell$ and $`A<\ell`$, then $\mathsf{E}$ is the count at the cube-root radius in Sections S1 and S2 of the flat ledger's supplement.
- (u) If $2A\ge\ell+k$, at half the distance, then $\mathsf{E}=\ell$.

If $A\le\ell$ and $A^2>\ell(k-1)$, then $A\ge k$, and the number of tables that fit $U$ on $A$ columns is at most

```math
L=\Big\lfloor\frac{\ell(A-k+1)}{A^2-\ell(k-1)}\Big\rfloor.
```

If $2A\ge\ell+k$, we put $L=1$ instead.

Count (j) is Theorem 9.2 of [Bordage, Chiesa, Guan and Manzur](https://eprint.iacr.org/2025/2051), and the sharper (j′) is Theorem 5.12 of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056). We only have to check that they apply to our tuples.

*Proof.* The points are distinct, and if $A>\ell$ no $y$ is bad. The set that makes $y$ bad holds only found columns, so there "fits" means agreement with the word whose other columns are 0. In characteristic 2, the fold is the line $u_0+yu_1$, for $u_0=U'$ and $u_1=U'+U''$, and a pair fits $(u_0,u_1)$ on a set exactly when one fits $(U',U'')$ there. Read a tuple as one word over an extension of $F'$. The points lie in $B$, so this keeps fits and bad $y$, and the counts do not depend on the field.

For (j′), we have $`k-1<A\le\ell`$. If $k=\ell$, every word is a codeword and no $y$ is bad. Otherwise, parts 2 and 3 of the theorem in [our short proof of that count](../short-proofs/johnson-correlated-agreement.md) apply, with its $(n,D,m,\ell)$ taken as $(\ell,k-1,\bar{m},1)$. The hypothesis of (j) implies that of (j′) and forces $`k<\ell`$, and the ratio of count (j′) to count (j) is then below $8/3.5^4$.

For (c), apply Lemma 4(ii) of [the coding step of a self-verifying proof](../short-proofs/self-verifying-proof-coding.md) to the interleaved code and the generator $(1+y,y)$. Its $\varrho=(k-1)/\ell$ and $\mathsf{h}=(A/\ell)^3-\varrho$ satisfy $`0<\mathsf{h}<1-\varrho`$. Case (u) is *Folds*. Finally, two tables share fewer than $k$ columns, and Cauchy–Schwarz gives Johnson's bound $L$. ∎

### Extraction

Let $L^{\circ}$ be 1 at a level that sends a value, and $L$ otherwise. It counts the tables among which the prover can still choose.

**Theorem S16.2 (the block proof on lists).** Let each level meet a case of Lemma S16.1. Let $\epsilon$ be the largest value, over all rounds with their grinding bits $\mathsf{g}$, of $2^{-\mathsf{g}}$ times

- $\binom{L}{2}\bar{k}/|F'|$ at a draw of $\zeta$,
- $L^{\circ}d/|F|$ in a round of degree $d$ in steps 1 to 6,
- $L/|F'|$ in step 7, or $L/|F|$ if its challenges lie in $F\subseteq F'$,
- $(\mathsf{E}+2L)/|F'|$ at a fold,
- $(L^{\circ})^{+}\big((A-1)(1/\ell+2^{-64})\big)^t+L^{+}/|F'|$ at a draw of points, where both list sizes are 1 at the last level.

Then (RB) holds, with the reader of Theorem S2.2 of the flat ledger's supplement. So that theorem and Theorem S hold for this block proof, as do Theorems A, A1, A2 and E, under the hypotheses on upgrades, Tie and freezing of Section S13.

*Proof.* At each level, let the list $\mathcal{L}$ hold the tables that fit $U$ on $A$ found columns. At level 0 they lie over $B$, by interpolation. The *candidate* is the first member with $\tilde{\varphi}(\zeta)=\hat{v}$; if no value is sent, all members are candidates. Call $g$ *valid* if its claim holds and it fits the folded $U$ on $A$ found columns.

*Bad sets.* The following challenges are bad. Each set is fixed by the reading $Z$, and has the stated density.

- At $\zeta$: those at which two members have the same value.
- In steps 1 to 6: those of *Steps*, for each candidate that breaks a constraint.
- In step 7: for each member, the zeros of $`\sum\varsigma_{li}\mathrm{co}_i(\sum e_j\delta_j^{2^l})+\varsigma'\delta'`$, unless this form is zero. Here $\delta_j$ and $\delta'$ are the defects of $\Xi_j$ and $\hat{v}$, their claimed values less their true ones. The form is the new claim's defect, because $`\mathrm{co}_i`$ is $B$-linear, and as in *Steps* it is zero only if all the $\delta$ are.
- At a fold: the bad $y$ for $U$ as folded so far, and two roots for each member whose claim is false.
- At the points, we read the members of $\mathcal{L}^{+}$, or the last message, as $g$. If a candidate $g$ fits fewer than $A$ found columns, the tuples of points among them are bad. At other tuples, for each member with a false equation, so are the weights that make the merged claim true.

*Undoing the folds.* Let $g$ fit the folded $U$ on a set $X$ of at least $A$ found columns, and let no fold be bad. One fold back, some pair fits on $X$. Its fold meets the current tuple on $k$ points in each row, and so equals it. Repeating this for all $R$ folds, we find that $g$ is the fold of a $\varphi\in\mathcal{L}$ that fits $U$ on all of $X$.

*Descent.* Take an accepted transcript that opens only found columns and has no bad challenge. Its last $g$ is valid. A valid $g$ is the fold of some $\varphi\in\mathcal{L}$, whose claim holds after the folds, and so held before them. Above level 0, all the merged equations then hold for $\varphi$. So it is a candidate and fits the opened columns of the level below. Hence it fits $A$ of that level's columns, and is a valid $g$ there.

At level 0, all the $\delta$ vanish. So $\varphi$ is a candidate and the claim of step 6 is true for it, which means that it meets all constraints. *Log* uses nothing more, and honest tables pass. ∎

The privacy theorems B, B1 and B2 use only $\kappa$ and the reader, so they carry over too, with their last step a sketch.

**The reader** follows this descent. It takes for $X$ all the found columns that $g$ fits, and fails if there are fewer than $A$. It interpolates on the least $k$ of them, and goes down a level. For W's formats, [we count](../../code/quantum-proofs/quantum-ledger-reductions-set/honest-work/) at most $2^{30.8}$ lookups and $2^{33.8}$ steps for one proof, and $2^{62.3}$ steps for the fullest chain, or $2^{64.5}$ if its lists mix types. Sections S2 and S3 of [the supplement on the clock](quantum-ledger-reductions-segments.md) allow $2^{31}$, $2^{37}$ and $2^{70}$.

**History.** One root may now open to $L$ tables. This matters for pins, where the history digest $zid$ must fix the ports of earlier transactions. Naming the roots would not do. But $zid$ names the state of the last round, and the reader depends only on that state and the cells of $G'$, so Lemma 5 and $\Gamma$ stand. With the key, the history reads no block proof at all.

The last claim of Section S12 holds for these block proofs if a *good* one must have, at every level, $|X|\ge A$ and a fit on all of $X$. Two databases that differ in one cell then have the same $g$ at that cell's level, and sets $X\subseteq X'$. Both of their tables fit on $X$, and so are equal.

### What it saves

The table gives on-chain bytes per payment, at 910 and at 75 payments per block, for each set at its own $\epsilon$. They come from [a model](../../code/quantum-proofs/quantum-ledger-reductions-set/readings/list_table.py) fitted to the base set's proofs, which allows each format the base set's time for encoding and prices that time by the byte. The limit binds hardest on the middle set, whose bodies are the largest, and its figures in Section S13 are for formats that take 2.4 times as long to encode. For W it predicts 865 and 2,684 bytes, against the prototype's 870 and 2,733. W's 2,398 at 75 per block comes from a longer code (Section S21).

| Count; bits in a challenge | Base | Middle | W |
| --- | --- | --- | --- |
| (u); the better of 128 and 160 | 904; 3,871 | 987; 4,607 | 1,056; 4,323 |
| (c); the better of 128 and 160 | 802; 3,050 | 850; 3,570 | 904; 3,078 |
| **(j); 256** | **766; 2,708** | **799; 3,061** | **865; 2,684** |
| (j′); 160 | 741; 2,419 | 771; 2,743 | 841; 2,440 |
| Values and slopes; 128 | 731; 2,322 | 757; 2,570 | 830; 2,339 |

The last row lies outside Theorem S16.2. Its levels send values and slopes, as in Theorem 2 of [our masked aggregation](../recursion/masked-wallet-aggregation.md), which rests on Lemmas 2 and 3 of [the opening tests for folded towers](../short-proofs/folded-tower-openings.md), and its last level uses Theorem 1(b) of [the polynomial-multiplier test](../short-proofs/reed-solomon-polynomial-multipliers.md). Those results are stated for other formats, and their reader must correct errors.

W uses count (j), with no value at level 0 and with step 7 in $F$. Here are its levels for 1,024 payments, each with the least $A$ allowed. The folds need no grinding for their error, and the last column shows how much slack (j′) leaves.

| Level | $R$ | $k$ | $\ell$ | $t$ | Grinding at points | $\bar{m}$ | $\log_2\mathsf{E}$ by (j); (j′) |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 0 | 7 | 1,159,168 | 14,942,208 | 61 | 23 | 32 | 86.8; 44.0 |
| 1 | 3 | 144,896 | 7,077,888 | 40 | 22 | 256 | 108.4; 53.8 |
| 2 | 3 | 18,112 | 3,276,800 | 30 | 22 | 48 | 92.2; 47.4 |
| 3 | 3 | 2,264 | 2,068,480 | 23 | 21 | 256 | 111.1; 56.2 |
| 4 | 3 | 283 | 737,792 | 20 | 21 | 32 | 89.6; 47.3 |

A round of degree $d$ in $F$ grinds $\lceil\log_2(dL^{\circ}/\epsilon)\rceil-128$ bits. Level 0 has $L=84$, so a quadratic round grinds 14. With this rule, [we compute](../../code/quantum-proofs/quantum-ledger-reductions-set/toy-build/formats.py) $\epsilon\le 2^{-134}$ for all seven formats at $K=256$, which hold from 16 to 1,024 payments.

The fullest chain of Section S20 has $K$ up to 1,022 and lists of up to 8,192 payments, and the same $\epsilon$ can be kept there. For two inputs, a payment's part of the table is about 1.5 times as large at $K=1{,}022$ as at 256, so a list of up to 512 payments fits the next larger format. For longer lists, multiply $k$ and $\ell$ at every level of the table above by an integer $c\le 13$, and keep $R$, $t$, $\bar{m}$ and the grinding at points. With the least $A$, we have $`(A-1)/\ell<(1+1/2\bar{m})\sqrt{k/\ell}`$. This does not depend on $c$, and [we compute](../../code/quantum-proofs/quantum-ledger-reductions-set/toy-build/scaled_formats.py) more than 134 bits at each draw of points. The rule above covers steps 1 to 7, and $\mathsf{E}$ grows as $c^2$, to less than $2^{119}$. These formats, which we have not built, have $`\ell<2^{28}`$ and a last message that is $c$ times as long. Rounding $c$ up to an integer raises the reader's $2^{30.8}$ lookups to $2^{30.93}$, still below the $2^{31}$ allowed.

## S20. The figures

What is Theorem E worth, and what limits it? Where the bound reaches 1/2, the answer is simple. The main term is about $10q^2\hat{\varepsilon}$, and $\hat{\varepsilon}=2^{-130.9}$, which gives $q$ near $2^{63}$. For the bound to be small, the hash terms must be small too, and then it matters how we value them.

### Conventions

As in Section S3, we put in the values that Col and Clp have for an ideal hash. For $j$ output bits, and a game whose stages make $t_1$ and $t_2$ calls, the four hash bounds give these gaps.

- **Y** is Lemma Y for a random function, of order $(t_1^3+t_2^2)2^{-j}$.
- **R** is $(t_1+t_2)^{1.5}2^{-j/2}$, with Col taken from Y. [Unruh](https://eprint.iacr.org/2015/361) (Lemmas 32 and 33) bounds the advantage against a random function by $1251\,t^3/2^j$, for $t=t_1+t_2$. R is a cautious value, which that bound implies whenever $t^3/2^j\le 2^{-20.6}$. It is larger than Y wherever it is small.
- **M** is Theorem M of [the collapsing bound for sponges](sponge-collapsing-bound.md), at capacity 512. It counts each unit of time as one call of the permutation.
- **M₂** is M with two calls per unit, and with $t_1+t_2$ charged to each stage.

Each oracle gets $q$ queries, and all terms add. A *step* is one call of the permutation, or the 1,875 operations on 64-bit words that such a call takes. Long inputs are paid by the block, and each step costs 8 units, in the key search too. All figures are for two inputs and ideal oracles $G,G'$.

We measure honest work on the fullest chain allowed, in which each block proof covers eight or more transactions. The allowances are those of Section S3: $N=2^{38}$, $T=q+N2^{26}+2^{37}$ and $T'=T+2^{70}$ steps. [A count on W's programs](../../code/quantum-proofs/quantum-ledger-reductions-set/honest-work/) finds the honest work below them. It takes grinding at its mean, so the strict bounds $T$ and $Q$ need the cap on tries that Section S18 sets just above that mean. At $K=1{,}022$, a value that the fullest chain reaches, a transaction costs $2^{24.7}$ steps to sign and prove, $2^{18.3}$ to relay and validate, and $2^{21.7}$ for its share of a block proof. The total per transaction is $2^{24.9}$, with an average of $2^{24.6}$ over the chain, and reading the entire history needs $2^{62.3}$.

### Sequential queries

The table gives $\log_2q$ where the bound reaches 1/2, $2^{-10}$ and $2^{-20}$, and then $\log_2$ of its least value. Rows (a) and (b) are the parts of Theorem E, the latter without $\varepsilon_u$. The free parameters are [tuned by search](../../code/quantum-proofs/quantum-ledger-reductions-set/readings/digits.py), and we round to the safe side. With the key, entries are for the searched variant, except for R's third entry and least value. Those are the read variant's, since on a full chain the searched variant never gets below $2^{-20}$ on R. Elsewhere the two variants are within half a bit.

| | R | Worse of Y and M | M₂ | Least value: R, M, M₂ |
| --- | --- | --- | --- | --- |
| **W, (a)** | 63.4; 56.0; 44.4 | 63.7; 59.2; 54.1 | 63.7; 59.1; 53.9 | −32, −34, −31 |
| **W, (b)** | 63.3; 56.0; 44.3 | 63.4; 58.7; 52.7 | 63.3; 58.5; 52.2 | −32, −34, −31 |
| Pins, (a) | 63.0; 55.8; 44.3 | 63.1; 57.9; 50.8 | 62.9; 57.5; 50.0 | −29, −30, −29 |
| Forty years, (b) | 63.5; 58.8; 50.3 | 63.6; 59.1; 53.8 | 63.5; 59.0; 53.7 | −40, −44, −41 |
| 57-byte digests, (b) | 61.4; 51.3; 39.7 | 63.4; 58.7; 52.7 | 63.3; 58.5; 52.2 | −29, −34, −31 |

"Forty years" is the lighter setting of Section S3, with $N=2^{34}$ and $T'=T+2^{57.3}$. With the key, the least values come from $`\mathrm{Col}_{254}`$ and Lev, and on R at least as much from the main term and the entry games. With pins they come mostly from the error $\varepsilon_Z=64\Gamma Q^3p_0$ of reading a history, since $\Gamma$ is then $N$ rather than 1.

The last row takes two bytes off each of the stub's seven digests, and only R objects. So part of W's width is there just for R's square root. At W's widths the round errors set the first entry of each cell, and only lower errors would raise it much.

Against classical attackers, hash bound L of Section S9 gives 120.2 bits, and the bound reaches $2^{-20}$ at work $2^{106.4}$. The width of $cm$ is the limit, at two bits per byte. Digests of 57 bytes would keep 120.2, and those of 54 would leave 116.2. With the oracles built from [chained BLAKE2b calls](chained-blake2b-oracles.md), that page computes 119.2 under its assumptions.

### Heavier loads

The reduction rewinds everyone's work, so the figures depend on how we count it. Take (b) on the worst hash bound, which reaches 1/2 at 63.3 and $2^{-10}$ at 56.0. [On the counted work](../../code/quantum-proofs/quantum-ledger-reductions-set/honest-work/bounds.py) in place of the allowances, these are 63.4 and 57.0, and the least value falls to $2^{-34.5}$. Counted in two-input gates, which is harder on field arithmetic, a transaction takes $2^{26.6}$ steps and leaves 63.2 and 55.4. It takes $2^{27.8}$ if each block proof mixes eight types, which leaves 62.9 and 54.3.

The conventions matter more. Take the searched variant on R. If we allow $2^{28}$ steps, enough for each transaction to have a block proof to itself, the two figures are 62.9 and 54.2. If instead a step costs 64 units in place of 8, they are 62.4 and 52.7. At 512 units they become 60.3 and 45.4, and the bound never falls much below $2^{-10}$. Charging the attacker three steps per query, rather than one, costs only about 0.2 bit.

Any other work inside the run counts in $T$ too. Beside $2^{60}$ quantum queries, (b) stays within 1/2 for $2^{70}$ further classical steps on R, and $2^{73}$ on M, and above about $2^{80}$ steps it is vacuous. Wallets' scans and mining are such work. A wallet that scans the fullest chain takes $2^{47.1}$ steps for one address and $2^{53.1}$ for 64. One solution of Equihash takes $2^{18.7}$. The table gives $\log_2q$ at 1/2 on the worst hash bound, for assumed numbers of wallets and rates of mining. It takes the allowances for scans on the fullest chain, and the count in gates for the other entries.

| Further work | Fullest chain | Forty years |
| --- | --- | --- |
| $2^{20}$ wallets, with 1 or 64 addresses | 62.4; 57.5 | 63.4; 62.2 |
| $2^{30}$ wallets, likewise | 53.5; vacuous | 59.3; 53.4 |
| Mining at $10^6$ or $10^8$ solutions per second | 60.6; 54.1 | 62.4; 57.0 |

Forty years of mining make the bound vacuous from about $10^{9.3}$ solutions per second. The game grants blocks their mining work, so this bears on an attacker whose run includes the miners. Suppose that the proof of work is a third random oracle, that miners draw a fresh random nonce for each try and publish only a try that wins, and that the rule on difficulty limits the blocks that they can be led to find on any fork, as Section S3 assumes. Then Claim (mining) of that section takes their work out of $T$, for a further term of about $2^{-32}$ at $2^{64}$ tries and $2^{63}$ queries. Section S18 counts hash calls by tag instead of time. Scans affect that measure less, and mining does not affect it, since miners never call $h$.

### Parallel queries

If the queries come in $D_q$ layers, the product $qD_q$ takes the place of $q^2$, so we hope for about $2^{126}$. As in Section S3, we assume that the schedule is fixed in advance, that $D_q$ bounds all of the attacker's layers, and that the honest depth is $2^{55}$. Hash inputs have $2^9$ blocks, and the key searches stay $2^{128.6}$ deep. The table, from [the same search](../../code/quantum-proofs/quantum-ledger-reductions-set/readings/digits.py), gives $\log_2qD_q$ at 1/2, on M; the bound R has no form for layers. Row (b) again leaves out $\varepsilon_u$.

| | $D_q=2^{32}$ | $2^{40}$ | $2^{48}$ |
| --- | --- | --- | --- |
| Searched key, (a) | 123.5 | 125.7 | 126.8 |
| Searched key, (b) | 122.4 | 124.3 | 125.7 |
| Pins, (a) | 104.9 | 112.8 | 120.5 |
| The same, with Claim (few lookups) of Section S2 | 117.2 | 122.5 | 124.3 |
| The same, if Section S12's last claim holds for seven rounds | 120.3 | 122.5 | 124.3 |

The claim on few lookups needs two changes, (Sid1) and (Sid2): the links of $zid$ also hold an identifier and the shape of each block proof, a proof's places above its identifier include it, and validators refuse a block with more than 8 block proofs. It holds for those of Section S16, whose reader also uses nothing below the first root but the shape.

## S21. The prototype

[The prototype](../../code/quantum-proofs/quantum-ledger-reductions-set/toy-build/) implements set W's wallet proof for two inputs, along with a test chain and the constraints proved by [the block prover](../../code/shared/keccak-block-proof/). Proofs, trees and signatures (SLH-DSA-SHAKE-128f, of NIST category 1) are full-sized, though each epoch is only 16 blocks long. It places $kd$ in $sw$, holds the key in 16 polynomials, puts the random bits of Section S13 at unread entries, and includes the memos of Section S17.

The table compares it with the base set, at $K=256$ unless stated. A block proof's length moves with its query points by up to about 2 kB, so we give [its mean](../../code/shared/keccak-block-proof/means.out). On-chain bytes leave out the memo. Times are medians on one core of a Xeon Platinum 8488C, for [wallet proofs](../../code/quantum-proofs/chained-blake2b-oracles/bench.out) with their expected grinding, and for [block proofs](../../code/shared/keccak-block-proof/times.out) on lists that repeat 32 payments.

| | Base | W |
| --- | --- | --- |
| Proof body in kB, at $K=128$, 256, 512 | 644, 710, 841 | 334, 366, 430 |
| Hash calls to check it | 6,102 | 3,163 |
| Block proof in bytes, for 910, 75, 16 payments | 310,987; 252,661; 188,957 | 178,922; 129,339; 122,698 |
| On-chain bytes per payment, at 910 and 75 | 908; 3,935 | 870; 2,398 |
| Wallet's proving in s, at $K=128$, 256, 512 | 0.44, 0.52, 0.66 | 0.45, 0.53, 0.68 |
| Check in ms, likewise | 3.0, 3.1, 3.1 | 4.8, 5.6, 7.2 |
| Block prover in ms per payment, at 910 and 75 | 50, 68 | 38, 79 |
| Validator in ms per payment, likewise | 0.287, 0.348 | 0.332, 0.376 |

So the wallet halves its upload at almost no cost in time, and in full blocks the block prover saves a quarter. Relays pay for it with a slower Check, and validators with 16% more time in full blocks and 8% more at 75 payments. With only AVX2, the wallet takes 1.3 s, Check takes 22 ms against the base set's 8, and the block prover [takes](../../code/shared/keccak-block-proof/times-avx2.out) 110 ms per payment against 137.

On-chain bytes hardly depend on age: [formats with the same $\epsilon$](../../code/shared/keccak-block-proof/entries.out) for $K=128$ and $K=512$ leave 865 and 869. A longer code trades the block prover's time for bytes. At 75 payments per block, a code with the base set's cost of encoding leaves 2,733 bytes at 48 ms per payment, and W's leaves 2,398 at 79 ms.

When blocks vary in size around a mean of 910, as in Section 7 of [the flat ledger's theorems](../systems/flat-ledger-theorems.md), [we compute](../../code/quantum-proofs/quantum-ledger-reductions/readings/varying_fill.py) 947–949 bytes per payment, against 1,037–1,042 for the base set.

**Tests.** The [saved runs](../../code/quantum-proofs/quantum-ledger-reductions-set/toy-build/out/) flip bits, force false messages and script attacks on the wallet proof and on the block proof's constraints, mostly at $K=64$. [The block prover's tests](../../code/shared/keccak-block-proof/test.out) flip bits of its proofs, change its lists, and run it on false bodies and records. No false payment or block is accepted. Rank tests confirm that each mask covers the message that it hides. With the other challenges fixed, the symbol of round 6 changes by $\langle\mathsf{a},ke\rangle$ when $\mathsf{a}$ is added to the challenge, and 16 unit vectors recover the key. The test chain also has the rules of Section S15 for signers that may refuse. Random runs with a cheating user read each history back from its $zid$ and the log of oracle calls, and always find the chain's own. All of this is classical, with SLH-DSA keys, no upgrade, and devices simulated in software.

### Where it departs from Theorem E

**Oracles.** Wallet proofs' challenges are read from keyed BLAKE3's extended output under public keys, and we [assume that such calls act as a random oracle](../systems/hash-modes.md). [Chained BLAKE2b calls](chained-blake2b-oracles.md) can replace them, and add 56 ms to a wallet's proof at $K=256$.

**Circuits.** Correct circuits is a hypothesis of Theorem E, and for the prototype it is tested, not proved. The tests show two differences. The block proof's constraints ignore the second nullifier field $nf^1$ of the statement when $p=0$. Check tests that field, and the parser leaves it zero, so the two can agree only on parsed transactions. In the other direction, the wallet's constraints refuse some changes to unused witness data that the relation allows.

**Formats.** The digest ty names the wallet proof's parameters, but $pid$ names neither the key's layout nor the digests' width. Loading a type does not recompute its errors, and there is one extra hash call with the tag st. The block prover hashes a proof's shape and records in two trees whose heights depend on the counts. Finding the shape requires the reading Pf to give the first nodes of all heights in a tree one place, which (Pl) does not list. The reading asks that place at most 13 times for a list of $2^{13}$ records, within the lookups allowed at a place.

## Lean and related work

[This page's Lean](../../lean/quantum-proofs/quantum-ledger-reductions-set/) proves Theorem S14.1 (`seven_round_soundness`, `errors`, `seven_round_zero_knowledge`), together with the form of the polynomial-multiplier test that it quotes (`genstep`). It models the interactive protocol, with uniform challenges, arbitrary constraints and a decoder with no running time. W's parameters meet the hypotheses, with every error below $2^{-109}$ before grinding (`at_size`), for any $\mathcal{I}$, a witness that fills at most $2^{15}-22$ polynomials and a third sumcheck domain of at most 1,571 points. Lemma S14.2 is proved for the compiled proof, with the key in 16 polynomials (`symbol_round_six`).

[The main page's Lean](../../lean/quantum-proofs/quantum-ledger-reductions/) proves Lemma S15.1 (`nest_epoch`), Theorem K1 (`flat_key_bound`) and Lemma S14.3 (`late_bound_main`, `late_bound_flat`). These are inequalities for explicit operators, with no running times.

On them, this page's Lean proves Theorem E(a) in both variants (`safety`, `safety_read`), for any quantum program, hash and family of constraints at W's sizes. The family may mix types up to the largest (`types_of_every_age`), and $\varepsilon_5$ is taken for a third domain of 1,571 points. It assumes correct circuits, (RB) for the compiled block proof, a true log, the query budgets, the key's layout for the read, the conditions on the free parameters, and bounds on the hash terms. Its event counts only runs that meet (Tr), whose approvals pass the tests of Approve, and whose named openings are in range. Parsers and readers are arbitrary functions, so the bounds on the hash terms are plausible only when these are efficient. Lean's notes have the flat ledger's formats, with short keys and any width of $cm$ from 64 to 488 bits, and without the memos of Section S17.

At the two choices of Section S13, take W's grinding bits, $N=2^{38}$, $\epsilon=2^{-134}$, names of 256 bits and at most $2^{13}$ lookups at a place. Allow each oracle $2^{63}$ superposed queries, $2^{78}$ classical queries and proof rounds together, and $2^{70}$ queries in all, in at most $2^{70}$ of Lean's steps. Then the bound is 0.36 or 0.3 plus the weighted hash terms (`safety_figure`, `safety_read_figure`). One toy run, with the seven-round proof at full size, 60 bytes in $cm$ and no real block proof, meets all the hypotheses (`toy_figure`). Its circuits test one bit of the statement, its hash copies bits of its input, its signature scheme accepts 0, and its hash terms are 0. With no grinding, it shows that the read variant's bound fails without correct circuits (`circuits_needed`). Theorem E(b), Corollary S14.4 for pins, long keys, types for ML-DSA, upgrades, pruning, running times, Theorem K4, Section S16, the real circuits, privacy and the sizes of the hash terms are not formalized.

The block proof's ring switch, step 7, is that of [Soukhanov](https://github.com/morgana-proofs/hashcaster)'s Hashcaster, which [Diamond and Posen](https://eprint.iacr.org/2024/504) describe beside their own. Its levels follow [Novakovic and Angeris](https://eprint.iacr.org/2025/1187)'s Ligerito. Arnon, Chiesa, Fenzi and Yogev's [STIR](https://eprint.iacr.org/2024/390) and [WHIR](https://eprint.iacr.org/2024/1586) likewise lower the code's rate from level to level, and use an extra evaluation to single out one member of a list. That evaluation comes from DEEP-FRI, by [Ben-Sasson, Goldberg, Kopparty and Saraf](https://eprint.iacr.org/2019/336), and [Guo et al.](https://eprint.iacr.org/2024/1595)'s DeepFold uses it in every round of a multilinear fold. [Haböck](https://eprint.iacr.org/2024/1571) proves that Basefold, which joins a sumcheck to folds, is sound up to the Johnson bound.

[Ben-Sasson et al.](https://eprint.iacr.org/2020/654) proved correlated agreement up to the Johnson radius (Theorem 5.1), and [Haböck](https://eprint.iacr.org/2025/2110) extended it to the mutual form, on which count (j) builds. That form is what lets our reader interpolate rather than decode. [Jo](https://eprint.iacr.org/2026/891) studies how it behaves under interleaving, and [Arnon, Boneh and Fenzi](https://eprint.iacr.org/2026/680) collect the open problems.
